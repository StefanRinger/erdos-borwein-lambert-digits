import LambertDigits.MultiValue.Model.IndependentMass
import LambertDigits.Resonance.Natural.BakerFiniteType

/-! # Uniform finite type for every eligible value

a scale-dependent choice among finitely many
independent values uses one common Diophantine exponent and one positive
lower-bound constant. Baker's input is the proved theorem in the existing
tree; no additional literature hypothesis is introduced.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace LambertDigits.MultiValue.Model
open LambertDigits.Resonance.Geometry.Converse

/-- finitely many finite-type bounds have common
constants, by maximizing the exponent and minimizing the positive constant.
-/
theorem finite_family_uniform_type {ι : Type*} [Fintype ι] [Nonempty ι]
    (angle : ι → ℝ) (htype : ∀ i, HasFiniteType (angle i)) :
    ∃ κ c : ℝ, 2 ≤ κ ∧ 0 < c ∧
      ∀ i, ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        c * (q : ℝ) ^ (-κ) ≤ |angle i - (p : ℝ) / q| := by
  choose k c hk hc ht using htype
  let K := (univ : Finset ι).sup' univ_nonempty k
  let C := (univ : Finset ι).inf' univ_nonempty c
  have hK (i : ι) : k i ≤ K := le_sup' k (mem_univ i)
  have hC (i : ι) : C ≤ c i := inf'_le c (mem_univ i)
  have hCpos : 0 < C := (lt_inf'_iff _).mpr (fun i _ => hc i)
  refine ⟨K, C, (hk (Classical.arbitrary ι)).trans (hK _), hCpos, ?_⟩
  intro i p q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp := Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg (hK i))
  exact (mul_le_mul (hC i) hp (Real.rpow_nonneg (by positivity) _) (hc i).le).trans
    (ht i p q hq)

/-- all independent class values share a proved
finite-type estimate, including when the selected class changes with scale.
-/
theorem independent_values_uniform_type {rank B : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) (hB : 2 ≤ B) (hshare : d.HasIndependentMassShare B) :
    ∃ κ c : ℝ, 2 ≤ κ ∧ 0 < c ∧
      ∀ b ∈ d.independentClasses B, ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        c * (q : ℝ) ^ (-κ) ≤ |logRatio (a b) B - (p : ℝ) / q| := by
  have hne := d.nonempty_of_positiveCombinedMassShare hshare
  letI : Nonempty ↥(d.independentClasses B) := hne.coe_sort
  obtain ⟨κ, c, hκ, hc, ht⟩ := finite_family_uniform_type
    (fun b : ↥(d.independentClasses B) => logRatio (a b) B)
    (fun b => LambertDigits.Resonance.Natural.finiteType_of_independent (d.two_le_value b) hB
      ((d.mem_independentClasses B b).mp b.property))
  exact ⟨κ, c, hκ, hc, fun b hb => ht ⟨b, hb⟩⟩

end LambertDigits.MultiValue.Model
