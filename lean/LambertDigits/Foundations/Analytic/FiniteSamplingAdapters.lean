import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ScalarComparison
import Mathlib.Analysis.Complex.Basic

/-! Finite residue representatives and full complex coefficient norms.
Literal finite sampling ( as:sampling, Lemma).
-/

noncomputable section
open Filter Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic

/-- Paper: as:sampling, one natural representative
preserves every modulus of the same original integer simultaneously.
-/
theorem existsNaturalResidueOrigin {m : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (a : ℤ) :
    ∃ b : ℕ, ∀ i, (b : ZMod (s i)) = (a : ZMod (s i)) := by
  let M := ∏ i, s i
  have hM : 0 < M := prod_pos (fun i _ => NeZero.pos (s i))
  have hnonneg : 0 ≤ a % (M : ℤ) :=
    Int.emod_nonneg a (by exact_mod_cast hM.ne')
  refine ⟨(a % (M : ℤ)).toNat, ?_⟩
  intro i
  have hmod : a % (M : ℤ) ≡ a [ZMOD (M : ℤ)] := Int.mod_modEq _ _
  have hdiv : (s i : ℤ) ∣ (M : ℤ) := by
    exact_mod_cast (Finset.dvd_prod_of_mem s (Finset.mem_univ i) : s i ∣ M)
  have hh := Int.ModEq.of_dvd hdiv hmod
  rw [← ZMod.intCast_eq_intCast_iff] at hh
  have hb := congrArg (fun z : ℤ => (z : ZMod (s i)))
    (Int.toNat_of_nonneg hnonneg)
  have hb' : ((a % (M : ℤ)).toNat : ZMod (s i)) =
      (a % (M : ℤ) : ℤ) := by
    simpa only [Int.cast_natCast] using hb
  exact hb'.trans hh

/-- Paper: as:sampling, all specified translates use
the same residue representative; no independent draw is introduced.
-/
theorem existsNaturalResidueOriginTranslated {m : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (a : ℤ) :
    ∃ b : ℕ, ∀ (x : ℕ) (v : ℤ) (i : Fin m),
      ((((b + x : ℕ) : ℤ) + v : ℤ) : ZMod (s i)) =
        ((a + (x : ℤ) + v : ℤ) : ZMod (s i)) := by
  obtain ⟨b, hb⟩ := existsNaturalResidueOrigin s a
  refine ⟨b, ?_⟩
  intro x v i
  simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add, hb i]

/-- Uniform complex expectation, with the original finite cardinality. -/
def complexUniformAverage {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (∑ x, f x) / Fintype.card α

/-- Paper: as:sampling, real event means embed into
the complex expectation without a factor two.
-/
theorem complexUniformAverageReal {α : Type*} [Fintype α] (f : α → ℝ) :
    complexUniformAverage (fun x => (f x : ℂ)) = (uniformAverage f : ℂ) := by
  simp [complexUniformAverage, uniformAverage]

/-- Paper: as:sampling, finite scalar expansions retain
their original complex coefficients before taking a norm.
-/
theorem complexUniformAverageScalarExpansion {α ι : Type*}
    [Fintype α] [Fintype ι] (coeff : ι → ℂ) (f : ι → α → ℝ) :
    complexUniformAverage (fun x => ∑ i, coeff i * (f i x : ℂ)) =
      ∑ i, coeff i * (uniformAverage (f i) : ℂ) := by
  unfold complexUniformAverage
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 1
  exact complexUniformAverageReal (f i)

/-- Paper: as:sampling, the full absolute coefficient
mass is the sum of complex norms, with no restriction on phases.
-/
theorem complexScalarAverageComparisonUniform {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (coeff : ι → ℂ) (error : ℝ)
    (h : ∀ i, |uniformAverage (f i) - uniformAverage (g i)| ≤ error) :
    ‖complexUniformAverage (fun x => ∑ i, coeff i * (f i x : ℂ)) -
      complexUniformAverage (fun y => ∑ i, coeff i * (g i y : ℂ))‖ ≤
        (∑ i, ‖coeff i‖) * error := by
  rw [complexUniformAverageScalarExpansion, complexUniformAverageScalarExpansion,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖coeff i * (uniformAverage (f i) : ℂ) -
        coeff i * (uniformAverage (g i) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i, ‖coeff i‖ * |uniformAverage (f i) - uniformAverage (g i)| := by
      simp_rw [← mul_sub, ← Complex.ofReal_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i, ‖coeff i‖ * error :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))
    _ = (∑ i, ‖coeff i‖) * error := (Finset.sum_mul _ _ _).symm

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.existsNaturalResidueOrigin
#print axioms LambertDigits.Foundations.Analytic.existsNaturalResidueOriginTranslated
#print axioms LambertDigits.Foundations.Analytic.complexUniformAverageReal
#print axioms LambertDigits.Foundations.Analytic.complexUniformAverageScalarExpansion
#print axioms LambertDigits.Foundations.Analytic.complexScalarAverageComparisonUniform
