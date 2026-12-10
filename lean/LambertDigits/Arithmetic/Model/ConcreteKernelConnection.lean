import LambertDigits.Arithmetic.Model.ModelField
import LambertDigits.Arithmetic.Model.Deletion
import LambertDigits.Arithmetic.Model.ReadBudget
import LambertDigits.Arithmetic.Model.ParameterRatios

/-! # The concrete arithmetic model at the core input

All target lists are built from the word set already restricted.
The coupling is exactly that of Lemma. Neither a new independent
remainder field nor a subsequently restricted void average is introduced.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Arithmetic.Model.PaperArray

open PaperParameter

theorem kernel_field_geometry (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    Geometry (kernelField Y η gut K) (I Y η) (codegree Y) (mStar Y)
      (arrayMultiplicity Y η gut) :=
  geometry Y η hη hdQ gut _ _ _

theorem kernel_field_intensity (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (kernelField Y η gut K).b ≤ (I Y η : ℝ) / J Y η :=
  intensity_le Y η hη hdQ gut _ _ _

theorem kernel_field_projection (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    isListProjection (kernelField Y η gut K)
      (fun s => (budgetData Y η gut s (K s)).X)
      (fun s => (budgetData Y η gut s (K s)).q) (list Y η gut) :=
  field_is_list_projection Y η gut _ _ _

theorem kernel_field_atom (hBudget : kernelContractBudget)
    (hProjektion : kernelContractProjection)
    (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hμ : 2 ≤ poissonMean Y) :
    ∀ s i a, (kernelField Y η gut K).referenceHitMass s i a ≤
      2 / Real.sqrt (poissonMean Y) := by
  apply reference_hit_mass_le_atom hProjektion (kernelField Y η gut K)
    (fun s => (budgetData Y η gut s (K s)).X)
    (fun s => (budgetData Y η gut s (K s)).q)
    (list Y η gut) (kernel_field_projection Y η gut K)
  · intro s
    exact (hBudget (k Y) (budgetData Y η gut s (K s))).1
  · intro s
    exact budget_data_raw_ac Y η gut s (K s)
  · exact list_one_read_value Y η gut
  · positivity
  · intro s i y
    exact budget_data_q_atom_le Y η gut s (K s) _
      (poisson_mass_le_two_div_sqrt hμ) i y

/-- Conditional remainder entropy is bounded by the full dyadic divisor
density even though the array is already restricted to nearby words.
Factor 1/η appears only upon normalization. -/
theorem kernel_field_budget_density (hBudget : kernelContractBudget)
    (hProjektion : kernelContractProjection)
    (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (kernelField Y η gut K).Kbar ≤
      2 * k Y * divisorDensity (D Y) * Real.log (w Y + 1) := by
  apply budget_le_read_density hBudget hProjektion (kernelField Y η gut K)
    (fun s => budgetData Y η gut s (K s)) (list Y η gut)
    (kernel_field_projection Y η gut K)
    (fun s => budget_data_raw_ac Y η gut s (K s))
    (fun s i => read Y η gut s i.val)
    (fun s i => ∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
    (fun s i hi => read_has_divisor Y η hη gut s hi) (w Y)
    (fun s => budget_data_w_support Y η gut s (K s))
    (fun s => budget_data_w_unread Y η gut s (K s))
  intro i
  have hp : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun d hd =>
    hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have heq : (∑ s, (kernelField Y η gut K).π s *
      (@ite ℝ (∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
        (Classical.propDecidable _) 1 0)) =
      divisorDensity (D Y) := by
    convert fin_mean_divisor_support (Q_pos Y) hp i.val using 1
    apply sum_congr rfl
    intro s _
    dsimp only [kernelField, field, readFieldFromDiscreteLaws,
      initialDistribution, initialWeight]
    split_ifs <;> rfl
  exact heq.le

theorem normalization_eq (Y η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hm : x0 Y < ell Y) :
    (I Y η : ℝ) / J Y η = (LPrime Y : ℝ) / (ell Y - x0 Y : ℕ) := by
  have hM : (M Y η : ℝ) ≠ 0 := by exact_mod_cast (M_pos Y hη0 hη1).ne'
  have he : ((ell Y - x0 Y : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hm).ne'
  simp only [I, J, Nat.cast_mul]
  field_simp

#print axioms kernel_field_geometry
#print axioms kernel_field_budget_density
#print axioms kernel_field_atom

end LambertDigits.Arithmetic.Model.PaperArray
