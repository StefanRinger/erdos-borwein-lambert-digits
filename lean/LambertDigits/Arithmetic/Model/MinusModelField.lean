import LambertDigits.Arithmetic.Model.MinusArrayParameter
import LambertDigits.Arithmetic.Model.ModelConnection
import LambertDigits.Arithmetic.Model.Deletion
import LambertDigits.Arithmetic.Model.ReadBudget
import LambertDigits.Arithmetic.Model.ParameterRatios
import LambertDigits.Arithmetic.Model.Recovery

/-! # The projected minus model from the same raw laws

Z, W, their joint coupling and the reading mask are inherited unchanged.
The projection reads only the negative target lists.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Arithmetic.Model.MinusArray
open PaperParameter PaperArray

def kernelField (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    ReadField (Fin (Q Y)) (J Y η) (k Y) :=
  field Y η gut (fun s => (budgetData Y η gut s (K s)).X)
    (fun s => (budgetData Y η gut s (K s)).q)
    (fun s => budget_data_raw_ac Y η gut s (K s))
theorem list_masked_remainder (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (n z : ℕ) :
    list Y η gut s i (z + remainderPath Y η gut s n i) =
      list Y η gut s i (z + remainderCount Y n i.val) := by
  by_cases hi : read Y η gut s i.val
  · simp only [remainderPath, if_pos hi]
  · rw [unread_list Y η gut s i hi, unread_list Y η gut s i hi]

def modelListsPath (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (nz : ℕ × (Offset Y → ℕ)) (i : Fin (k Y)) : Finset (Fin (J Y η)) :=
  list Y η gut s i (poissonPathEquiv Y nz.2 i + remainderPath Y η gut s nz.1 i)

theorem kernel_field_p_image (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (s : Fin (Q Y))
    (x : Fin (k Y) → Finset (Fin (J Y η))) :
    (kernelField Y η gut K).P s x =
      ((K s).law.image (modelListsPath Y η gut s)).mass x := by
  change ((((K s).law.image (fun nz =>
    (poissonPathEquiv Y nz.2, remainderPath Y η gut s nz.1))).image
      (fun zw i => zw.1 i + zw.2 i)).image (fun y i => list Y η gut s i (y i))).mass x = _
  rw [DiscreteDistribution.image_composition_mass,
    DiscreteDistribution.image_composition_mass]
  rfl

/-- The finite void sum is exactly the weighted raw coupling average. -/
theorem kernel_field_empty_eq (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (kernelField Y η gut K).empty =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => emptyProportion (modelListsPath Y η gut s nz)) := by
  rw [ReadField.empty_eq_weighted]
  apply sum_congr rfl
  intro s _
  change initialWeight Y s * _ = _
  congr 1
  simp_rw [kernel_field_p_image]
  exact DiscreteDistribution.mean_image_fintype _ _ _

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

theorem kernel_field_budget_nonneg (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    0 ≤ (kernelField Y η gut K).Kbar := (kernelField Y η gut K).Kbar_nonneg

#print axioms kernel_field_p_image
#print axioms kernel_field_empty_eq

end LambertDigits.Arithmetic.Model.MinusArray
