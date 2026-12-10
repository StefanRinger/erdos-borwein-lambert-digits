import LambertDigits.MultiValue.Model.Exponential.AdaptiveSmallScales

/-! # Uniform logarithmic weights of the adaptive class

The definitions give the logarithmic weights of the adaptive class.
Their bounds use only the finite rank and the common growth constant.
-/

noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- the selected active value.
-/
def base (Y : ℕ) : ℝ := a (p.classIndex Y)
/-- weights of every class in the selected base.
-/
def classWeight (Y : ℕ) (b : Fin rank) : ℝ := log (a b : ℝ) / log (p.base Y)
/-- the sum of the actual class weights.
-/
def totalWeight (Y : ℕ) : ℝ := ∑ b : Fin rank, p.classWeight Y b
/-- A fixed upper bound, valid for every possible pivot. -/
def totalWeightBound (d : MultiValueData a) : ℝ :=
  (rank : ℝ) * (log d.K / log 2)

theorem two_le_base (Y : ℕ) : 2 ≤ p.base Y := by
  change (2 : ℝ) ≤ a (p.classIndex Y)
  exact_mod_cast d.two_le_value (p.classIndex Y)

theorem base_le_K (Y : ℕ) : p.base Y ≤ d.K :=
  d.value_le_K (p.classIndex Y)

theorem log_base_pos (Y : ℕ) : 0 < log (p.base Y) :=
  log_pos (by linarith [p.two_le_base Y])

theorem log_base_bounds (Y : ℕ) : log 2 ≤ log (p.base Y) ∧ log (p.base Y) ≤ log d.K :=
  ⟨log_le_log (by norm_num) (p.two_le_base Y),
    log_le_log (by linarith [p.two_le_base Y]) (p.base_le_K Y)⟩

theorem classWeight_pos (Y : ℕ) (b : Fin rank) : 0 < p.classWeight Y b :=
  div_pos (log_pos (by exact_mod_cast (show 1 < a b by have := d.two_le_value b; omega)))
    (p.log_base_pos Y)

@[simp] theorem classWeight_self (Y : ℕ) : p.classWeight Y (p.classIndex Y) = 1 :=
  div_self (p.log_base_pos Y).ne'

theorem classWeight_le (Y : ℕ) (b : Fin rank) :
    p.classWeight Y b ≤ log d.K / log 2 := by
  have hb : (0 : ℝ) < a b := by exact_mod_cast (show 0 < a b by have := d.two_le_value b; omega)
  have hK : 0 ≤ log d.K := (log_pos (by linarith [d.two_le_K])).le
  apply (div_le_div_of_nonneg_right (log_le_log hb (d.value_le_K b)) (p.log_base_pos Y).le).trans
  exact div_le_div_of_nonneg_left hK (log_pos (by norm_num)) (p.log_base_bounds Y).1

theorem totalWeight_bounds (Y : ℕ) : 1 ≤ p.totalWeight Y ∧ p.totalWeight Y ≤ totalWeightBound d := by
  constructor
  · have h := Finset.single_le_sum (s := (univ : Finset (Fin rank)))
      (fun b _ => (p.classWeight_pos Y b).le) (mem_univ (p.classIndex Y))
    simpa only [p.classWeight_self, totalWeight] using h
  · have h := sum_le_sum (s := (univ : Finset (Fin rank))) (fun b _ => p.classWeight_le Y b)
    simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, totalWeight, totalWeightBound] using h

theorem totalWeightBound_nonneg : 0 ≤ totalWeightBound d := by
  have hk : 0 < log d.K := log_pos (by linarith [d.two_le_K])
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  unfold totalWeightBound
  positivity

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
