import LambertDigits.Probability.InitialF3

/-! Measurability and integrability of the actual void change of measure. -/
noncomputable section
open scoped BigOperators Classical
open Finset MeasureTheory
namespace LambertDigits.Probability

/-- Both components of the permanently frozen path recursion are measurable. -/
theorem void_path_measurable {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ) (p : Ω → ℕ → ℝ) (hp : ∀ n, Measurable (fun s => p s n))
    (hit : ℕ → ℝ) (n : ℕ) :
    Measurable (fun s => (voidPath B (p s) hit n).density) ∧
      Measurable (fun s => (voidPath B (p s) hit n).frozen) := by
  induction n with
  | zero => exact ⟨measurable_const, measurable_const⟩
  | succ n ih =>
    have ha : MeasurableSet {s | voidActive B (p s n) (voidPath B (p s) hit n)} :=
      (measurableSet_eq_fun ih.2 measurable_const).inter
        ((measurableSet_lt ih.1 measurable_const).inter
          (measurableSet_le (hp n) measurable_const))
    constructor
    · have he : (fun s => (voidPath B (p s) hit (n + 1)).density) =
          fun s => if voidActive B (p s n) (voidPath B (p s) hit n) then
            (voidPath B (p s) hit n).density * (1 - hit n) / (1 - p s n)
          else (voidPath B (p s) hit n).density := by
        funext s
        by_cases h : voidActive B (p s n) (voidPath B (p s) hit n) <;>
          simp [void_path_succ, voidStep, h]
      rw [he]
      exact Measurable.ite ha ((ih.1.mul measurable_const).div (measurable_const.sub (hp n))) ih.1
    · have he : (fun s => (voidPath B (p s) hit (n + 1)).frozen) =
          fun s => if voidActive B (p s n) (voidPath B (p s) hit n) then false else true := by
        funext s
        by_cases h : voidActive B (p s n) (voidPath B (p s) hit n) <;>
          simp [void_path_succ, voidStep, h]
      rw [he]
      exact Measurable.ite ha measurable_const measurable_const

namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem p_nat_measurable (a : Fin J) (n : ℕ) (x : path J k) :
    Measurable (fun s => (F.field s).pNat () a n x) := by
  unfold ReadField.pNat
  by_cases h : n < k
  · simpa only [h, dite_true] using F.p_measurable ⟨n, h⟩ x a
  · simpa only [h, dite_false] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))

theorem l_measurable (B : ℝ) (a : Fin J) (n : ℕ) (x : path J k) :
    Measurable (fun s => (F.field s).L B () a n x) := by
  exact (void_path_measurable B (fun s n => (F.field s).pNat () a n x)
    (fun n => F.p_nat_measurable a n x)
    (fun n => if h : n < k then hits x ⟨n, h⟩ a else 0) n).1

theorem shared_p_measurable (u : Unit × Fin J × path J k) :
    Measurable (fun s => (F.field s).sharedP u) := by
  rcases u with ⟨⟨⟩, a, x⟩
  simp only [ReadField.sharedP, F.unit_π]
  exact measurable_const.mul (F.pMeasurable x)

theorem shared_q_measurable (B : ℝ) (u : Unit × Fin J × path J k) :
    Measurable (fun s => (F.field s).sharedQ B u) := by
  rcases u with ⟨⟨⟩, a, x⟩
  exact (F.shared_p_measurable ((), a, x)).mul (F.l_measurable B a k x)

/-- The actual costs KL(Q_s‖P_s), not a new product entropy. -/
def voidCost (B : ℝ) (s : Ω) : ℝ :=
  kl ((F.field s).sharedQ B) (F.field s).sharedP

theorem void_cost_measurable (B : ℝ) : Measurable (F.voidCost B) := by
  unfold voidCost kl
  exact Finset.measurable_sum _ (fun u _ => (F.shared_q_measurable B u).mul
    (((F.shared_q_measurable B u).div (F.shared_p_measurable u)).log))

theorem void_cost_nonneg (hJ : 0 < J) (B : ℝ) (s : Ω) : 0 ≤ F.voidCost B s :=
  kl_nonneg ((F.field s).shared_q_nonneg B) (F.field s).shared_p_nonneg
    ((F.field s).shared_q_sum B hJ) ((F.field s).shared_p_sum hJ)
    ((F.field s).shared_q_ll_p B)

/-- The density bound makes all actual tilted costs uniformly finite. -/
theorem void_cost_le_log (hJ : 0 < J) {B : ℝ} (hB : 1 ≤ B) (s : Ω) :
    F.voidCost B s ≤ Real.log (2 * B) := by
  rw [voidCost, (F.field s).kl_eq_expectation_q_log]
  have h := expectation_mono_on_support ((F.field s).shared_q_nonneg B)
    (f := fun u => Real.log ((F.field s).L B u.1 u.2.1 k u.2.2))
    (g := fun _ => Real.log (2 * B)) (fun u hu => by
      have hz : (F.field s).L B u.1 u.2.1 k u.2.2 ≠ 0 := by
        intro hz
        apply hu
        simp [ReadField.sharedQ, hz]
      have hp : 0 < (F.field s).L B u.1 u.2.1 k u.2.2 :=
        lt_of_le_of_ne ((F.field s).L_nonneg B u.1 u.2.1 k u.2.2) (Ne.symm hz)
      exact Real.log_le_log hp ((F.field s).L_le hB u.1 u.2.1 k u.2.2))
  exact h.trans_eq (by
    simpa only [ReadField.sharedQLaw] using
      expectation_constant ((F.field s).sharedQLaw B hJ) (Real.log (2 * B)))

theorem void_cost_integrable (hJ : 0 < J) {B : ℝ} (hB : 1 ≤ B) :
    Integrable (F.voidCost B) μ :=
  integrable_of_abs_bound μ (F.void_cost_measurable B) (Real.log (2 * B))
    (fun s => by rw [abs_of_nonneg (F.void_cost_nonneg hJ B s)]; exact F.void_cost_le_log hJ hB s)

theorem b_integrable : Integrable (fun s => (F.field s).b) μ := by
  simp only [ReadField.b, Fintype.sum_unique, F.unit_π, one_mul]
  exact (integrable_finsetSum _ (fun a _ =>
    F.expectation_constant_integrable μ (fun x => N x a))).div_const _

theorem empty_integrable : Integrable (fun s => (F.field s).empty) μ := by
  simp only [ReadField.empty, Fintype.sum_unique, F.unit_π, one_mul]
  exact (integrable_finsetSum _ (fun a _ =>
    F.expectation_constant_integrable μ (fun x => if N x a = 0 then 1 else 0))).div_const _

/-- Integrability of the original rate response, from L≤2B and p≤1. -/
theorem rateResponse_integrable {B : ℝ} (hB : 1 ≤ B) :
    Integrable (fun s => (F.field s).rateResponse B) μ := by
  simp only [ReadField.rateResponse, Fintype.sum_unique, F.unit_π, one_mul]
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro i _
  have hm := F.expectation_measurable
    (fun s x => ((F.field s).L B () a i.val x - 1) * (F.field s).p () i x a)
    (fun x => ((F.l_measurable B a i.val x).sub measurable_const).mul (F.p_measurable i x a))
  apply integrable_of_abs_bound μ hm (2 * B + 1)
  intro s
  apply abs_expectation_le_constant ((F.field s).law ())
  intro x
  rw [abs_mul, abs_of_nonneg ((F.field s).p_nonneg () i x a)]
  have hL : |(F.field s).L B () a i.val x - 1| ≤ 2 * B + 1 := by
    apply abs_le.mpr
    have h0 := (F.field s).L_nonneg B () a i.val x
    have h1 := (F.field s).L_le hB () a i.val x
    constructor <;> linarith
  calc
    _ ≤ (2 * B + 1) * 1 := mul_le_mul hL ((F.field s).p_le_one () i x a)
      ((F.field s).p_nonneg () i x a) (by linarith)
    _ = _ := mul_one _

/-- The actual mean hit measure. -/
def bMean : ℝ := ∫ s, (F.field s).b ∂μ

/-- The actual mean void fraction. -/
def emptyMean : ℝ := ∫ s, (F.field s).empty ∂μ

#print axioms l_measurable
#print axioms void_cost_integrable
#print axioms rateResponse_integrable
end MeasurableReadField
end LambertDigits.Probability
