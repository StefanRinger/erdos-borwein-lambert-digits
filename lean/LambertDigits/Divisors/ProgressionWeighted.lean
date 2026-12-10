import LambertDigits.Divisors.ForwardMoment
import LambertDigits.Divisors.FractionalBilateral

/-! # Geometrically weighted limits of progression moments

`prop:badic`: dominated convergence is applied after taking the
limit of each whole-tail moment. The resulting constant depends only
on the integer base and exponent, not on the progression modulus.
-/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace LambertDigits.Divisors
set_option backward.isDefEq.respectTransparency false

/-- The geometric first-moment constant used for right returns. -/
def forwardMomentConstant (B : ℕ) (α : ℝ) : ℝ :=
  ∑' i : ℕ, (((B : ℝ)⁻¹)^α)^(i+1)*((i+1 : ℕ) : ℝ)

theorem forwardMomentRatio_pos_lt_one {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (hα : 0 < α) : 0 < ((B : ℝ)⁻¹)^α ∧ ((B : ℝ)⁻¹)^α < 1 := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast hB
  exact ⟨Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) α,
    Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hB1) hα⟩

/-- Any fixed affine geometric weight is summable. -/
theorem summable_forward_affine_weight {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (hα : 0 < α) (Q : ℕ) (C : ℝ) :
    Summable (fun i : ℕ => (((B : ℝ)⁻¹)^α)^(i+1)*(((Q : ℝ)+i+1)*C)) := by
  obtain ⟨hq0,hq1⟩ := forwardMomentRatio_pos_lt_one hB hα
  have hs := (shifted_polynomial_geometric_summable hq0 hq1 1 (Q+1)).mul_left
    ((((B : ℝ)⁻¹)^α)*C)
  refine hs.congr ?_
  intro i
  simp only [pow_one, pow_succ]
  push_cast
  ring

theorem summable_forwardMomentConstant {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (hα : 0 < α) :
    Summable (fun i : ℕ => (((B : ℝ)⁻¹)^α)^(i+1)*((i+1 : ℕ) : ℝ)) := by
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_add, mul_one]
    using summable_forward_affine_weight hB hα 0 1

theorem forwardMomentConstant_pos {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (hα : 0 < α) : 0 < forwardMomentConstant B α := by
  obtain ⟨hq0,hq1⟩ := forwardMomentRatio_pos_lt_one hB hα
  have he := (summable_forwardMomentConstant hB hα).le_tsum 0
    (fun i hi => mul_nonneg (pow_nonneg hq0.le _) (Nat.cast_nonneg _))
  have h0 : (0 : ℝ) < (((B : ℝ)⁻¹)^α)^(0+1)*((0+1 : ℕ) : ℝ) := by simpa using hq0
  exact h0.trans_le he

/-- Finite progression means commute with the convergent forward sum. -/
theorem forwardTailMoment_mean_eq {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    {α : ℝ} (hα : 0 < α) {t : ℕ → ℝ}
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      (positiveDivisorTail c R n)^α) ≤ t R*(N : ℝ)) (k Q T : ℕ) :
    (∑ n ∈ range T, forwardTailMoment B c α k (Q*(n+1)))/(T : ℝ) =
      ∑' i : ℕ, (((B : ℝ)⁻¹)^α)^(i+1)*
        ((∑ n ∈ range T, (positiveDivisorTail c k (Q*(n+1)+(i+1)))^α)/(T : ℝ)) := by
  have he := finiteMean_tsum (range T)
    (fun i n => (((B : ℝ)⁻¹)^α)^(i+1)*(positiveDivisorTail c k (Q*(n+1)+i+1))^α)
    (fun n hn => summable_forwardTailMoment hB hα hmean k (Q*(n+1)))
  simpa only [LambertDigits.Thin.finiteMean, card_range, forwardTailMoment, ← mul_sum,
    mul_div_assoc, Nat.add_assoc] using he

/-- Dominated convergence for the actual forward-tail progression means.
Only the separate component limits and the elementary prefix bound enter. -/
theorem forwardTailMoment_mean_tendsto_of_components {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) {t : ℕ → ℝ}
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      (positiveDivisorTail c R n)^α) ≤ t R*(N : ℝ))
    (k Q : ℕ) (L : ℕ → ℝ)
    (hL0 : ∀ i, 0 ≤ L i)
    (hLb : ∀ i, L i ≤ ((i+1 : ℕ) : ℝ)*t k)
    (hlim : ∀ i, Tendsto (fun T : ℕ =>
      (∑ n ∈ range T, (positiveDivisorTail c k (Q*(n+1)+(i+1)))^α)/(T : ℝ))
      atTop (𝓝 (L i)))
    (hprefix : ∀ T i : ℕ,
      (∑ n ∈ range T, (positiveDivisorTail c k (Q*(n+1)+(i+1)))^α)/(T : ℝ)
        ≤ ((Q : ℝ)+(i+1))*t k) :
    ∃ V : ℝ, 0 ≤ V ∧ V ≤ forwardMomentConstant B α*t k ∧
      Tendsto (fun T : ℕ =>
        (∑ n ∈ range T, forwardTailMoment B c α k (Q*(n+1)))/(T : ℝ))
        atTop (𝓝 V) := by
  let q : ℝ := ((B : ℝ)⁻¹)^α
  obtain ⟨hq0,hq1⟩ := forwardMomentRatio_pos_lt_one hB hα
  have ht := moment_control_nonneg hmean k
  let V : ℝ := ∑' i : ℕ, q^(i+1)*L i
  have hbound0 (T i : ℕ) : 0 ≤
      (∑ n ∈ range T, (positiveDivisorTail c k (Q*(n+1)+(i+1)))^α)/(T : ℝ) :=
    div_nonneg (sum_nonneg (fun n hn =>
      Real.rpow_nonneg (positiveDivisorTail_nonneg c k _) α)) (Nat.cast_nonneg T)
  have hsD := summable_forward_affine_weight hB hα Q (t k)
  have hsC := (summable_forwardMomentConstant hB hα).mul_right (t k)
  have hsL : Summable (fun i : ℕ => q^(i+1)*L i) :=
    hsC.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hq0.le _) (hL0 i)) (by
      intro i
      calc
        _ ≤ q^(i+1)*(((i+1 : ℕ) : ℝ)*t k) :=
          mul_le_mul_of_nonneg_left (hLb i) (pow_nonneg hq0.le _)
        _ = _ := by ring)
  refine ⟨V, tsum_nonneg (fun i => mul_nonneg (pow_nonneg hq0.le _) (hL0 i)), ?_, ?_⟩
  · calc
      V ≤ ∑' i : ℕ, (q^(i+1)*((i+1 : ℕ) : ℝ))*t k :=
        hsL.tsum_le_tsum (fun i => by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left (hLb i) (pow_nonneg hq0.le _)) hsC
      _ = forwardMomentConstant B α*t k := tsum_mul_right
  · have hh := tendsto_tsum_of_dominated_convergence hsD
      (fun i => (hlim i).const_mul (q^(i+1))) (Eventually.of_forall (fun T i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le _) (hbound0 T i))]
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          mul_le_mul_of_nonneg_left (hprefix T i) (pow_nonneg hq0.le _)))
    exact hh.congr' (Eventually.of_forall (fun T =>
      (forwardTailMoment_mean_eq hB hα hmean k Q T).symm))

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.forwardMomentRatio_pos_lt_one
#print axioms LambertDigits.Divisors.summable_forward_affine_weight
#print axioms LambertDigits.Divisors.summable_forwardMomentConstant
#print axioms LambertDigits.Divisors.forwardMomentConstant_pos
#print axioms LambertDigits.Divisors.forwardTailMoment_mean_eq
#print axioms LambertDigits.Divisors.forwardTailMoment_mean_tendsto_of_components
