import LambertDigits.Probability.VoidProcess
import LambertDigits.Probability.VoidChangeOfMeasure
import LambertDigits.Probability.WeightedDV

/-! An adapter between the killing/freezing density and weighted DV dilution. -/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

/-- A finite index adapter for zero-extended processes. -/
theorem sum_fin_prefix {k n : ℕ} (hn : n ≤ k) (f : ℕ → ℝ) :
    (∑ j ∈ (univ.filter fun j : Fin k => j.val < n), f j.val) =
      ∑ j ∈ range n, f j := by
  apply Finset.sum_bij (fun j _ => j.val)
  · intro j hj
    exact mem_range.2 (mem_filter.1 hj).2
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro j hj
    have hjn := mem_range.1 hj
    exact ⟨⟨j, lt_of_lt_of_le hjn hn⟩, mem_filter.2 ⟨mem_univ _, hjn⟩, rfl⟩
  · intro j _
    rfl

namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- The full density difference as a sum of compensated earlier rates. -/
theorem l_telescoping (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    F.L B s a n x - 1 = ∑ j ∈ range n,
      F.weightV B s a j x * (F.pNat s a j x - F.hitNat a j x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h := F.l_increment B s a n x
    linarith

/-- The weights used in F5 in the common Fin-k signature. -/
def voidBeta (B : ℝ) (s : S) (i : Fin k) (x : path J k) (a : Fin J) : ℝ :=
  F.weightV B s a i.val x

theorem void_beta_predictable (B : ℝ) (s : S) (i : Fin k) (a : Fin J) :
    predictable i.val (fun x => F.voidBeta B s i x a) :=
  F.weight_v_predictable B s a i.val

theorem void_beta_bounds {B : ℝ} (hB : 1 ≤ B)
    (s : S) (i : Fin k) (x : path J k) (a : Fin J) :
    0 ≤ F.voidBeta B s i x a ∧ F.voidBeta B s i x a ≤ 2 * B :=
  ⟨F.weight_v_nonneg B s a i.val x, F.weight_v_le (by linarith) s a i.val x⟩

theorem voidBeta_budget {B : ℝ} (hB : 1 ≤ B)
    (s : S) (x : path J k) (a : Fin J) :
    (∑ i, F.voidBeta B s i x a * F.p s i x a) ≤ 2 * B := by
  have h := F.weight_v_path_bound hB s a k x
  rw [Finset.sum_range] at h
  simpa only [voidBeta, pNat_fin] using h

/-- The sign in the void step is μ−X, the negative innovation sign. -/
theorem voidBeta_innovation (B : ℝ) (s : S) (i : Fin k) (x : path J k) (a : Fin J) :
    F.weightedInnovation (F.voidBeta B) s i x a = -(F.L B s a i.val x - 1) := by
  unfold weightedInnovation voidBeta
  simp_rw [← F.pNat_fin s a, ← F.hitNat_fin a]
  rw [sum_fin_prefix (k := k) i.isLt.le
    (fun j => F.weightV B s a j x * (F.hitNat a j x - F.pNat s a j x)), F.l_telescoping]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The general DV response is exactly the negative of the void rate response. -/
theorem void_beta_response (B : ℝ) :
    F.weightedResponse (F.voidBeta B) = -F.rateResponse B := by
  unfold weightedResponse rateResponse
  simp_rw [F.voidBeta_innovation]
  simp only [neg_mul, expectation_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp only [expectation, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum,
    Finset.sum_neg_distrib, mul_neg]

/-- Paper eq:void-rate-response / eq:void-defect, entirely under the original P. -/
theorem void_rateResponse_bound {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {B : ℝ} (hB : 1 ≤ B) :
    |F.rateResponse B| ≤ 2 * B * c * F.Kbar +
      4 * B * Real.sqrt ((c : ℝ) * I * F.Kbar) := by
  have hb := F.weighted_dv G (F.voidBeta B) (show 0 < 2 * B by linarith)
    (show 0 ≤ 2 * B by linarith) (F.void_beta_predictable B)
    (fun s i x a _ => F.void_beta_bounds hB s i x a)
    (fun s x a _ => F.voidBeta_budget hB s x a)
  rw [F.void_beta_response, abs_neg] at hb
  have hsqrt : Real.sqrt (2 * B * c * (2 * B) * I * F.Kbar) =
      2 * B * Real.sqrt ((c : ℝ) * I * F.Kbar) := by
    calc
      Real.sqrt (2 * B * c * (2 * B) * I * F.Kbar) =
          Real.sqrt ((2 * B) ^ 2 * ((c : ℝ) * I * F.Kbar)) := by congr 1 <;> ring
      _ = 2 * B * Real.sqrt ((c : ℝ) * I * F.Kbar) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  rw [hsqrt] at hb
  nlinarith only [hb]

/-- The normalized rateResponse is bounded by the required explicit Δ_v. -/
theorem void_rateResponse_div_le {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {B : ℝ} (hB : 1 ≤ B) :
    F.rateResponse B / J ≤ F.deltaV I c B := by
  exact div_le_div_of_nonneg_right
    ((le_abs_self _).trans (F.void_rateResponse_bound G hB)) (Nat.cast_nonneg J)

#print axioms void_rateResponse_bound

end ReadField
end LambertDigits.Probability
