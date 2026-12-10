import LambertDigits.Profiles.Adaptive.ProfileCentering

/-! # Finite and infinite geometric tails on one source

No independence or profile-window hypothesis is used.
-/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem constantTailPartialSum {B : ℕ} (hB : 2 ≤ B)
    {M : ℝ} (hM : 0 ≤ M) (K R : ℕ) :
    (∑ j ∈ range R, M / (B : ℝ) ^ (K + 1 + j)) ≤ M / (B : ℝ) ^ K := by
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hs := (summable_one_div_base_pow hB).mul_left (M / (B : ℝ) ^ K)
  have hsum : (∑' j : ℕ, (M / (B : ℝ) ^ K) * (1 / (B : ℝ) ^ (j + 1))) ≤
      M / (B : ℝ) ^ K := by
    rw [tsum_mul_left, tsum_one_div_base_pow hB]
    have hden : (1 : ℝ) ≤ (B : ℝ) - 1 := by linarith
    have hfrac : (1 : ℝ) / ((B : ℝ) - 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr hden
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac (by positivity :
      0 ≤ M / (B : ℝ) ^ K)
  calc
    _ = ∑ j ∈ range R, (M / (B : ℝ) ^ K) * (1 / (B : ℝ) ^ (j + 1)) := by
      apply sum_congr rfl
      intro j _
      rw [show K + 1 + j = K + (j + 1) by omega, pow_add]
      ring
    _ ≤ ∑' j : ℕ, (M / (B : ℝ) ^ K) * (1 / (B : ℝ) ^ (j + 1)) :=
      hs.sum_le_tsum (range R) (fun j _ => by positivity)
    _ ≤ _ := hsum

/-- Paper: prop:bounded (Proposition F.33), Step 3.
Only the actual first absolute moments on the same good event are used.
-/
theorem nearTailMean {A : Type*} (S : Sample A) (E : A → Prop)
    (u : A → ℕ → ℝ) {B r K : ℕ} (hB : 2 ≤ B)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ j : ℕ, r < j → j ≤ K →
      S.mean (fun n => if E n then |u n j| else 0) ≤ M) :
    S.mean (fun n => if E n then
      |∑ j ∈ range (K - r), u n (r + 1 + j) / (B : ℝ) ^ (r + 1 + j)| else 0) ≤
      M / (B : ℝ) ^ r := by
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hdiv (X : A → ℝ) (a : ℝ) :
      S.mean (fun n => X n / a) = S.mean X / a := by
    simpa only [div_eq_mul_inv, mul_comm] using S.mean_const_mul a⁻¹ X
  have hpoint : ∀ n ∈ S.s,
      (if E n then |∑ j ∈ range (K-r), u n (r+1+j) / (B : ℝ) ^ (r+1+j)| else 0) ≤
      ∑ j ∈ range (K-r), (if E n then |u n (r+1+j)| else 0) /
        (B : ℝ) ^ (r+1+j) := by
    intro n _
    by_cases hn : E n
    · simp only [if_pos hn]
      simpa only [abs_div, abs_of_pos (pow_pos hBpos _)] using
        abs_sum_le_sum_abs (fun j => u n (r+1+j) / (B : ℝ) ^ (r+1+j)) (range (K-r))
    · simp only [if_neg hn, zero_div, sum_const_zero, le_refl]
  apply (S.mean_mono hpoint).trans
  rw [S.mean_sum]
  calc
    _ ≤ ∑ j ∈ range (K-r), M / (B : ℝ) ^ (r+1+j) := by
      apply sum_le_sum
      intro j hj
      rw [hdiv]
      apply div_le_div_of_nonneg_right (hm _ (by omega) (by
        have := mem_range.mp hj
        omega)) (by positivity)
    _ ≤ _ := constantTailPartialSum hB hM r (K-r)

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The exact near/far decomposition is valid before taking either limit.
-/
theorem tailMeanSplit {A : Type*} (S : Sample A) (E : A → Prop)
    (u : A → ℕ → ℝ) {B r K : ℕ} (hB : 2 ≤ B) (hrK : r ≤ K)
    {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ n ∈ S.s, Summable (fun j : ℕ => u n (j+1) / (B : ℝ) ^ (j+1)))
    (hm : ∀ j : ℕ, r < j → j ≤ K →
      S.mean (fun n => if E n then |u n j| else 0) ≤ M) :
    S.mean (fun n => if E n then
      |∑' j : ℕ, u n (r+1+j) / (B : ℝ) ^ (r+1+j)| else 0) ≤
      M / (B : ℝ) ^ r +
        S.mean (fun n => |∑' j : ℕ, u n (K+1+j) / (B : ℝ) ^ (K+1+j)|) := by
  have hpoint : ∀ n ∈ S.s,
      (if E n then |∑' j : ℕ, u n (r+1+j) / (B : ℝ) ^ (r+1+j)| else 0) ≤
      (if E n then |∑ j ∈ range (K-r), u n (r+1+j) / (B : ℝ) ^ (r+1+j)| else 0) +
        |∑' j : ℕ, u n (K+1+j) / (B : ℝ) ^ (K+1+j)| := by
    intro n hn
    by_cases he : E n
    · simp only [if_pos he]
      have hshift : Summable (fun j : ℕ => u n (r+1+j) / (B : ℝ) ^ (r+1+j)) := by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (summable_nat_add_iff r).mpr (hs n hn)
      have hsplit := hshift.sum_add_tsum_nat_add (K-r)
      have heq (j : ℕ) : r+1+(j+(K-r)) = K+1+j := by omega
      simp only [heq] at hsplit
      rw [← hsplit]
      exact abs_add_le _ _
    · simp only [if_neg he, zero_add]
      exact abs_nonneg _
  have hh := S.mean_mono hpoint
  rw [S.mean_add] at hh
  exact hh.trans (add_le_add (nearTailMean S E u hB hM hm) le_rfl)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.constantTailPartialSum
#print axioms LambertDigits.Profiles.Adaptive.nearTailMean
#print axioms LambertDigits.Profiles.Adaptive.tailMeanSplit
