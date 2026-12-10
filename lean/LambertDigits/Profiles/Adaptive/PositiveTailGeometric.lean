import LambertDigits.Profiles.Adaptive.ProfileCentering
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly

/-! # Actual weighted profile means and tails
Selective profile-independent proofs; the square-root-window class is unchanged.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTail
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false
/-- Paper: prop:positive (Proposition F.32), the literal affine geometric tail.
-/
theorem affineGeometricTail {B : ℕ} (hB : 2 ≤ B)
    {A : ℝ} (hA : 0 ≤ A) (L : ℕ) :
    Summable (fun j : ℕ => (A + (L : ℝ) + 1 + j) / (B : ℝ) ^ (L + 1 + j)) ∧
    (∑' j : ℕ, (A + (L : ℝ) + 1 + j) / (B : ℝ) ^ (L + 1 + j)) ≤
      (A + (L : ℝ) + 2) / (B : ℝ) ^ L := by
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : 0 < (B : ℝ) := by linarith
  have hbin := (LambertDigits.Foundations.Entropy.affine_geometric_sum (A + (L : ℝ) + 1) 0).div_const
    ((B : ℝ) ^ L)
  have hg : HasSum (fun j : ℕ =>
      ((A + (L : ℝ) + 1 + j) / (2 : ℝ) ^ (j + 1)) / (B : ℝ) ^ L)
      ((A + (L : ℝ) + 2) / (B : ℝ) ^ L) := by
    simpa only [Nat.zero_add, Nat.add_comm 1, pow_zero, div_one, add_assoc,
      show (1 : ℝ) + 1 = 2 by norm_num] using hbin
  have hpoint (j : ℕ) :
      (A + (L : ℝ) + 1 + j) / (B : ℝ) ^ (L + 1 + j) ≤
      ((A + (L : ℝ) + 1 + j) / (2 : ℝ) ^ (j + 1)) / (B : ℝ) ^ L := by
    calc
      _ = ((A + (L : ℝ) + 1 + j) / (B : ℝ) ^ (j + 1)) / (B : ℝ) ^ L := by
        rw [show L + 1 + j = L + (j + 1) by omega, pow_add]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hBr _)) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun j => by positivity) hpoint hg.summable
  exact ⟨hs, (hs.tsum_le_tsum hpoint hg.summable).trans_eq hg.tsum_eq⟩

/-- Paper: prop:positive (Proposition F.32).
The constant near mean costs at most M B^(-K).
-/
theorem constantGeometricPartialTail {B : ℕ} (hB : 2 ≤ B)
    {M : ℝ} (hM : 0 ≤ M) (K R : ℕ) :
    (∑ j ∈ range R, M / (B : ℝ) ^ (K + 1 + j)) ≤ M / (B : ℝ) ^ K := by
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : 0 < (B : ℝ) := by linarith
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

/-- Paper: prop:positive (Proposition F.32).
A two-part mean coefficient bound controls the actual infinite tail
on exactly the same sample.
-/
theorem twoRangeTailMean {ι : Type*} (S : Sample ι)
    (u : ι → ℕ → ℝ) {B K J : ℕ} (hB : 2 ≤ B) (hKJ : K ≤ J)
    {M C A : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hs : ∀ i ∈ S.s, Summable (fun j : ℕ => u i j / (B : ℝ) ^ j))
    (hnah : ∀ j : ℕ, K < j → j ≤ J → S.mean (fun i => |u i j|) ≤ M)
    (hfern : ∀ j : ℕ, J < j → S.mean (fun i => |u i j|) ≤ C * (A + j)) :
    S.mean (fun i => |∑' j : ℕ, u i (K + 1 + j) / (B : ℝ) ^ (K + 1 + j)|) ≤
      M / (B : ℝ) ^ K + C * (A + (J : ℝ) + 2) / (B : ℝ) ^ J := by
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : 0 < (B : ℝ) := by linarith
  have hshift (L : ℕ) (i : ι) (hi : i ∈ S.s) :
      Summable (fun j : ℕ => u i (L + 1 + j) / (B : ℝ) ^ (L + 1 + j)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff (L + 1)).2 (hs i hi)
  let F : ℕ → ℝ := fun j => S.mean (fun i => |u i (K + 1 + j)|) /
    (B : ℝ) ^ (K + 1 + j)
  have hsF : Summable F := by
    have hh := S.summable_mean
      (fun j i => |u i (K + 1 + j) / (B : ℝ) ^ (K + 1 + j)|)
      (fun i hi => (hshift K i hi).abs)
    simpa only [abs_div, abs_of_nonneg (pow_nonneg hb0.le _), S.mean_div_const, F] using hh
  have hfirst : (∑ j ∈ range (J - K), F j) ≤ M / (B : ℝ) ^ K := by
    apply le_trans ?_ (constantGeometricPartialTail hB hM K (J - K))
    apply sum_le_sum
    intro j hj
    apply div_le_div_of_nonneg_right (hnah (K + 1 + j) (by omega) (by
      have := mem_range.mp hj
      omega)) (by positivity)
  have hlate : (∑' j : ℕ, F (j + (J - K))) ≤
      C * (A + (J : ℝ) + 2) / (B : ℝ) ^ J := by
    have hg := affineGeometricTail hB hA J
    have hp (j : ℕ) : F (j + (J - K)) ≤
        C * ((A + (J : ℝ) + 1 + j) / (B : ℝ) ^ (J + 1 + j)) := by
      have he : K + 1 + (j + (J - K)) = J + 1 + j := by omega
      dsimp only [F]
      rw [he]
      have hh := div_le_div_of_nonneg_right (hfern (J + 1 + j) (by omega))
        (show (0 : ℝ) ≤ (B : ℝ) ^ (J + 1 + j) by positivity)
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, mul_div_assoc] using hh
    have hss := (summable_nat_add_iff (J - K)).2 hsF
    calc
      _ ≤ ∑' j : ℕ, C * ((A + (J : ℝ) + 1 + j) / (B : ℝ) ^ (J + 1 + j)) :=
        hss.tsum_le_tsum hp (hg.1.mul_left C)
      _ = C * ∑' j : ℕ, (A + (J : ℝ) + 1 + j) / (B : ℝ) ^ (J + 1 + j) :=
        by rw [tsum_mul_left]
      _ ≤ C * ((A + (J : ℝ) + 2) / (B : ℝ) ^ J) :=
        mul_le_mul_of_nonneg_left hg.2 hC
      _ = _ := by ring
  have htotal : (∑' j, F j) ≤ M / (B : ℝ) ^ K +
      C * (A + (J : ℝ) + 2) / (B : ℝ) ^ J := by
    rw [← hsF.sum_add_tsum_nat_add (J - K)]
    exact add_le_add hfirst hlate
  apply (S.mean_abs_tsum_le
    (fun j i => u i (K + 1 + j) / (B : ℝ) ^ (K + 1 + j)) (hshift K)).trans
  simpa only [abs_div, abs_of_nonneg (pow_nonneg hb0.le _), S.mean_div_const, F] using htotal

end LambertDigits.Profiles.Adaptive.PositiveTail
#print axioms LambertDigits.Profiles.Adaptive.PositiveTail.affineGeometricTail
#print axioms LambertDigits.Profiles.Adaptive.PositiveTail.constantGeometricPartialTail
#print axioms LambertDigits.Profiles.Adaptive.PositiveTail.twoRangeTailMean
