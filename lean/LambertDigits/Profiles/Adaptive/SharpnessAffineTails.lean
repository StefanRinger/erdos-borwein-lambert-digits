import LambertDigits.Profiles.Adaptive.SharpnessCoefficients
import LambertDigits.Profiles.Adaptive.ProfileTailAlgebra

/-! # Exact affine comparison of convergent integer profile tails

The centering algebra is adapted from `ProfileCentering` with the actual
coefficient growth bound in place of its inapplicable root-window class.
-/

noncomputable section
open Real Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual
coefficient error after the stage's integer centering and amplification.
-/
def affineErrorCoefficients (ψ p : ℕ → ℤ) (a z : ℤ) (h : ℕ) : ℤ :=
  ψ h - z - a * p h

/-- Paper: rem:profile-window-sharpness (Remark F.34). The affine
error itself has an explicit genuine summability majorant.
-/
theorem affineErrorGrowth {ψ p : ℕ → ℤ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    (hp : ∀ h, |(p h : ℝ)| ≤ D * (2 : ℝ)^h) (a z : ℤ) (h : ℕ) :
    |(affineErrorCoefficients ψ p a z h : ℝ)| ≤
      (C + |(z : ℝ)| + |(a : ℝ)| * D) * (2 : ℝ)^h := by
  have hone : (1 : ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hsub (u v : ℝ) : |u - v| ≤ |u| + |v| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)
  simp only [affineErrorCoefficients, Int.cast_sub, Int.cast_mul]
  calc
    _ ≤ |(ψ h : ℝ)| + |(z : ℝ)| + |(a : ℝ) * (p h : ℝ)| :=
      by linarith [hsub ((ψ h : ℝ) - z) ((a : ℝ) * p h), hsub (ψ h : ℝ) z]
    _ ≤ C * (2 : ℝ)^h + |(z : ℝ)| * (2 : ℝ)^h +
        |(a : ℝ)| * (D * (2 : ℝ)^h) := by
      rw [abs_mul]
      gcongr
      · exact hψ h
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (abs_nonneg (z : ℝ))
      · exact hp h
    _ = _ := by ring

/-- Paper: rem:profile-window-sharpness (Remark F.34). Exact orbit
splitting requires only actual absolute convergence, not a regularity class.
-/
theorem profileOrbitSplitOfGrowth {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) (m r : ℕ) :
    profileTruncation B f ψ m r + Window.profileTail B f ψ m r = profileOrbit B f ψ m := by
  have hs := Window.profileTailSeriesSummable hf hC hψ hB m
  rw [Window.profileTail, LambertDigits.Normality.Divergence.natTail_eq_shift hs]
  exact hs.sum_add_tsum_nat_add r

/-- Paper: rem:profile-window-sharpness (Remark F.34). Exact affine
tail identity on the unaltered original arithmetic source.
-/
theorem affineErrorTail {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ p : ℕ → ℤ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    (hp : ∀ h, |(p h : ℝ)| ≤ D * (2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) (a z : ℤ) (m K : ℕ) :
    Window.profileTail B f (affineErrorCoefficients ψ p a z) m K =
      Window.profileTail B f ψ m K - (z : ℝ) / (B : ℝ)^K / ((B : ℝ)-1) -
        (a : ℝ) * Window.profileTail B f p m K := by
  have hsψ : Summable (fun j : ℕ =>
      (ψ (f (m + (K + 1 + j))) : ℝ) / (B : ℝ)^(K + 1 + j)) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (summable_nat_add_iff K).mpr (Window.profileTailSeriesSummable hf hC hψ hB m)
  have hsp : Summable (fun j : ℕ =>
      (p (f (m + (K + 1 + j))) : ℝ) / (B : ℝ)^(K + 1 + j)) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (summable_nat_add_iff K).mpr (Window.profileTailSeriesSummable hf hD hp hB m)
  have hsz := constantTailHasSum hB (z : ℝ) K
  rw [Window.profileTailEqualsSeries hf (by positivity)
    (affineErrorGrowth hC hD hψ hp a z) hB,
    Window.profileTailEqualsSeries hf hC hψ hB,
    Window.profileTailEqualsSeries hf hD hp hB]
  simp only [affineErrorCoefficients, Int.cast_sub, Int.cast_mul, sub_div, mul_div_assoc]
  rw [(hsψ.sub hsz.summable).tsum_sub (hsp.mul_left (a : ℝ)),
    hsψ.tsum_sub hsz.summable, hsz.tsum_eq, tsum_mul_left]

/-- Paper: rem:profile-window-sharpness (Remark F.34). The exact affine
orbit comparison includes its one deterministic centering constant.
-/
theorem affineErrorOrbit {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ p : ℕ → ℤ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    (hp : ∀ h, |(p h : ℝ)| ≤ D * (2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) (a z : ℤ) (m : ℕ) :
    profileOrbit B f (affineErrorCoefficients ψ p a z) m =
      profileOrbit B f ψ m - (z : ℝ) / ((B : ℝ)-1) - (a : ℝ) * profileOrbit B f p m := by
  simp_rw [profileOrbitEqualsTailZero]
  rw [affineErrorTail hf hC hD hψ hp hB]
  simp only [pow_zero, div_one]

/-- Paper: rem:profile-window-sharpness (Remark F.34). The late affine
error pays the two actual tails plus the actual geometric centering tail.
-/
theorem affineErrorTailBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ p : ℕ → ℤ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    (hp : ∀ h, |(p h : ℝ)| ≤ D * (2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) (a z : ℤ) (m K : ℕ) :
    |Window.profileTail B f (affineErrorCoefficients ψ p a z) m K| ≤
      |Window.profileTail B f ψ m K| + |(a : ℝ)| * |Window.profileTail B f p m K| +
        |(z : ℝ)| / (B : ℝ)^K := by
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hden : 1 ≤ (B : ℝ)-1 := by linarith
  have hc : |(z : ℝ)| / (B : ℝ)^K / ((B : ℝ)-1) ≤ |(z : ℝ)| / (B : ℝ)^K :=
    div_le_self (by positivity) hden
  rw [affineErrorTail hf hC hD hψ hp hB]
  have hsub (u v : ℝ) : |u - v| ≤ |u| + |v| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)
  have h : |Window.profileTail B f ψ m K -
      (z : ℝ) / (B : ℝ)^K / ((B : ℝ)-1) - (a : ℝ) * Window.profileTail B f p m K| ≤
      |Window.profileTail B f ψ m K| + |(z : ℝ) / (B : ℝ)^K / ((B : ℝ)-1)| +
        |(a : ℝ) * Window.profileTail B f p m K| := by
    linarith [hsub (Window.profileTail B f ψ m K -
      (z : ℝ) / (B : ℝ)^K / ((B : ℝ)-1)) ((a : ℝ) * Window.profileTail B f p m K),
      hsub (Window.profileTail B f ψ m K) ((z : ℝ) / (B : ℝ)^K / ((B : ℝ)-1))]
  rw [abs_mul, abs_div, abs_div, abs_of_pos (pow_pos (by linarith : (0 : ℝ) < B) _),
    abs_of_pos (by linarith : (0 : ℝ) < (B : ℝ)-1)] at h
  linarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.affineErrorTail
#print axioms LambertDigits.Profiles.Adaptive.affineErrorTailBound
