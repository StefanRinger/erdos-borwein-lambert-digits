import LambertDigits.Profiles.Adaptive.WindowTailMaximum
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Orbit

/-! # Exact centering of the genuine profile series and tail

The root-window class is preserved literally, including its width.
-/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false
open LambertDigits.Averages

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
def centeredCoefficients (ψ : ℕ → ℤ) (h : ℕ) : ℕ → ℤ :=
  fun k => ψ k - ψ h

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
def profileOrbit (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ) (m : ℕ) : ℝ :=
  arithmeticTail B (fun n => ψ (f n)) m

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
def profileTruncation (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ) (m r : ℕ) : ℝ :=
  ∑ j ∈ range r, (ψ (f (m + j + 1)) : ℝ) / (B : ℝ) ^ (j + 1)

/-- Paper: prop:bounded (Proposition F.33), Step 3.
Translation preserves the actual root-window class with the same slopes.
-/
theorem ProfileClass.centered {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (h : ℕ) :
    ProfileClass (centeredCoefficients ψ h) N c Γ s := by
  refine ⟨hK.widthPos, hK.gammaGeOne, ?_, hK.slopeNonneg, ?_⟩
  · rcases hK.monotoneTail with hm | ha
    · left
      intro a ha b hb hab
      exact sub_le_sub_right (hm ha hb hab) _
    · right
      intro a ha' b hb hab
      exact sub_le_sub_right (ha ha' hb hab) _
  · intro v hv a b ha hab hb
    have he : variation (centeredCoefficients ψ h) a b = variation ψ a b := by
      simp only [variation, centeredCoefficients, Int.cast_sub, sub_sub_sub_cancel_right]
    rw [he]
    exact hK.window v hv a b ha hab hb

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The original series converges absolutely, with arbitrary finite profile values.
-/
theorem profileSeriesSummable {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ => (ψ (f (n + 1)) : ℝ) / (B : ℝ) ^ (n + 1)) := by
  obtain ⟨C, hC, hψ⟩ := hK.exponentialGrowth
  simpa only [Nat.zero_add] using Window.profileTailSeriesSummable hf hC.le hψ hB 0

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem profileOrbitEqualsTailZero (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ) (m : ℕ) :
    profileOrbit B f ψ m = Window.profileTail B f ψ m 0 := by
  simp only [profileOrbit, arithmeticTail, Window.profileTail, LambertDigits.Normality.Divergence.natTail,
    Nat.zero_le, ite_true]

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The finite prefix and remaining infinite tail have their literal indices.
-/
theorem profileOrbitSplit {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B) (m r : ℕ) :
    profileTruncation B f ψ m r + Window.profileTail B f ψ m r =
      profileOrbit B f ψ m := by
  obtain ⟨C, hC, hψ⟩ := hK.exponentialGrowth
  have hs := Window.profileTailSeriesSummable hf hC.le hψ hB m
  rw [Window.profileTail, LambertDigits.Normality.Divergence.natTail_eq_shift hs]
  exact hs.sum_add_tsum_nat_add r

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem constantTailHasSum {B : ℕ} (hB : 2 ≤ B) (z : ℝ) (K : ℕ) :
    HasSum (fun j : ℕ => z / (B : ℝ) ^ (K + 1 + j))
      (z / (B : ℝ) ^ K / ((B : ℝ) - 1)) := by
  have hs := (summable_one_div_base_pow hB).hasSum.mul_left (z / (B : ℝ) ^ K)
  rw [tsum_one_div_base_pow hB] at hs
  simpa only [mul_one_div] using hs.congr_fun (fun j => by
    rw [show K + 1 + j = K + (j + 1) by omega, pow_add]
    ring)

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The actual infinite tail changes by exactly the deterministic geometric tail.
-/
theorem centeredProfileTail {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B) (h m K : ℕ) :
    Window.profileTail B f (centeredCoefficients ψ h) m K =
      Window.profileTail B f ψ m K - (ψ h : ℝ) / (B : ℝ) ^ K / ((B : ℝ) - 1) := by
  obtain ⟨C, hC, hψ⟩ := hK.exponentialGrowth
  obtain ⟨D, hD, hψc⟩ := (hK.centered h).exponentialGrowth
  have hs : Summable (fun j : ℕ =>
      (ψ (f (m + (K + 1 + j))) : ℝ) / (B : ℝ) ^ (K + 1 + j)) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (summable_nat_add_iff K).mpr (Window.profileTailSeriesSummable hf hC.le hψ hB m)
  have hc := constantTailHasSum hB (ψ h : ℝ) K
  rw [Window.profileTailEqualsSeries hf hD.le hψc hB,
    Window.profileTailEqualsSeries hf hC.le hψ hB]
  simp only [centeredCoefficients, Int.cast_sub, sub_div]
  rw [hs.tsum_sub hc.summable, hc.tsum_eq]

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem centeredProfileOrbit {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B) (h m : ℕ) :
    profileOrbit B f (centeredCoefficients ψ h) m =
      profileOrbit B f ψ m - (ψ h : ℝ) / ((B : ℝ) - 1) := by
  rw [profileOrbitEqualsTailZero, centeredProfileTail hf hK hB,
    ← profileOrbitEqualsTailZero]
  simp only [pow_zero, div_one]

/-- Paper: prop:bounded (Proposition F.33), Step 3.
Centering costs at most the deterministic B^(-K)-weighted center value.
-/
theorem centeredTailMeanBound {A : Type*} (S : Sample A) (m : A → ℕ)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B) (h K : ℕ) :
    S.mean (fun n => |Window.profileTail B f (centeredCoefficients ψ h) (m n) K|) ≤
      S.mean (fun n => |Window.profileTail B f ψ (m n) K|) +
        |(ψ h : ℝ)| / (B : ℝ) ^ K := by
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : 0 < (B : ℝ) := by linarith
  have hden : 1 ≤ (B : ℝ) - 1 := by linarith
  have hc : |(ψ h : ℝ) / (B : ℝ) ^ K / ((B : ℝ) - 1)| ≤
      |(ψ h : ℝ)| / (B : ℝ) ^ K := by
    rw [abs_div, abs_div, abs_of_pos (pow_pos hBpos _),
      abs_of_pos (by linarith : 0 < (B : ℝ) - 1)]
    exact div_le_self (by positivity) hden
  have hpoint : ∀ n ∈ S.s,
      |Window.profileTail B f (centeredCoefficients ψ h) (m n) K| ≤
        |Window.profileTail B f ψ (m n) K| + |(ψ h : ℝ)| / (B : ℝ) ^ K := by
    intro n _
    rw [centeredProfileTail hf hK hB]
    have hh := abs_add_le (Window.profileTail B f ψ (m n) K)
      (-((ψ h : ℝ) / (B : ℝ) ^ K / ((B : ℝ) - 1)))
    simp only [← sub_eq_add_neg, abs_neg] at hh
    exact hh.trans (add_le_add le_rfl hc)
  have hh := S.mean_mono hpoint
  simpa only [S.mean_add, S.mean_const] using hh

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centered
#print axioms LambertDigits.Profiles.Adaptive.profileSeriesSummable
#print axioms LambertDigits.Profiles.Adaptive.profileOrbitEqualsTailZero
#print axioms LambertDigits.Profiles.Adaptive.profileOrbitSplit
#print axioms LambertDigits.Profiles.Adaptive.constantTailHasSum

#print axioms LambertDigits.Profiles.Adaptive.centeredProfileTail
#print axioms LambertDigits.Profiles.Adaptive.centeredProfileOrbit
#print axioms LambertDigits.Profiles.Adaptive.centeredTailMeanBound
