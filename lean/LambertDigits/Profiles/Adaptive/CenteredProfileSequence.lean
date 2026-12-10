import LambertDigits.Profiles.Adaptive.WindowExponentialEnvelope
import LambertDigits.Profiles.Adaptive.ExponentialProfileDiagonal

/-! # The actual rescaled integer profiles along a bounded-spread subsequence -/

noncomputable section
open Filter Set Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 1, the actual centered profile.
-/
def centeredProfile (ψ : ℕ → ℤ) (V : ℕ) (x : ℝ) : ℤ :=
  ψ (centeredProfileIndex V x) - ψ V

/-- Paper: prop:bounded (Proposition F.33), Step 1.
-/
theorem centeredProfileIndexMonotone (V : ℕ) : Monotone (centeredProfileIndex V) := by
  intro x y hxy
  have hfloor := Int.floor_mono (mul_le_mul_of_nonneg_right hxy (Real.sqrt_nonneg (V : ℝ)))
  unfold centeredProfileIndex
  omega

/-- Paper: prop:bounded (Proposition F.33), Step 1, exact agreement with variation.
-/
theorem centeredProfileAbs (ψ : ℕ → ℤ) (V : ℕ) (x : ℝ) :
    |(centeredProfile ψ V x : ℝ)| = variation ψ V (centeredProfileIndex V x) := by
  simp only [centeredProfile, variation, Int.cast_sub]

/-- Paper: prop:bounded (Proposition F.33), Step 1.
Only the actual visited indices must lie on the monotone tail.
-/
theorem centeredProfileMonotoneOn {ψ : ℕ → ℤ} {N V : ℕ}
    (hm : MonotoneOn ψ (Ici N)) {a b : ℝ}
    (hindex : ∀ x ∈ Icc a b, N ≤ centeredProfileIndex V x) :
    MonotoneOn (centeredProfile ψ V) (Icc a b) := by
  intro x hx y hy hxy
  exact sub_le_sub_right
    (hm (hindex x hx) (hindex y hy) (centeredProfileIndexMonotone V hxy)) (ψ V)

/-- Paper: prop:bounded (Proposition F.33), Step 1.
The genuine rescaled profiles have the exponential envelope and the
eventual compact-interval monotonicity needed by rational extraction.
No restriction is imposed on the finitely many early values of ψ.
-/
theorem ProfileClass.centeredProfileSequence
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hm : MonotoneOn ψ (Ici N))
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (C : ℝ) (hC : 0 ≤ C)
    (hspread : ∀ i, s (v i) * Real.sqrt (v i : ℝ) ≤ C) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ExponentialProfileSequence
      (fun i => centeredProfile ψ (v i)) C₁ (windowGrowthBase c Γ) := by
  obtain ⟨C₁, hC₁, hbound⟩ := hK.centeredExponentialEnvelope C hC
  have hroot : Tendsto (fun i : ℕ => Real.sqrt (v i : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hv)
  refine ⟨C₁, hC₁, ?_, ?_⟩
  · intro q
    filter_upwards [hv.eventually hbound,
      hroot.eventually_ge_atTop (4 * |(q : ℝ)|)] with i hi hlarge
    rw [centeredProfileAbs]
    exact hi (q : ℝ) (hspread i) (by linarith)
  · intro a b
    let R : ℝ := max |a| |b|
    filter_upwards [hv.eventually (eventually_ge_atTop (max 40 (2 * (N + 1)))),
      hroot.eventually_ge_atTop (4 * R)] with i hi hlarge
    have hV40 : 40 ≤ v i := (le_max_left _ _).trans hi
    have hVNr : 2 * ((N : ℝ) + 1) ≤ (v i : ℝ) := by
      exact_mod_cast (le_max_right 40 (2 * (N + 1))).trans hi
    have hVr : (40 : ℝ) ≤ v i := by exact_mod_cast hV40
    apply centeredProfileMonotoneOn hm
    intro x hx
    have habsx : |x| ≤ R := by
      have ha := le_max_left |a| |b|
      have hb := le_max_right |a| |b|
      have halo := neg_abs_le a
      have hbup := le_abs_self b
      exact abs_le.mpr ⟨by dsimp [R]; linarith [hx.1], by dsimp [R]; linarith [hx.2]⟩
    have hband : |x| ≤ Real.sqrt (v i : ℝ) / 4 := by linarith
    have hindex := (centeredProfileIndexBounds hV40 hband).1
    exact_mod_cast (show (N : ℝ) ≤ (centeredProfileIndex (v i) x : ℝ) by linarith)

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.centeredProfileIndexMonotone
#print axioms LambertDigits.Profiles.Adaptive.centeredProfileAbs
#print axioms LambertDigits.Profiles.Adaptive.centeredProfileMonotoneOn
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centeredProfileSequence
