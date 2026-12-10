import LambertDigits.Profiles.Adaptive.WindowChains

/-! # Two-sided window paths for the exponential profile envelope -/

noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
The genuine integer path from v towards u, stopped at u.
-/
def centeredWindowPath (v u H j : ℕ) : ℕ :=
  if v ≤ u then min (v + j * H) u else max (v - j * H) u

/-- Paper: app:profile-comparison (Appendix F.10.1).
-/
theorem centeredWindowPathStarts (v u H : ℕ) :
    centeredWindowPath v u H 0 = v := by
  by_cases h : v ≤ u
  · simp [centeredWindowPath, h, min_eq_left h]
  · simp [centeredWindowPath, h, max_eq_left (by omega : u ≤ v)]

/-- Paper: app:profile-comparison (Appendix F.10.1).
-/
theorem centeredWindowPathBounds (v u H j : ℕ) :
    min v u ≤ centeredWindowPath v u H j ∧
      centeredWindowPath v u H j ≤ max v u := by
  unfold centeredWindowPath
  split_ifs with h <;> omega

/-- Paper: app:profile-comparison (Appendix F.10.1).
Each step has length at most H, in either direction.
-/
theorem centeredWindowPathStep (v u H j : ℕ) :
    centeredWindowPath v u H (j + 1) ≤ centeredWindowPath v u H j + H ∧
      centeredWindowPath v u H j ≤ centeredWindowPath v u H (j + 1) + H := by
  simp only [centeredWindowPath, Nat.add_mul, Nat.one_mul]
  split_ifs with h <;> omega

/-- Paper: app:profile-comparison (Appendix F.10.1).
-/
theorem centeredWindowPathEnds {v u H r : ℕ}
    (hforward : u ≤ v + r * H) (hbackward : v ≤ u + r * H) :
    centeredWindowPath v u H r = u := by
  unfold centeredWindowPath
  split_ifs with h <;> omega

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
The scaled affine recurrence works for any genuine two-sided integer path
remaining in the central range. Its additive term is retained.
-/
theorem ProfileClass.pathScaledSlopeBound
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ V : ℕ in atTop, ∀ path : ℕ → ℕ, path 0 = V →
      (∀ j, 3 * (V : ℝ) / 4 - 1 ≤ (path j : ℝ)) →
      (∀ j, |(path j : ℝ) - (path (j + 1) : ℝ)| ≤
        (⌈c * Real.sqrt (V : ℝ) / 3⌉₊ : ℝ)) →
      s V * Real.sqrt (V : ℝ) ≤ C → ∀ j : ℕ,
      s (path j) * Real.sqrt (V : ℝ) ≤
        (C + 4 * Γ / c) * (2 * Γ ^ 2) ^ j := by
  filter_upwards [hK.slopeComparisonsEventually, eventually_ge_atTop (1 : ℕ)]
    with V hcompare hV
  intro path hstart hband hstep hspread
  let x : ℕ → ℝ := fun j => s (path j) * Real.sqrt (V : ℝ)
  have hroot : 0 < Real.sqrt (V : ℝ) := Real.sqrt_pos.mpr
    (by exact_mod_cast (show 0 < V by omega))
  have hxzero : x 0 ≤ C := by simpa only [x, hstart] using hspread
  have hxstep (j : ℕ) : x (j + 1) ≤ Γ ^ 2 * x j + 4 * Γ / c := by
    have hcomp := (hcompare (path j) (path (j + 1))
      (hband j) (hband (j + 1)) (hstep j)).1
    have hscaled := mul_le_mul_of_nonneg_right hcomp hroot.le
    have hcancel : (4 * Γ / (c * Real.sqrt (V : ℝ))) * Real.sqrt (V : ℝ) =
        4 * Γ / c := by
      rw [← div_div, div_mul_cancel₀ _ hroot.ne']
    rw [add_mul, hcancel] at hscaled
    simpa only [x, mul_assoc] using hscaled
  exact affineRecurrenceGeometricBound
    (by nlinarith [hK.gammaGeOne] : 1 ≤ Γ ^ 2)
    (div_nonneg (by linarith [hK.gammaGeOne]) hK.widthPos.le) hC hxzero hxstep

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
One integer step fits in the left endpoint's own window. The upper
variation bound therefore keeps the original additive error one.
-/
theorem ProfileClass.variationBoundOfScaledSlope
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {V a b : ℕ} {T : ℝ}
    (hV : 40 ≤ V) (hscale : 120 ≤ c * Real.sqrt (V : ℝ))
    (haN : N ≤ a) (ha : 3 * (V : ℝ) / 4 - 1 ≤ (a : ℝ))
    (hab : a ≤ b)
    (hdist : (b : ℝ) - (a : ℝ) ≤ (⌈c * Real.sqrt (V : ℝ) / 3⌉₊ : ℝ))
    (hs : s a * Real.sqrt (V : ℝ) ≤ T) :
    variation ψ a b ≤ Γ * c * T + 1 := by
  have hΓ : 0 ≤ Γ := le_trans zero_le_one hK.gammaGeOne
  have hc : 0 ≤ c := hK.widthPos.le
  have hs0 : 0 ≤ s a := hK.slopeNonneg a haN
  have hT : 0 ≤ T := (mul_nonneg hs0 (Real.sqrt_nonneg _)).trans hs
  by_cases heq : a = b
  · subst b
    simp only [variation, sub_self, abs_zero]
    positivity
  have hlt : a < b := by omega
  have hceil : (⌈c * Real.sqrt (V : ℝ) / 3⌉₊ : ℝ) <
      c * Real.sqrt (V : ℝ) / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsqrt := mul_le_mul_of_nonneg_left (sqrtLowerBoundInCentralRange hV ha) hc
  have hwin : (b : ℝ) ≤ (a : ℝ) + c * Real.sqrt (a : ℝ) := by
    nlinarith
  have hlen : (b : ℝ) - (a : ℝ) ≤ c * Real.sqrt (V : ℝ) := by linarith
  calc
    variation ψ a b ≤ Γ * s a * ((b : ℝ) - (a : ℝ)) + 1 :=
      (hK.window a haN a b le_rfl hlt hwin).2
    _ ≤ Γ * s a * (c * Real.sqrt (V : ℝ)) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hlen (mul_nonneg hΓ hs0)) le_rfl
    _ = Γ * c * (s a * Real.sqrt (V : ℝ)) + 1 := by ring
    _ ≤ Γ * c * T + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hs (mul_nonneg hΓ hc)) le_rfl

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
The one-step variation bound is valid in both directions.
-/
theorem ProfileClass.twoSidedVariationBoundOfScaledSlopes
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {V a b : ℕ} {T : ℝ}
    (hV : 40 ≤ V) (hscale : 120 ≤ c * Real.sqrt (V : ℝ))
    (haN : N ≤ a) (hbN : N ≤ b)
    (ha : 3 * (V : ℝ) / 4 - 1 ≤ (a : ℝ))
    (hb : 3 * (V : ℝ) / 4 - 1 ≤ (b : ℝ))
    (hdist : |(a : ℝ) - (b : ℝ)| ≤ (⌈c * Real.sqrt (V : ℝ) / 3⌉₊ : ℝ))
    (hsa : s a * Real.sqrt (V : ℝ) ≤ T)
    (hsb : s b * Real.sqrt (V : ℝ) ≤ T) :
    variation ψ a b ≤ Γ * c * T + 1 := by
  by_cases hab : a ≤ b
  · have hdist' := (le_abs_self ((b : ℝ) - (a : ℝ))).trans
      (by simpa only [abs_sub_comm] using hdist)
    exact hK.variationBoundOfScaledSlope hV hscale haN ha hab hdist' hsa
  · have hdist' := (le_abs_self ((a : ℝ) - (b : ℝ))).trans hdist
    have h := hK.variationBoundOfScaledSlope hV hscale hbN hb
      (by omega : b ≤ a) hdist' hsb
    simpa only [variation, abs_sub_comm] using h

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
The genuine stopped path gives the two-sided geometric variation bound.
Only a bounded initial spread is assumed; the additive slope error is kept.
-/
theorem ProfileClass.centeredVariationBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ V : ℕ in atTop, ∀ u r : ℕ,
      3 * (V : ℝ) / 4 - 1 ≤ (u : ℝ) →
      s V * Real.sqrt (V : ℝ) ≤ C →
      u ≤ V + r * ⌈c * Real.sqrt (V : ℝ) / 3⌉₊ →
      V ≤ u + r * ⌈c * Real.sqrt (V : ℝ) / 3⌉₊ →
      variation ψ V u ≤ A * (2 * Γ ^ 2) ^ r := by
  let Q : ℝ := 2 * Γ ^ 2
  let D : ℝ := 4 * Γ / c
  let A : ℝ := Γ * c * (C + D) * Q + 1
  have hΓ : 0 ≤ Γ := le_trans zero_le_one hK.gammaGeOne
  have hc : 0 ≤ c := hK.widthPos.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hQ : 2 ≤ Q := by dsimp [Q]; nlinarith [hK.gammaGeOne]
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  have hscaleLimit : Tendsto (fun V : ℕ => c * Real.sqrt (V : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hK.widthPos
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hK.pathScaledSlopeBound C hC,
    eventually_ge_atTop (max 40 (2 * (N + 1))),
    hscaleLimit.eventually_ge_atTop 120] with V hslope hV hscale
  intro u r hu hspread hforward hbackward
  let H : ℕ := ⌈c * Real.sqrt (V : ℝ) / 3⌉₊
  let path : ℕ → ℕ := centeredWindowPath V u H
  have hV40 : 40 ≤ V := (le_max_left _ _).trans hV
  have hVr : (40 : ℝ) ≤ V := by exact_mod_cast hV40
  have hVN : 2 * (N + 1) ≤ V := (le_max_right _ _).trans hV
  have hVNr : 2 * ((N : ℝ) + 1) ≤ (V : ℝ) := by exact_mod_cast hVN
  have hband (j : ℕ) : 3 * (V : ℝ) / 4 - 1 ≤ (path j : ℝ) := by
    have hmin : ((min V u : ℕ) : ℝ) ≤ (path j : ℝ) := by
      exact_mod_cast (centeredWindowPathBounds V u H j).1
    rw [Nat.cast_min] at hmin
    exact (le_min (by have := Nat.cast_nonneg (α := ℝ) V; linarith) hu).trans hmin
  have hNpath (j : ℕ) : N ≤ path j := by
    exact_mod_cast (show (N : ℝ) ≤ (path j : ℝ) by linarith [hband j])
  have hdist (j : ℕ) : |(path j : ℝ) - (path (j + 1) : ℝ)| ≤ (H : ℝ) := by
    have hstep := centeredWindowPathStep V u H j
    have hleft : (path (j + 1) : ℝ) ≤ (path j : ℝ) + (H : ℝ) := by
      exact_mod_cast hstep.1
    have hright : (path j : ℝ) ≤ (path (j + 1) : ℝ) + (H : ℝ) := by
      exact_mod_cast hstep.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hslopes : ∀ j : ℕ, s (path j) * Real.sqrt (V : ℝ) ≤ (C + D) * Q ^ j :=
    hslope path (centeredWindowPathStarts V u H) hband hdist hspread
  have hstep (j : ℕ) : variation ψ (path j) (path (j + 1)) ≤ A * Q ^ j := by
    have hpow : 1 ≤ Q ^ j := one_le_pow₀ (by linarith)
    have hterm : 0 ≤ (C + D) * Q ^ j := by positivity
    have hnext : (C + D) * Q ^ j ≤ (C + D) * Q ^ (j + 1) := by
      simpa only [mul_one, pow_succ, mul_assoc] using
        mul_le_mul_of_nonneg_left (show 1 ≤ Q by linarith) hterm
    have hupper := hK.twoSidedVariationBoundOfScaledSlopes hV40 hscale
      (hNpath j) (hNpath (j + 1)) (hband j) (hband (j + 1)) (hdist j)
      ((hslopes j).trans hnext) (hslopes (j + 1))
    calc
      variation ψ (path j) (path (j + 1)) ≤
          Γ * c * ((C + D) * Q ^ (j + 1)) + 1 := hupper
      _ ≤ Γ * c * ((C + D) * Q ^ (j + 1)) + Q ^ j :=
        add_le_add le_rfl hpow
      _ = A * Q ^ j := by rw [pow_succ]; dsimp [A]; ring
  have hchain := variationAlongPathBound ψ path hA.le hQ r (fun j _ => hstep j)
  have hstart : path 0 = V := centeredWindowPathStarts V u H
  have hend : path r = u := centeredWindowPathEnds hforward hbackward
  rw [hstart, hend] at hchain
  exact hchain.trans (mul_le_mul_of_nonneg_left (by linarith : Q ^ r - 1 ≤ Q ^ r) hA.le)

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.centeredWindowPathStarts
#print axioms LambertDigits.Profiles.Adaptive.centeredWindowPathBounds
#print axioms LambertDigits.Profiles.Adaptive.centeredWindowPathStep
#print axioms LambertDigits.Profiles.Adaptive.centeredWindowPathEnds
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.pathScaledSlopeBound
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.variationBoundOfScaledSlope
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.twoSidedVariationBoundOfScaledSlopes
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centeredVariationBoundEventually
