import LambertDigits.Profiles.Adaptive.LocalClass

/-!
# Comparing two root windows through a common integer interval

The additive error is retained explicitly. Absorbing it requires a separate
divergent-spread argument; no positive lower bound on slopes is assumed here.
-/

noncomputable section
open Filter Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: app:profile-comparison (Appendix F.10.1).
The algebraic comparison of lower and upper slope bounds on one interval.
-/
theorem slopeComparisonOfBounds {Γ L sa sb x : ℝ} (hΓ : 0 < Γ) (hL : 0 < L)
    (hlower : sb / Γ * L - 1 ≤ x) (hupper : x ≤ Γ * sa * L + 1) :
    sb ≤ Γ ^ 2 * sa + 2 * Γ / L := by
  have hboth : sb / Γ * L ≤ Γ * sa * L + 2 := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hboth hΓ.le
  have hleft : Γ * (sb / Γ * L) = sb * L := by
    calc
      Γ * (sb / Γ * L) = (sb / Γ * Γ) * L := by ring
      _ = sb * L := by rw [div_mul_cancel₀ _ hΓ.ne']
  rw [hleft] at hscaled
  have hproduct : sb * L ≤ Γ ^ 2 * sa * L + 2 * Γ := by nlinarith
  have hquotient := (le_div_iff₀ hL).mpr hproduct
  simpa only [add_div, mul_div_cancel_right₀ _ hL.ne'] using hquotient

/-- Paper: app:profile-comparison (Appendix F.10.1).
Two windows with a common nonempty integer interval compare their slopes
with the exact error `2 * Γ / L`, where `L` is the interval length.
-/
theorem ProfileClass.slopeComparisonOfCommonInterval
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {a b l u : ℕ}
    (ha : N ≤ a) (hb : N ≤ b) (hal : a ≤ l) (hbl : b ≤ l) (hlu : l < u)
    (hau : (u : ℝ) ≤ (a : ℝ) + c * Real.sqrt (a : ℝ))
    (hbu : (u : ℝ) ≤ (b : ℝ) + c * Real.sqrt (b : ℝ)) :
    s b ≤ Γ ^ 2 * s a + 2 * Γ / ((u : ℝ) - (l : ℝ)) := by
  have hΓ : 0 < Γ := lt_of_lt_of_le (by norm_num) hK.gammaGeOne
  have hL : 0 < (u : ℝ) - (l : ℝ) := sub_pos.mpr (by exact_mod_cast hlu)
  exact slopeComparisonOfBounds hΓ hL (hK.window b hb l u hbl hlu hbu).1
    (hK.window a ha l u hal hlu hau).2

/-- Paper: app:profile-comparison (Appendix F.10.1).
The comparison works in both directions on the very same common interval.
-/
theorem ProfileClass.slopeComparisonsOfCommonInterval
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {a b l u : ℕ}
    (ha : N ≤ a) (hb : N ≤ b) (hal : a ≤ l) (hbl : b ≤ l) (hlu : l < u)
    (hau : (u : ℝ) ≤ (a : ℝ) + c * Real.sqrt (a : ℝ))
    (hbu : (u : ℝ) ≤ (b : ℝ) + c * Real.sqrt (b : ℝ)) :
    (s b ≤ Γ ^ 2 * s a + 2 * Γ / ((u : ℝ) - (l : ℝ))) ∧
      (s a ≤ Γ ^ 2 * s b + 2 * Γ / ((u : ℝ) - (l : ℝ))) :=
  ⟨hK.slopeComparisonOfCommonInterval ha hb hal hbl hlu hau hbu,
    hK.slopeComparisonOfCommonInterval hb ha hbl hal hlu hbu hau⟩

/-- Paper: app:profile-comparison (Appendix F.10.1).
A uniform lower square-root bound inside the paper's central range.
-/
theorem sqrtLowerBoundInCentralRange {V a : ℕ} (hV : 40 ≤ V)
    (ha : 3 * (V : ℝ) / 4 - 1 ≤ (a : ℝ)) :
    (17 / 20 : ℝ) * Real.sqrt (V : ℝ) ≤ Real.sqrt (a : ℝ) := by
  have hVr : (40 : ℝ) ≤ V := by exact_mod_cast hV
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  have hsqV := Real.sq_sqrt (Nat.cast_nonneg V)
  have hsqa := Real.sq_sqrt (Nat.cast_nonneg a)
  nlinarith

/-- Paper: app:profile-comparison (Appendix F.10.1).
The two forward root windows contain a common integer interval of length
at least `c * sqrt V / 2`. The numerical thresholds only absorb rounding;
they hold eventually for every fixed positive `c`.
-/
theorem commonIntegerIntervalOfRootSeparation {c : ℝ} (hc : 0 < c)
    {V a b : ℕ} (hV : 40 ≤ V) (hscale : 120 ≤ c * Real.sqrt (V : ℝ))
    (ha : 3 * (V : ℝ) / 4 - 1 ≤ (a : ℝ))
    (hb : 3 * (V : ℝ) / 4 - 1 ≤ (b : ℝ))
    (hdist : |(a : ℝ) - (b : ℝ)| ≤ (⌈c * Real.sqrt (V : ℝ) / 3⌉₊ : ℝ)) :
    ∃ l u : ℕ, a ≤ l ∧ b ≤ l ∧ l < u ∧
      c * Real.sqrt (V : ℝ) / 2 ≤ (u : ℝ) - (l : ℝ) ∧
      (u : ℝ) ≤ (a : ℝ) + c * Real.sqrt (a : ℝ) ∧
      (u : ℝ) ≤ (b : ℝ) + c * Real.sqrt (b : ℝ) := by
  let H : ℕ := ⌈c * Real.sqrt (V : ℝ) / 3⌉₊
  let L : ℕ := ⌈c * Real.sqrt (V : ℝ) / 2⌉₊
  have hH : (H : ℝ) < c * Real.sqrt (V : ℝ) / 3 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hL : (L : ℝ) < c * Real.sqrt (V : ℝ) / 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hLpos : 0 < L := Nat.ceil_pos.mpr (by linarith)
  have hsum (d : ℕ) (hd : 3 * (V : ℝ) / 4 - 1 ≤ (d : ℝ)) :
      (H : ℝ) + (L : ℝ) ≤ c * Real.sqrt (d : ℝ) := by
    have hsqrt := sqrtLowerBoundInCentralRange hV hd
    have hmul := mul_le_mul_of_nonneg_left hsqrt hc.le
    nlinarith
  have hmaxa : ((max a b : ℕ) : ℝ) ≤ (a : ℝ) + (H : ℝ) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      have h := (abs_le.mp hdist).1
      change -(H : ℝ) ≤ (a : ℝ) - (b : ℝ) at h
      linarith
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (Nat.cast_nonneg H)
  have hmaxb : ((max a b : ℕ) : ℝ) ≤ (b : ℝ) + (H : ℝ) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_right (Nat.cast_nonneg H)
    · rw [max_eq_left hba]
      have h := (abs_le.mp hdist).2
      change (a : ℝ) - (b : ℝ) ≤ (H : ℝ) at h
      linarith
  refine ⟨max a b, max a b + L, le_max_left _ _, le_max_right _ _, by omega, ?_, ?_, ?_⟩
  · simp only [Nat.cast_add, add_sub_cancel_left]
    exact Nat.le_ceil _
  · simp only [Nat.cast_add]
    linarith [hsum a ha]
  · simp only [Nat.cast_add]
    linarith [hsum b hb]

/-- Paper: app:profile-comparison (Appendix F.10.1).
The exact two-sided adjacent-window comparison, with additive error
`4 * Γ / (c * sqrt V)` and no divergent-spread hypothesis.
-/
theorem ProfileClass.slopeComparisonsOfRootSeparation
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {V a b : ℕ}
    (hV : 40 ≤ V) (hscale : 120 ≤ c * Real.sqrt (V : ℝ))
    (haN : N ≤ a) (hbN : N ≤ b)
    (ha : 3 * (V : ℝ) / 4 - 1 ≤ (a : ℝ))
    (hb : 3 * (V : ℝ) / 4 - 1 ≤ (b : ℝ))
    (hdist : |(a : ℝ) - (b : ℝ)| ≤ (⌈c * Real.sqrt (V : ℝ) / 3⌉₊ : ℝ)) :
    (s b ≤ Γ ^ 2 * s a + 4 * Γ / (c * Real.sqrt (V : ℝ))) ∧
      (s a ≤ Γ ^ 2 * s b + 4 * Γ / (c * Real.sqrt (V : ℝ))) := by
  obtain ⟨l,u,hal,hbl,hlu,hlen,hau,hbu⟩ :=
    commonIntegerIntervalOfRootSeparation hK.widthPos hV hscale ha hb hdist
  have hcomp := hK.slopeComparisonsOfCommonInterval haN hbN hal hbl hlu hau hbu
  have hL : 0 < (u : ℝ) - (l : ℝ) := sub_pos.mpr (by exact_mod_cast hlu)
  have hroot : 0 < c * Real.sqrt (V : ℝ) := by linarith
  have herror : 2 * Γ / ((u : ℝ) - (l : ℝ)) ≤ 4 * Γ / (c * Real.sqrt (V : ℝ)) := by
    apply (div_le_div_iff₀ hL hroot).mpr
    have hΓ : 0 ≤ 4 * Γ := by linarith [hK.gammaGeOne]
    have hmul := mul_le_mul_of_nonneg_left hlen hΓ
    nlinarith
  exact ⟨hcomp.1.trans (add_le_add le_rfl herror),
    hcomp.2.trans (add_le_add le_rfl herror)⟩

/-- Paper: app:profile-comparison (Appendix F.10.1).
For every fixed positive window constant, the paper's adjacent-window
comparison holds uniformly at all sufficiently large integer centres.
Only the lower central-range bounds are needed for this estimate.
-/
theorem ProfileClass.slopeComparisonsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    ∀ᶠ V : ℕ in atTop, ∀ a b : ℕ,
      3 * (V : ℝ) / 4 - 1 ≤ (a : ℝ) →
      3 * (V : ℝ) / 4 - 1 ≤ (b : ℝ) →
      |(a : ℝ) - (b : ℝ)| ≤ (⌈c * Real.sqrt (V : ℝ) / 3⌉₊ : ℝ) →
      (s b ≤ Γ ^ 2 * s a + 4 * Γ / (c * Real.sqrt (V : ℝ))) ∧
        (s a ≤ Γ ^ 2 * s b + 4 * Γ / (c * Real.sqrt (V : ℝ))) := by
  have hsqrt : Tendsto (fun V : ℕ => Real.sqrt (V : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hscale : Tendsto (fun V : ℕ => c * Real.sqrt (V : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hK.widthPos hsqrt
  filter_upwards [eventually_ge_atTop (max 40 (2 * (N + 1))),
    hscale.eventually_ge_atTop 120] with V hV hroot
  intro a b ha hb hdist
  have hV40 : 40 ≤ V := (le_max_left _ _).trans hV
  have hVN : 2 * (N + 1) ≤ V := (le_max_right _ _).trans hV
  have hVNr : 2 * ((N : ℝ) + 1) ≤ (V : ℝ) := by exact_mod_cast hVN
  have haN : N ≤ a := by exact_mod_cast (show (N : ℝ) ≤ (a : ℝ) by linarith)
  have hbN : N ≤ b := by exact_mod_cast (show (N : ℝ) ≤ (b : ℝ) by linarith)
  exact hK.slopeComparisonsOfRootSeparation hV40 hroot haN hbN ha hb hdist

#print axioms slopeComparisonOfBounds
#print axioms ProfileClass.slopeComparisonOfCommonInterval
#print axioms ProfileClass.slopeComparisonsOfCommonInterval
#print axioms sqrtLowerBoundInCentralRange
#print axioms commonIntegerIntervalOfRootSeparation
#print axioms ProfileClass.slopeComparisonsOfRootSeparation
#print axioms ProfileClass.slopeComparisonsEventually

end LambertDigits.Profiles.Adaptive
