import LambertDigits.Profiles.Adaptive.WindowEnvelope

/-! # Two-sided slope transport along actual root-window chains

The additive error is retained until an explicit spread condition absorbs it.
The statements are uniform in path length and therefore also apply to the
growing central radii in Proposition.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:positive (Proposition F.32), the reverse affine
recurrence retains exactly the same geometric factor as forward transport.
-/
theorem reverseAffineRecurrenceBound {x : ℕ → ℝ} {A D : ℝ}
    (hA : 1 ≤ A) (hD : 0 ≤ D) (hx : ∀ j, 0 ≤ x j)
    (hback : ∀ j, x j ≤ A*x (j+1)+D) (r : ℕ) :
    x 0 ≤ (x r+D)*(2*A)^r := by
  induction r with
  | zero => simpa only [pow_zero,mul_one] using le_add_of_nonneg_right hD
  | succ r ih =>
      have hpow : 0 ≤ (2*A)^r := pow_nonneg (by linarith) r
      have hDmul : D ≤ A*D := by nlinarith
      have hxmul : A*x (r+1) ≤ 2*A*x (r+1) := by nlinarith [hx (r+1)]
      calc
        x 0 ≤ (x r+D)*(2*A)^r := ih
        _ ≤ (A*x (r+1)+D+D)*(2*A)^r :=
          mul_le_mul_of_nonneg_right (by linarith [hback r]) hpow
        _ ≤ ((x (r+1)+D)*(2*A))*(2*A)^r := by
          apply mul_le_mul_of_nonneg_right _ hpow
          nlinarith
        _ = (x (r+1)+D)*(2*A)^(r+1) := by rw [pow_succ]; ring

/-- Paper: prop:positive (Proposition F.32), both endpoint slope bounds
for any finite chain of genuine root-window comparisons.
-/
theorem ProfileClass.slopeChainBoundsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    ∀ᶠ V : ℕ in atTop, ∀ path : ℕ → ℕ,
      (∀ j, 3*(V : ℝ)/4-1 ≤ (path j : ℝ)) →
      (∀ j, |(path j : ℝ)-(path (j+1) : ℝ)| ≤
        (⌈c*sqrt (V : ℝ)/3⌉₊ : ℝ)) → ∀ r : ℕ,
      (s (path r)*sqrt (V : ℝ) ≤
        (s (path 0)*sqrt (V : ℝ)+4*Γ/c)*(2*Γ^2)^r) ∧
      (s (path 0)*sqrt (V : ℝ) ≤
        (s (path r)*sqrt (V : ℝ)+4*Γ/c)*(2*Γ^2)^r) := by
  filter_upwards [hK.slopeComparisonsEventually,
    eventually_ge_atTop (max 40 (2*(N+1)))] with V hcompare hV
  intro path hband hstep r
  have hV40 : 40 ≤ V := (le_max_left _ _).trans hV
  have hVN : 2*(N+1) ≤ V := (le_max_right _ _).trans hV
  have hNr : 2*((N : ℝ)+1) ≤ (V : ℝ) := by exact_mod_cast hVN
  have hNpath (j : ℕ) : N ≤ path j := by
    exact_mod_cast (show (N : ℝ) ≤ (path j : ℝ) by linarith [hband j])
  have hroot : 0 < sqrt (V : ℝ) := sqrt_pos.mpr
    (by exact_mod_cast (show 0 < V by omega))
  let x : ℕ → ℝ := fun j => s (path j)*sqrt (V : ℝ)
  have hx (j : ℕ) : 0 ≤ x j :=
    mul_nonneg (hK.slopeNonneg _ (hNpath j)) hroot.le
  have hA : 1 ≤ Γ^2 := by nlinarith [hK.gammaGeOne]
  have hD : 0 ≤ 4*Γ/c :=
    div_nonneg (by linarith [hK.gammaGeOne]) hK.widthPos.le
  have hcancel : (4*Γ/(c*sqrt (V : ℝ)))*sqrt (V : ℝ) = 4*Γ/c := by
    rw [← div_div, div_mul_cancel₀ _ hroot.ne']
  have hsteps (j : ℕ) : x (j+1) ≤ Γ^2*x j+4*Γ/c ∧
      x j ≤ Γ^2*x (j+1)+4*Γ/c := by
    have hc := hcompare (path j) (path (j+1)) (hband j) (hband (j+1)) (hstep j)
    constructor
    · have h := mul_le_mul_of_nonneg_right hc.1 hroot.le
      rw [add_mul,hcancel] at h
      simpa only [x,mul_assoc] using h
    · have h := mul_le_mul_of_nonneg_right hc.2 hroot.le
      rw [add_mul,hcancel] at h
      simpa only [x,mul_assoc] using h
  exact ⟨affineRecurrenceGeometricBound hA hD (hx 0) le_rfl
      (fun j => (hsteps j).1) r,
    reverseAffineRecurrenceBound hA hD hx (fun j => (hsteps j).2) r⟩

/-- Paper: prop:positive (Proposition F.32), the stopped central path
transports slopes in either direction over a specified number of root steps.
-/
theorem ProfileClass.centeredSlopeBoundsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    ∀ᶠ V : ℕ in atTop, ∀ u r : ℕ,
      3*(V : ℝ)/4-1 ≤ (u : ℝ) →
      u ≤ V+r*⌈c*sqrt (V : ℝ)/3⌉₊ →
      V ≤ u+r*⌈c*sqrt (V : ℝ)/3⌉₊ →
      (s u*sqrt (V : ℝ) ≤ (s V*sqrt (V : ℝ)+4*Γ/c)*(2*Γ^2)^r) ∧
      (s V*sqrt (V : ℝ) ≤ (s u*sqrt (V : ℝ)+4*Γ/c)*(2*Γ^2)^r) := by
  filter_upwards [hK.slopeChainBoundsEventually] with V hV
  intro u r hu hforward hbackward
  let H : ℕ := ⌈c*sqrt (V : ℝ)/3⌉₊
  let path : ℕ → ℕ := centeredWindowPath V u H
  have hband (j : ℕ) : 3*(V : ℝ)/4-1 ≤ (path j : ℝ) := by
    have hb : ((min V u : ℕ) : ℝ) ≤ (path j : ℝ) := by
      exact_mod_cast (centeredWindowPathBounds V u H j).1
    rw [Nat.cast_min] at hb
    exact (le_min (by have := Nat.cast_nonneg (α := ℝ) V; linarith) hu).trans hb
  have hstep (j : ℕ) : |(path j : ℝ)-(path (j+1) : ℝ)| ≤ (H : ℝ) := by
    have ht := centeredWindowPathStep V u H j
    have h1 : (path (j+1) : ℝ) ≤ (path j : ℝ)+(H : ℝ) := by exact_mod_cast ht.1
    have h2 : (path j : ℝ) ≤ (path (j+1) : ℝ)+(H : ℝ) := by exact_mod_cast ht.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hb := hV path hband hstep r
  have hstart : path 0 = V := centeredWindowPathStarts V u H
  have hend : path r = u := centeredWindowPathEnds hforward hbackward
  simpa only [hstart,hend] using hb

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.reverseAffineRecurrenceBound
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.slopeChainBoundsEventually
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centeredSlopeBoundsEventually
