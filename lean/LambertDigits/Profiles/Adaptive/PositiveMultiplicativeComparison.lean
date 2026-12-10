import LambertDigits.Profiles.Adaptive.PositiveSlopeChains

/-! # Local absorption on the full central band

The divergent spread is used at every large integer in the central band.
Consequently the multiplicative comparison is uniform in the number of
steps, including the wider flat-scale comparison in Proposition.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:positive
(Proposition F.32). The upper central square-root comparison.
-/
theorem sqrtUpperBoundInCentralRange {V a : ℕ} (hV : 40 ≤ V)
    (ha : (a : ℝ) ≤ 5*(V : ℝ)/4+1) :
    sqrt (a : ℝ) ≤ 2*sqrt (V : ℝ) := by
  have hVr : (40 : ℝ) ≤ V := by exact_mod_cast hV
  apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
  nlinarith [sq_sqrt (Nat.cast_nonneg a), sq_sqrt (Nat.cast_nonneg V)]

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:positive
(Proposition F.32). Divergence gives an arbitrarily large scaled slope,
uniformly at every integer of the full central band.
-/
theorem ProfileClass.centralScaledSlopeLowerEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (A : ℝ) :
    ∀ᶠ V : ℕ in atTop, ∀ a : ℕ,
      3*(V : ℝ)/4-1 ≤ (a : ℝ) → (a : ℝ) ≤ 5*(V : ℝ)/4+1 →
        A ≤ s a*sqrt (V : ℝ) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hs.eventually_ge_atTop (2*max A 0))
  filter_upwards [eventually_ge_atTop (max 40 (2*(M+N+1)))] with V hV
  intro a hlo hhi
  have hV40 : 40 ≤ V := (le_max_left _ _).trans hV
  have hVM : 2*(M+N+1) ≤ V := (le_max_right _ _).trans hV
  have hVMr : 2*((M : ℝ)+(N : ℝ)+1) ≤ (V : ℝ) := by exact_mod_cast hVM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have haM : M ≤ a := by exact_mod_cast (show (M : ℝ) ≤ (a : ℝ) by linarith)
  have haN : N ≤ a := by exact_mod_cast (show (N : ℝ) ≤ (a : ℝ) by linarith)
  have hlarge := hM a haM
  have hroot := mul_le_mul_of_nonneg_left (sqrtUpperBoundInCentralRange hV40 hhi)
    (hK.slopeNonneg a haN)
  have hA := le_max_left A 0
  linarith

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:positive
(Proposition F.32). The additive comparison error is absorbed locally,
before iteration, giving the exact paper factor Q=2 Gamma squared.
-/
theorem ProfileClass.multiplicativeSlopeComparisonsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ V : ℕ in atTop, ∀ a b : ℕ,
      3*(V : ℝ)/4-1 ≤ (a : ℝ) → (a : ℝ) ≤ 5*(V : ℝ)/4+1 →
      3*(V : ℝ)/4-1 ≤ (b : ℝ) → (b : ℝ) ≤ 5*(V : ℝ)/4+1 →
      |(a : ℝ)-(b : ℝ)| ≤ (⌈c*sqrt (V : ℝ)/3⌉₊ : ℝ) →
        s b ≤ (2*Γ^2)*s a ∧ s a ≤ (2*Γ^2)*s b := by
  filter_upwards [hK.slopeComparisonsEventually,
    hK.centralScaledSlopeLowerEventually hs (4*Γ/c),
    eventually_ge_atTop (max 40 (2*(N+1)))] with V hcompare hlower hV
  intro a b ha ha' hb hb' hdist
  have hV40 : 40 ≤ V := (le_max_left _ _).trans hV
  have hVN : 2*(N+1) ≤ V := (le_max_right _ _).trans hV
  have hVNr : 2*((N : ℝ)+1) ≤ (V : ℝ) := by exact_mod_cast hVN
  have haN : N ≤ a := by exact_mod_cast (show (N : ℝ) ≤ (a : ℝ) by linarith)
  have hbN : N ≤ b := by exact_mod_cast (show (N : ℝ) ≤ (b : ℝ) by linarith)
  have hroot : 0 < sqrt (V : ℝ) := sqrt_pos.mpr
    (by exact_mod_cast (show 0 < V by omega))
  have hΓ : 1 ≤ Γ^2 := by nlinarith [hK.gammaGeOne]
  have herrA : 4*Γ/(c*sqrt (V : ℝ)) ≤ s a := by
    rw [← div_div]
    exact (div_le_iff₀ hroot).mpr (hlower a ha ha')
  have herrB : 4*Γ/(c*sqrt (V : ℝ)) ≤ s b := by
    rw [← div_div]
    exact (div_le_iff₀ hroot).mpr (hlower b hb hb')
  have hsa : s a ≤ Γ^2*s a := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hΓ (hK.slopeNonneg a haN)
  have hsb : s b ≤ Γ^2*s b := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hΓ (hK.slopeNonneg b hbN)
  have h := hcompare a b ha hb hdist
  constructor
  · nlinarith
  · nlinarith

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:positive
(Proposition F.32). Two-sided finite iteration with no additive loss.
-/
theorem multiplicativeRecurrenceBounds {x : ℕ → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q)
    (hstep : ∀ j, x (j+1) ≤ Q*x j ∧ x j ≤ Q*x (j+1)) (r : ℕ) :
    x r ≤ Q^r*x 0 ∧ x 0 ≤ Q^r*x r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hforward := mul_le_mul_of_nonneg_left ih.1 hQ
      have hbackward := mul_le_mul_of_nonneg_left (hstep r).2 (pow_nonneg hQ r)
      rw [pow_succ]
      constructor <;> nlinarith [(hstep r).1]

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:positive
(Proposition F.32). Every stopped root-window path in the full central
band transports the slope by Q^r in both directions.
-/
theorem ProfileClass.centeredMultiplicativeSlopeBoundsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ V : ℕ in atTop, ∀ u r : ℕ,
      3*(V : ℝ)/4-1 ≤ (u : ℝ) → (u : ℝ) ≤ 5*(V : ℝ)/4+1 →
      u ≤ V+r*⌈c*sqrt (V : ℝ)/3⌉₊ →
      V ≤ u+r*⌈c*sqrt (V : ℝ)/3⌉₊ →
        s V/(2*Γ^2)^r ≤ s u ∧ s u ≤ (2*Γ^2)^r*s V := by
  filter_upwards [hK.multiplicativeSlopeComparisonsEventually hs] with V hV
  intro u r hu hu' hforward hbackward
  let H : ℕ := ⌈c*sqrt (V : ℝ)/3⌉₊
  let path : ℕ → ℕ := centeredWindowPath V u H
  have hband (j : ℕ) :
      3*(V : ℝ)/4-1 ≤ (path j : ℝ) ∧ (path j : ℝ) ≤ 5*(V : ℝ)/4+1 := by
    have hb := centeredWindowPathBounds V u H j
    have hlo : ((min V u : ℕ) : ℝ) ≤ (path j : ℝ) := by exact_mod_cast hb.1
    have hhi : (path j : ℝ) ≤ ((max V u : ℕ) : ℝ) := by exact_mod_cast hb.2
    rw [Nat.cast_min] at hlo
    rw [Nat.cast_max] at hhi
    have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
    exact ⟨(le_min (by linarith) hu).trans hlo,
      hhi.trans (max_le (by linarith) hu')⟩
  have hstep (j : ℕ) : |(path j : ℝ)-(path (j+1) : ℝ)| ≤ (H : ℝ) := by
    have ht := centeredWindowPathStep V u H j
    have h1 : (path (j+1) : ℝ) ≤ (path j : ℝ)+(H : ℝ) := by exact_mod_cast ht.1
    have h2 : (path j : ℝ) ≤ (path (j+1) : ℝ)+(H : ℝ) := by exact_mod_cast ht.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hQ : 0 < 2*Γ^2 := by nlinarith [hK.gammaGeOne]
  have hb := multiplicativeRecurrenceBounds (x := fun j => s (path j)) hQ.le
    (fun j => hV (path j) (path (j+1)) (hband j).1 (hband j).2
      (hband (j+1)).1 (hband (j+1)).2 (hstep j)) r
  have hstart : path 0 = V := centeredWindowPathStarts V u H
  have hend : path r = u := centeredWindowPathEnds hforward hbackward
  simp only [hstart,hend] at hb
  exact ⟨(div_le_iff₀ (pow_pos hQ r)).mpr (by simpa only [mul_comm] using hb.2), hb.1⟩

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centralScaledSlopeLowerEventually
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.multiplicativeSlopeComparisonsEventually
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centeredMultiplicativeSlopeBoundsEventually
