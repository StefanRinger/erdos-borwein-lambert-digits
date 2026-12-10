import LambertDigits.Normality.Divergence.ZeroScales

/-!
# The active mass in the literal resonant prime window

Only full-prime Mertens estimates bound the discarded ends. The active
set has no prescribed density or speed of divergence.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: app:zero-blocks (Appendix F.4), the literal resonant prime
window is nonempty geometrically and lies below its output scale.
-/
theorem eventually_zeroWindow_geometry (P : Set ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (Real.sqrt (activeMass P (N : ℝ))) ≤ (N : ℝ) ^ (1 / u) ∧
      (N : ℝ) ^ (1 / u) ≤ (N : ℝ) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hupper : ∀ᶠ N : ℕ in atTop,
      activeMass P (N : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    simpa only [primeIndicatorMass_eq] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (LambertDigits.Pisot.Transfer.eventually_active_mass_le_two_log_log (primeIndicator P))
  have hratio : Tendsto (fun N : ℕ =>
      (2 * u) * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, id_eq] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul
          (2 * u)
  filter_upwards [hupper, eventually_gt_atTop (1 : ℕ),
    hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with N hupperN hN hratioN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hA1 : 1 ≤ activeMass P (N : ℝ) :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ))
  have hsqrt : Real.sqrt (activeMass P (N : ℝ)) ≤ activeMass P (N : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hA1)
  have hprod : 2 * u * Real.log (Real.log (N : ℝ)) < Real.log (N : ℝ) := by
    rw [← mul_div_assoc] at hratioN
    exact (div_lt_one (Real.log_pos hN1)).mp hratioN
  constructor
  · rw [Real.rpow_def_of_pos hN0]
    apply Real.exp_le_exp.mpr
    rw [mul_one_div]
    apply (le_div_iff₀ hu0).mpr
    have h := mul_le_mul_of_nonneg_right (hsqrt.trans hupperN) hu0.le
    nlinarith
  · calc
      (N : ℝ) ^ (1 / u) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le ((div_le_one hu0).mpr hu)
      _ = _ := Real.rpow_one _

/-- Paper: zero:local, the exact logarithmic active
window loss, with a constant independent of the residue class and scale.
-/
theorem exists_eventually_zeroWindow_loss {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {u : ℝ} (hu : 1 ≤ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      activeMass P (N : ℝ) - 2 -
        (∑ p ∈ zeroActiveWindow P u N, (p : ℝ)⁻¹) ≤
          Real.log (activeMass P (N : ℝ)) / 2 + Real.log u + C := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hA : Tendsto (fun N : ℕ => activeMass P (N : ℝ)) atTop atTop :=
    (activeMass_tendsto_atTop hdiv).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL : Tendsto (fun N : ℕ => Real.exp (Real.sqrt (activeMass P (N : ℝ))))
      atTop atTop := Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp hA)
  have hU : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / u)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hu0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨B, hB⟩ := LambertDigits.Arithmetic.Model.mertens_threshold
  obtain ⟨X₁, _hX₁, hM₁⟩ := hB 1 (by norm_num)
  obtain ⟨X₂, _hX₂, hM₂⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  refine ⟨|B| + 2, by positivity, ?_⟩
  filter_upwards [eventually_zeroWindow_geometry P hu,
    hL.eventually_ge_atTop X₁, hU.eventually_ge_atTop X₂,
    eventually_gt_atTop (1 : ℕ)] with N hgeom hLX hUX hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hA0 : 0 ≤ activeMass P (N : ℝ) :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ))
  have hsmall := (abs_le.mp (hM₁ _ hLX)).2
  have hlarge := (abs_le.mp (hM₂ _ _ hUX hgeom.2)).2
  rw [Real.log_exp, Real.log_sqrt hA0] at hsmall
  have hlogU : Real.log (Real.log ((N : ℝ) ^ (1 / u))) =
      Real.log (Real.log (N : ℝ)) - Real.log u := by
    rw [Real.log_rpow hN0, Real.log_mul (one_div_ne_zero hu0.ne')
      (Real.log_pos hN1).ne', one_div, Real.log_inv]
    ring
  rw [hlogU] at hlarge
  have hloss := (LambertDigits.Pisot.Transfer.active_window_loss (primeIndicator P)
    (Real.exp_pos _).le hgeom.1 hgeom.2).2
  rw [primeIndicatorMass_eq] at hloss
  have hw : (zeroSmallCutoff P N : ℝ) ≤
      Real.exp (Real.sqrt (activeMass P (N : ℝ))) :=
    Nat.floor_le (Real.exp_pos _).le
  have hsub : LambertDigits.Pisot.Transfer.activeWindowPrimes (primeIndicator P)
      (Real.exp (Real.sqrt (activeMass P (N : ℝ)))) ((N : ℝ) ^ (1 / u)) ⊆
        zeroActiveWindow P u N := by
    rw [zeroActiveWindow_eq_existing]
    intro p hp
    obtain ⟨hp, hlow, hactive⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, hw.trans_lt hlow, hactive⟩
  have hsum : LambertDigits.Pisot.Transfer.activeWindowMass (primeIndicator P)
      (Real.exp (Real.sqrt (activeMass P (N : ℝ)))) ((N : ℝ) ^ (1 / u)) ≤
        ∑ p ∈ zeroActiveWindow P u N, (p : ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  linarith [le_abs_self B]

/-- Paper: zero:local, at least half the actual active
mass lies in the prescribed resonant window, on every large scale.
-/
theorem eventually_zeroActiveWindow_half {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ N : ℕ in atTop,
      4 ≤ activeMass P (N : ℝ) ∧
      activeMass P (N : ℝ) / 2 ≤
        ∑ p ∈ zeroActiveWindow P u N, (p : ℝ)⁻¹ := by
  obtain ⟨C, _hC, hbound⟩ := exists_eventually_zeroWindow_loss hdiv hu
  have hA : Tendsto (fun N : ℕ => activeMass P (N : ℝ)) atTop atTop :=
    (activeMass_tendsto_atTop hdiv).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hbound, hA.eventually_ge_atTop 4,
    hA.eventually (LambertDigits.Pisot.Transfer.eventually_log_loss_le_half (C + Real.log u))]
    with N hboundN hAN hsmall
  have hlog : 0 ≤ Real.log (activeMass P (N : ℝ)) :=
    Real.log_nonneg (by linarith)
  exact ⟨hAN, by linarith⟩

/-- Paper: zero:local, the exact printed atom estimate
for the actual active window, uniform in the count and on every large scale.
-/
theorem eventually_zeroActiveWindow_atoms {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      LambertDigits.Digits.Foundation.Resonant.bernoulliAtom (zeroActiveWindow P u N) k ≤
        2 / Real.sqrt (activeMass P (N : ℝ)) := by
  filter_upwards [eventually_zeroActiveWindow_half hdiv hu,
    (zeroSmallCutoff_tendsto hdiv).eventually_ge_atTop 8] with N hmass hw
  intro k
  exact activePrimeAtom_le_two_div_sqrt hw (zeroActiveWindow_subset_middle P u N)
    hmass.1 hmass.2 k

#check eventually_zeroWindow_geometry
#check exists_eventually_zeroWindow_loss
#check eventually_zeroActiveWindow_half
#check eventually_zeroActiveWindow_atoms
#print axioms eventually_zeroWindow_geometry
#print axioms exists_eventually_zeroWindow_loss
#print axioms eventually_zeroActiveWindow_half
#print axioms eventually_zeroActiveWindow_atoms

end LambertDigits.Normality.Divergence
