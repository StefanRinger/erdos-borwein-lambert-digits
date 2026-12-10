import LambertDigits.Pisot.Transfer.ActiveScaleWindow

/-!
# The actual active scale and the chosen Poisson parameter

All limits run through every real scale Y → ∞. The only arithmetic growth
hypothesis is divergence of the active prime reciprocal sum; no density
assumption is added.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

/-- Mertens gives a uniform upper bound, even for arbitrarily thin
active prime sets. -/
theorem eventually_active_mass_le_two_log_log (f : ℕ → ℤ) :
    ∀ᶠ Y : ℝ in atTop, activeMass f Y ≤ 2 * Real.log (Real.log Y) := by
  obtain ⟨B, hB⟩ := LambertDigits.Arithmetic.Model.mertens_threshold
  obtain ⟨X, _hX, hM⟩ := hB 1 (by norm_num)
  have hll : Tendsto (fun Y : ℝ => Real.log (Real.log Y)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop X, hll.eventually_ge_atTop (|B| + 3)]
    with Y hYX hlog
  have hprime := (abs_le.mp (hM Y hYX)).2
  have hactive := active_mass_le_prime_reciprocal f Y
  linarith [le_abs_self B]

theorem y_le_active_n (f : ℕ → ℤ) {Y : ℝ} (hY : 0 ≤ Y) : Y ≤ activeN f Y := by
  have hD : (1 : ℝ) ≤ activeD f Y := by
    exact_mod_cast Nat.succ_le_of_lt (active_d_pos f Y)
  simpa only [one_mul, activeN] using mul_le_mul_of_nonneg_right hD hY

theorem active_n_pos (f : ℕ → ℤ) {Y : ℝ} (hY : 0 < Y) : 0 < activeN f Y :=
  mul_pos (by exact_mod_cast active_d_pos f Y) hY

theorem eventually_active_d_le_mass {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, (activeD f Y : ℝ) ≤ activeMass f Y := by
  filter_upwards [(active_nu_tendsto hdiv).eventually_ge_atTop 1] with Y hnu
  have hA : 0 < activeMass f Y := lt_of_lt_of_le (by norm_num) (active_mass_ge_two f Y)
  calc
    (activeD f Y : ℝ) ≤ Real.exp (Real.sqrt (activeNu f Y)) :=
      Nat.floor_le (Real.exp_pos _).le
    _ ≤ Real.exp (activeNu f Y) :=
      Real.exp_le_exp.mpr (Real.sqrt_le_self_iff.mpr (Or.inr hnu))
    _ = activeMass f Y := Real.exp_log hA

theorem eventually_active_mass_le_y (f : ℕ → ℤ) :
    ∀ᶠ Y : ℝ in atTop, activeMass f Y ≤ Y := by
  have hlog : Tendsto (fun Y : ℝ => Real.log Y / Y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_active_mass_le_two_log_log f,
    eventually_gt_atTop (1 : ℝ),
    hlog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with Y hA hY hratio
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hhalf := (div_lt_iff₀ hY0).mp hratio
  have hll := Real.log_le_self (Real.log_pos hY).le
  linarith

theorem eventually_active_d_le_y {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, (activeD f Y : ℝ) ≤ Y := by
  filter_upwards [eventually_active_d_le_mass hdiv, eventually_active_mass_le_y f]
    with Y hD hA
  exact hD.trans hA

/-- The entire model window eventually lies below the original scale Y. -/
theorem eventually_active_window_upper_le_y {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, activeWindowUpper f Y ≤ Y := by
  filter_upwards [eventually_active_d_le_y hdiv, eventually_gt_atTop (1 : ℝ)]
    with Y hD hY
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hN0 := active_n_pos f hY0
  have hA0 : 0 < activeMass f Y := lt_of_lt_of_le (by norm_num) (active_mass_ge_two f Y)
  have hNup : activeN f Y ≤ Y ^ (2 : ℕ) := by
    simpa only [activeN, pow_two] using mul_le_mul_of_nonneg_right hD hY0.le
  have hlogN : Real.log (activeN f Y) ≤ 2 * Real.log Y := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hN0 hNup
  have hpow : (16 : ℝ) ≤ activeMass f Y ^ (4 : ℕ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (active_mass_ge_two f Y) 4
    norm_num at h
    exact h
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hN0 _) hY0).mp
  rw [Real.log_rpow hN0]
  calc
    (activeMass f Y ^ (4 : ℕ))⁻¹ * Real.log (activeN f Y) ≤
        (activeMass f Y ^ (4 : ℕ))⁻¹ * (2 * Real.log Y) :=
      mul_le_mul_of_nonneg_left hlogN (by positivity)
    _ ≤ Real.log Y := by
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ (pow_pos hA0 4)).mpr
      calc
        2 * Real.log Y ≤ activeMass f Y ^ (4 : ℕ) * Real.log Y :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos hY).le
        _ = Real.log Y * activeMass f Y ^ (4 : ℕ) := mul_comm _ _

/-- An elementary adapter for the existing exponential-versus-polynomial limit. -/
theorem exp_half_div_pow_tendsto {A : ℝ → ℝ} (hA : Tendsto A atTop atTop) (n : ℕ) :
    Tendsto (fun Y => Real.exp (A Y / 2) / A Y ^ n) atTop atTop := by
  have h := ((Real.tendsto_exp_div_pow_atTop n).comp
    (hA.atTop_div_const (by norm_num : (0 : ℝ) < 2))).atTop_div_const
      (pow_pos (by norm_num : (0 : ℝ) < 2) n)
  exact h.congr (fun Y => by
    dsimp only [Function.comp_apply]
    rw [div_pow, div_div, div_mul_cancel₀ _ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))])

/-- The lower cutoff A^12 eventually lies in the actual model window. -/
theorem eventually_active_window_ge_lower {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, activeWindowLower f Y ≤ activeWindowUpper f Y := by
  have hA := active_mass_tendsto_at_top hdiv
  filter_upwards [eventually_active_mass_le_two_log_log f,
    (exp_half_div_pow_tendsto hA 16).eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with Y hupper hexp hY
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hN0 := active_n_pos f hY0
  have hA0 : 0 < activeMass f Y := lt_of_lt_of_le (by norm_num) (active_mass_ge_two f Y)
  have hpoly : activeMass f Y ^ (16 : ℕ) ≤ Real.exp (activeMass f Y / 2) := by
    simpa only [one_mul] using (le_div_iff₀ (pow_pos hA0 16)).mp hexp
  have hexpY : Real.exp (activeMass f Y / 2) ≤ Real.log Y := by
    calc
      _ ≤ Real.exp (Real.log (Real.log Y)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.log Y := Real.exp_log (Real.log_pos hY)
  have hlogNY : Real.log Y ≤ Real.log (activeN f Y) :=
    Real.log_le_log hY0 (y_le_active_n f hY0.le)
  have hdivbound : activeMass f Y ^ (12 : ℕ) ≤
      Real.log (activeN f Y) / activeMass f Y ^ (4 : ℕ) := by
    apply (le_div_iff₀ (pow_pos hA0 4)).mpr
    calc
      activeMass f Y ^ (12 : ℕ) * activeMass f Y ^ (4 : ℕ) =
          activeMass f Y ^ (16 : ℕ) := by ring
      _ ≤ Real.log (activeN f Y) := hpoly.trans (hexpY.trans hlogNY)
  have hlast : Real.log (activeN f Y) / activeMass f Y ^ (4 : ℕ) ≤
      activeWindowUpper f Y := by
    rw [activeWindowUpper, Real.rpow_def_of_pos hN0]
    have h := Real.add_one_le_exp
      (Real.log (activeN f Y) * (activeMass f Y ^ (4 : ℕ))⁻¹)
    simpa only [div_eq_mul_inv] using (by linarith :
      Real.log (activeN f Y) * (activeMass f Y ^ (4 : ℕ))⁻¹ ≤
        Real.exp (Real.log (activeN f Y) * (activeMass f Y ^ (4 : ℕ))⁻¹))
  exact hdivbound.trans hlast

theorem active_window_lower_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeWindowLower f) atTop atTop :=
  (tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp (active_mass_tendsto_at_top hdiv)

theorem active_window_upper_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeWindowUpper f) atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_active_window_ge_lower hdiv)
    (active_window_lower_tendsto hdiv)

/-- The uniform Mertens theorem is instantiated here with the actual
paper parameters, which have already been controlled. -/
theorem exists_eventually_active_window_loss {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ Y : ℝ in atTop,
      activeMass f Y - 2 -
        activeWindowMass f (activeWindowLower f Y) (activeWindowUpper f Y) ≤
          16 * Real.log (activeMass f Y) + C₀ := by
  obtain ⟨C₀, X₀, hC₀, _hX₀, hbound⟩ := exists_active_window_loss_log_bound
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [(active_window_lower_tendsto hdiv).eventually_ge_atTop X₀,
    (active_window_upper_tendsto hdiv).eventually_ge_atTop X₀,
    eventually_active_window_ge_lower hdiv, eventually_active_window_upper_le_y hdiv,
    eventually_gt_atTop (1 : ℝ)] with Y hXL hXU hLU hUY hY
  exact hbound f (activeMass f Y) (activeN f Y) Y
    (lt_of_lt_of_le (by norm_num) (active_mass_ge_two f Y)) hY
    (y_le_active_n f (lt_trans zero_lt_one hY).le) hXL hXU hLU hUY

/-- At least half the active mass eventually lies in the model window.
The theorem holds without a quantitative divergence rate. -/
theorem eventually_active_window_mass_half {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      activeMass f Y / 2 ≤
        activeWindowMass f (activeWindowLower f Y) (activeWindowUpper f Y) ∧
      activeWindowMass f (activeWindowLower f Y) (activeWindowUpper f Y) ≤
        activeMass f Y := by
  obtain ⟨C₀, _hC₀, hbound⟩ := exists_eventually_active_window_loss hdiv
  filter_upwards [hbound,
    (active_mass_tendsto_at_top hdiv).eventually (eventually_log_loss_le_half C₀),
    eventually_active_window_ge_lower hdiv, eventually_active_window_upper_le_y hdiv]
    with Y hbound hsmall hLU hUY
  have hnonneg := (active_window_loss f
    (show 0 ≤ activeWindowLower f Y by dsimp [activeWindowLower]; positivity)
    hLU hUY).1
  constructor <;> linarith

/-- The nonzero prime value chosen and fixed for the pivots at each scale. -/
def activePivotValue (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (Y : ℝ) : ℤ :=
  maximalPrimeValueClass f C hC
    (activeWindowPrimes f (activeWindowLower f Y) (activeWindowUpper f Y))

/-- The actual Poisson parameter of the selected prime-value class. -/
def activeModelMass (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (Y : ℝ) : ℝ :=
  primeValueMass f
    (activeWindowPrimes f (activeWindowLower f Y) (activeWindowUpper f Y))
    (activePivotValue f C hC Y)

theorem active_pivot_value_spec (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (Y : ℝ) :
    activePivotValue f C hC Y ≠ 0 ∧ |(activePivotValue f C hC Y : ℝ)| ≤ C :=
  ⟨maximal_prime_value_class_ne_zero _ _ _ _, maximal_prime_value_class_bound _ _ _ _⟩

/-- The two actual masses are comparable at every sufficiently large scale. -/
theorem eventually_active_model_mass_bounds {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      activeMass f Y / (2 * (primeValueAlphabet C).card) ≤ activeModelMass f C hC Y ∧
        activeModelMass f C hC Y ≤ activeMass f Y := by
  filter_upwards [eventually_active_window_mass_half hdiv] with Y hhalf
  let P := activeWindowPrimes f (activeWindowLower f Y) (activeWindowUpper f Y)
  have hP : ∀ p ∈ P, p.Prime ∧ f p ≠ 0 := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hp'.1).2, hp'.2.2⟩
  have hmax := maximal_prime_value_mass_bounds hC P hP hbound
  change activeWindowMass f (activeWindowLower f Y) (activeWindowUpper f Y) /
      (primeValueAlphabet C).card ≤ activeModelMass f C hC Y ∧
    activeModelMass f C hC Y ≤
      activeWindowMass f (activeWindowLower f Y) (activeWindowUpper f Y) at hmax
  refine ⟨?_, hmax.2.trans hhalf.2⟩
  calc
    activeMass f Y / (2 * (primeValueAlphabet C).card) =
        (activeMass f Y / 2) / (primeValueAlphabet C).card := by rw [div_mul_eq_div_div]
    _ ≤ activeWindowMass f (activeWindowLower f Y) (activeWindowUpper f Y) /
        (primeValueAlphabet C).card :=
      div_le_div_of_nonneg_right hhalf.1 (Nat.cast_nonneg _)
    _ ≤ activeModelMass f C hC Y := hmax.1

theorem active_model_mass_tendsto {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeModelMass f C hC) atTop atTop := by
  have hcard : (0 : ℝ) < (primeValueAlphabet C).card := by
    exact_mod_cast Finset.card_pos.mpr (prime_value_alphabet_nonempty hC)
  have hc : (0 : ℝ) < (2 * ((primeValueAlphabet C).card : ℝ))⁻¹ := by positivity
  apply tendsto_atTop_mono' atTop ?_ ((active_mass_tendsto_at_top hdiv).const_mul_atTop hc)
  filter_upwards [eventually_active_model_mass_bounds hC hbound hdiv] with Y hb
  simpa only [div_eq_mul_inv, mul_comm] using hb.1

/-- The exact logarithmic rate of the Poisson parameter actually chosen. -/
theorem log_active_model_mass_ratio_tendsto {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => Real.log (activeModelMass f C hC Y) /
      Real.log (activeMass f Y)) atTop (𝓝 1) := by
  have hcard : (0 : ℝ) < (primeValueAlphabet C).card := by
    exact_mod_cast Finset.card_pos.mpr (prime_value_alphabet_nonempty hC)
  have hc : (0 : ℝ) < (2 * ((primeValueAlphabet C).card : ℝ))⁻¹ := by positivity
  apply log_ratio_tendsto_one_of_mul_bounds hc (active_mass_tendsto_at_top hdiv)
  filter_upwards [eventually_active_model_mass_bounds hC hbound hdiv] with Y hb
  constructor
  · simpa only [div_eq_mul_inv, mul_comm] using hb.1
  · exact hb.2

#print axioms eventually_active_window_ge_lower
#print axioms eventually_active_window_mass_half
#print axioms eventually_active_model_mass_bounds
#print axioms log_active_model_mass_ratio_tendsto

end LambertDigits.Pisot.Transfer

set_option pp.proofs false in
#print LambertDigits.Pisot.Transfer.active_mass_tendsto_at_top
set_option pp.proofs false in
#print LambertDigits.Pisot.Transfer.prime_value_alphabet_card
set_option pp.proofs false in
#print LambertDigits.Pisot.Transfer.active_window_loss
set_option pp.proofs false in
#print LambertDigits.Pisot.Transfer.exists_eventually_active_window_loss
set_option pp.proofs false in
#print LambertDigits.Pisot.Transfer.eventually_active_window_mass_half
set_option pp.proofs false in
#print LambertDigits.Pisot.Transfer.active_pivot_value_spec
set_option pp.proofs false in
#print LambertDigits.Pisot.Transfer.eventually_active_model_mass_bounds
set_option pp.proofs false in
#print LambertDigits.Pisot.Transfer.active_model_mass_tendsto
set_option pp.proofs false in
#print LambertDigits.Pisot.Transfer.log_active_model_mass_ratio_tendsto
