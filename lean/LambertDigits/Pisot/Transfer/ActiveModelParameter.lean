import LambertDigits.Pisot.Transfer.ActiveScaleBounds
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleScalesAssembly
import Mathlib.Data.Nat.Prime.Factorial

/-! # Concrete integer model parameters of the active Pisot scale

The offset set and modulus are the actual quantities from the paper.
The modulus bound follows by reparametrizing the sampling estimate.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

def activeH (f : ℕ → ℤ) (c Y : ℝ) : ℕ := ⌈3 * activeNu f Y / c⌉₊

def activeShifts (f : ℕ → ℤ) (c Y : ℝ) : Finset ℤ :=
  Finset.Icc (-(((activeH f c Y + 1) * activeD f Y : ℕ) : ℤ))
    (((activeD f Y * (activeEll f Y + activeH f c Y + 1) : ℕ) : ℤ))

/-- Primes above D are coprime to the sampling modulus. -/
theorem prime_coprime_framework_modulus {p D : ℕ} (hp : p.Prime) (hDp : D < p) :
    p.Coprime (LambertDigits.Foundations.Entropy.frameworkModulus D) := by
  have hL : LambertDigits.Arithmetic.Model.divisorModulus D ∣ D.factorial := by
    apply LambertDigits.Arithmetic.Model.divisor_modulus_dvd
    intro d hd
    exact Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have hLcop : p.Coprime (LambertDigits.Arithmetic.Model.divisorModulus D) :=
    Nat.Coprime.of_dvd_right hL (hp.coprime_factorial_of_lt hDp)
  have hPcop : p.Coprime (∏ q ∈ LambertDigits.Foundations.Entropy.frameworkPrimes D, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hqP := LambertDigits.Foundations.Entropy.framework_primes_prime D q hq
    have hqD : q ≤ D := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
    exact Nat.coprime_of_lt_prime hqP.ne_zero (hqD.trans_lt hDp) hp
  exact Nat.Coprime.mul_right hLcop hPcop

/-- Exact identification with the previously checked quantities. -/
theorem active_reparametrization (f : ℕ → ℤ) (Y : ℝ) :
    LambertDigits.Arithmetic.Model.PaperParameter.lambda (Real.exp (Real.exp (activeMass f Y))) =
        activeMass f Y ∧
    LambertDigits.Arithmetic.Model.PaperParameter.nu (Real.exp (Real.exp (activeMass f Y))) =
        activeNu f Y ∧
    LambertDigits.Arithmetic.Model.PaperParameter.D (Real.exp (Real.exp (activeMass f Y))) =
        activeD f Y := by
  simp [LambertDigits.Arithmetic.Model.PaperParameter.lambda, LambertDigits.Arithmetic.Model.PaperParameter.nu,
    LambertDigits.Arithmetic.Model.PaperParameter.D, activeNu, activeD]

theorem log_active_modulus_le {f : ℕ → ℤ} {Y : ℝ}
    (hnu : 1 ≤ activeNu f Y) :
    Real.log (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤
      86 * activeMass f Y ^ (13 : ℕ) := by
  let X := Real.exp (Real.exp (activeMass f Y))
  obtain ⟨hlam, hnuX, hDX⟩ := active_reparametrization f Y
  have hA1 : 1 ≤ LambertDigits.Arithmetic.Model.PaperParameter.lambda X := by
    change 1 ≤ LambertDigits.Arithmetic.Model.PaperParameter.lambda (Real.exp (Real.exp (activeMass f Y)))
    rw [hlam]
    linarith [active_mass_ge_two f Y]
  have hnu1 : 1 ≤ LambertDigits.Arithmetic.Model.PaperParameter.nu X := by
    change 1 ≤ LambertDigits.Arithmetic.Model.PaperParameter.nu (Real.exp (Real.exp (activeMass f Y)))
    rwa [hnuX]
  have hQ := LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_le_parameter hA1 hnu1
  have hQreal : (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤
      (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ) := by
    rw [← hDX]
    exact_mod_cast hQ
  have hQpos : (0 : ℝ) < LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) := by
    exact_mod_cast LambertDigits.Foundations.Entropy.framework_modulus_pos (activeD f Y)
  calc
    _ ≤ Real.log (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℝ) := Real.log_le_log hQpos hQreal
    _ ≤ 86 * LambertDigits.Arithmetic.Model.PaperParameter.lambda X ^ 13 :=
      LambertDigits.Arithmetic.Model.PaperParameter.log_Q_le hA1 hnu1
    _ = _ := by rw [show LambertDigits.Arithmetic.Model.PaperParameter.lambda X = activeMass f Y from hlam]

/-- The existing modulus satisfies the uniform eighth-power sieve condition. -/
theorem eventually_active_modulus_le {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤
      activeN f Y ^ (1 / 8 : ℝ) := by
  filter_upwards [eventually_active_mass_le_two_log_log f,
    (active_nu_tendsto hdiv).eventually_ge_atTop 1,
    (exp_half_div_pow_tendsto (active_mass_tendsto_at_top hdiv) 13).eventually_ge_atTop 688,
    eventually_gt_atTop (1 : ℝ)] with Y hA hnu hexp hY
  have hA0 : 0 < activeMass f Y := lt_of_lt_of_le (by norm_num) (active_mass_ge_two f Y)
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hN0 := active_n_pos f hY0
  have hexp' : 688 * activeMass f Y ^ (13 : ℕ) ≤ Real.exp (activeMass f Y / 2) :=
    (le_div_iff₀ (pow_pos hA0 13)).mp hexp
  have hexplog : Real.exp (activeMass f Y / 2) ≤ Real.log Y := by
    calc
      _ ≤ Real.exp (Real.log (Real.log Y)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log (Real.log_pos hY)
  have hlogYN : Real.log Y ≤ Real.log (activeN f Y) :=
    Real.log_le_log hY0 (y_le_active_n f hY0.le)
  have hQ0 : (0 : ℝ) < LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) := by
    exact_mod_cast LambertDigits.Foundations.Entropy.framework_modulus_pos (activeD f Y)
  apply (Real.log_le_log_iff hQ0 (Real.rpow_pos_of_pos hN0 _)).mp
  rw [Real.log_rpow hN0]
  have hlogQ := log_active_modulus_le hnu
  linarith

theorem eventually_active_mass_le_two_log_log_n (f : ℕ → ℤ) :
    ∀ᶠ Y : ℝ in atTop, activeMass f Y ≤ 2 * Real.log (Real.log (activeN f Y)) := by
  filter_upwards [eventually_active_mass_le_two_log_log f,
    eventually_gt_atTop (1 : ℝ)] with Y hA hY
  have hlog : Real.log Y ≤ Real.log (activeN f Y) :=
    Real.log_le_log (by linarith) (y_le_active_n f (by linarith))
  have hloglog := Real.log_le_log (Real.log_pos hY) hlog
  linarith

/-- The entire bilateral length is smaller than the active mass. -/
theorem eventually_active_length_le_mass {f : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      ((activeEll f Y + 2 * activeH f c Y + 3 : ℕ) : ℝ) ≤ activeMass f Y := by
  have hA := active_mass_tendsto_at_top hdiv
  have hlog1 : Tendsto (fun Y => activeNu f Y / activeMass f Y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hA
  have hlog2 : Tendsto (fun Y => activeNu f Y ^ (2 : ℕ) / activeMass f Y)
      atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp hA
    simpa only [Real.rpow_two, Real.rpow_one, Function.comp_def, activeNu] using h
  have hinv : Tendsto (fun Y => (activeMass f Y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hA
  have hsum : Tendsto (fun Y =>
      (activeNu f Y ^ (2 : ℕ) + 6 * activeNu f Y / c + 6) / activeMass f Y)
      atTop (𝓝 0) := by
    have h := (hlog2.add ((hlog1.const_mul 6).div_const c)).add (hinv.const_mul 6)
    norm_num at h
    convert h using 1
    congr 1
    funext Y
    ring
  filter_upwards [(active_nu_tendsto hdiv).eventually_ge_atTop 0,
    hsum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with Y hnu hsumY
  have hA0 : 0 < activeMass f Y := lt_of_lt_of_le (by norm_num) (active_mass_ge_two f Y)
  have hsum' := (div_lt_iff₀ hA0).mp hsumY
  have hL := Nat.ceil_lt_add_one (sq_nonneg (activeNu f Y))
  have hH := Nat.ceil_lt_add_one
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hnu) hc.le)
  change (activeEll f Y : ℝ) < activeNu f Y ^ (2 : ℕ) + 1 at hL
  change (activeH f c Y : ℝ) < 3 * activeNu f Y / c + 1 at hH
  push_cast
  have hco : 6 * activeNu f Y / c = 2 * (3 * activeNu f Y / c) := by ring
  rw [hco] at hsum'
  linarith

theorem active_shifts_card (f : ℕ → ℤ) (c Y : ℝ) :
    (activeShifts f c Y).card =
      activeD f Y * (activeEll f Y + 2 * activeH f c Y + 2) + 1 := by
  rw [activeShifts, Int.card_Icc]
  have heq : (((activeD f Y * (activeEll f Y + activeH f c Y + 1) : ℕ) : ℤ) + 1 -
      -(((activeH f c Y + 1) * activeD f Y : ℕ) : ℤ)) =
      ((activeD f Y * (activeEll f Y + 2 * activeH f c Y + 2) + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast]

theorem active_shifts_diameter (f : ℕ → ℤ) (c Y : ℝ)
    {t u : ℤ} (ht : t ∈ activeShifts f c Y) (hu : u ∈ activeShifts f c Y) :
    |(t : ℝ) - u| ≤ (activeD f Y : ℝ) *
      ((activeEll f Y : ℝ) + 2 * activeH f c Y + 2) := by
  obtain ⟨htl, htu⟩ := mem_Icc.mp ht
  obtain ⟨hul, huu⟩ := mem_Icc.mp hu
  have htl' : -(((activeH f c Y : ℝ) + 1) * activeD f Y) ≤ t := by
    exact_mod_cast htl
  have htu' : (t : ℝ) ≤ (activeD f Y : ℝ) *
      ((activeEll f Y : ℝ) + activeH f c Y + 1) := by exact_mod_cast htu
  have hul' : -(((activeH f c Y : ℝ) + 1) * activeD f Y) ≤ u := by
    exact_mod_cast hul
  have huu' : (u : ℝ) ≤ (activeD f Y : ℝ) *
      ((activeEll f Y : ℝ) + activeH f c Y + 1) := by exact_mod_cast huu
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem eventually_active_shifts_card {f : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ((activeShifts f c Y).card : ℝ) ≤ activeMass f Y ^ (3 : ℕ) := by
  filter_upwards [eventually_active_length_le_mass hc hdiv,
    eventually_active_d_le_mass hdiv] with Y hlen hD
  have hD1 : (1 : ℝ) ≤ activeD f Y := by
    exact_mod_cast Nat.succ_le_of_lt (active_d_pos f Y)
  have hA1 : 1 ≤ activeMass f Y := by linarith [active_mass_ge_two f Y]
  have hcard : ((activeShifts f c Y).card : ℝ) ≤
      (activeD f Y : ℝ) * ((activeEll f Y + 2 * activeH f c Y + 3 : ℕ) : ℝ) := by
    rw [active_shifts_card]
    push_cast
    nlinarith
  calc
    _ ≤ (activeD f Y : ℝ) * ((activeEll f Y + 2 * activeH f c Y + 3 : ℕ) : ℝ) := hcard
    _ ≤ activeMass f Y * activeMass f Y := mul_le_mul hD hlen (by positivity) (by positivity)
    _ = activeMass f Y ^ (2 : ℕ) := (pow_two _).symm
    _ ≤ _ := pow_le_pow_right₀ hA1 (by decide : 2 ≤ 3)

theorem eventually_active_shifts_diameter {f : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ t ∈ activeShifts f c Y,
      ∀ u ∈ activeShifts f c Y, |(t : ℝ) - u| < activeMass f Y ^ (12 : ℕ) := by
  filter_upwards [eventually_active_shifts_card hc hdiv] with Y hcard t ht u hu
  have hdiam := active_shifts_diameter f c Y ht hu
  have hdiamcard : |(t : ℝ) - u| ≤ ((activeShifts f c Y).card : ℝ) := by
    rw [active_shifts_card]
    push_cast
    linarith
  exact (hdiamcard.trans hcard).trans_lt
    (pow_lt_pow_right₀ (by linarith [active_mass_ge_two f Y] : 1 < activeMass f Y)
      (by decide : 3 < 12))

end LambertDigits.Pisot.Transfer
