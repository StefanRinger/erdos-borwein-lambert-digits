import LambertDigits.Normality.Divergence.Exponential.PaperParameters
import LambertDigits.Resonance.Geometry.Converse.AtomConstants

/-!
# Shared literal active parameters for local atoms and card coverage

Every scale depends on the divergence datum d. Lambda is the actual active
mass A(Y), mu is the actual active-window intensity, and mu/lambda tends to
one. No kappa field or active Mertens hypothesis is used.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters

variable {a : ℕ}

def lambda (d : MStarDataDiv a) (Y : ℕ) : ℝ := d.activeScale (Y : ℝ)
def nu (d : MStarDataDiv a) (Y : ℕ) : ℝ := log (lambda d Y)
abbrev D (d : MStarDataDiv a) := d.dilationNat
abbrev N (d : MStarDataDiv a) := d.activeSampleSizeNat
abbrev ell (d : MStarDataDiv a) := d.wordLengthNat
abbrev H0 (d : MStarDataDiv a) := d.tailPaddingNat
abbrev J (d : MStarDataDiv a) := d.truncationLengthNat
abbrev Q (d : MStarDataDiv a) := d.modulusNat
def T (d : MStarDataDiv a) (B Y : ℕ) : ℕ := D d Y * (J d B Y + 1)
def w (d : MStarDataDiv a) (Y : ℕ) : ℕ := ⌊lambda d Y ^ (12 : ℕ)⌋₊
def z (d : MStarDataDiv a) (Y : ℕ) : ℝ := d.activeWindowUpper (Y : ℝ)
def primes (d : MStarDataDiv a) (Y : ℕ) : Finset ℕ := d.activeWindowPrimes (Y : ℝ)
def mu (d : MStarDataDiv a) (Y : ℕ) : ℝ := d.activeWindowMass (Y : ℝ)
def L0 (d : MStarDataDiv a) (Y : ℕ) : ℕ := ⌈nu d Y ^ (9 / 10 : ℝ)⌉₊
def cellH (d : MStarDataDiv a) (Y : ℕ) : ℕ := poissonCellHeight (mu d Y)
def atomDelta (d : MStarDataDiv a) (κ : ℝ) (Y : ℕ) : ℝ := cellWidth κ (cellH d Y)
def atomK (d : MStarDataDiv a) (κ : ℝ) (Y : ℕ) : ℕ :=
  atomGap (a : ℝ) κ (cellH d Y) (L0 d Y)
def varrho (d : MStarDataDiv a) (Y : ℕ) : ℝ :=
  ∏ p ∈ (D d Y).primesLE, (1 - (p : ℝ)⁻¹)
def logCellH (d : MStarDataDiv a) (Y : ℕ) : ℝ := log (cellH d Y : ℝ)
def blockStep (d : MStarDataDiv a) (κ : ℝ) (Y : ℕ) : ℕ := atomK d κ Y + L0 d Y
def atomTheta (d : MStarDataDiv a) (κ C : ℝ) (Y : ℕ) : ℝ :=
  C * atomDelta d κ Y / varrho d Y

/-- Paper: par:orders, exact active logarithmic scale.
-/
theorem nu_eq (d : MStarDataDiv a) (Y : ℕ) : nu d Y = d.activeNu (Y : ℝ) :=
  (d.activeNu_eq (Y : ℝ)).symm

/-- Paper: par:orders, exact sample size.
-/
theorem N_cast (d : MStarDataDiv a) (Y : ℕ) :
    (N d Y : ℝ) = d.activeSampleSize (Y : ℝ) := d.activeSampleSizeNat_cast Y

/-- Paper: par:orders, actual upper prime cutoff.
-/
theorem z_eq (d : MStarDataDiv a) (Y : ℕ) :
    z d Y = (N d Y : ℝ) ^ ((lambda d Y ^ (4 : ℕ))⁻¹) := by
  rw [z, d.activeWindowUpper_eq, N_cast]
  rfl

/-- Paper: par:orders, exact active window.
-/
theorem primes_eq_window (d : MStarDataDiv a) (Y : ℕ) :
    primes d Y = activePrimeWindow d.P₀ (w d Y) (z d Y) := by
  unfold primes
  rw [d.activeWindowPrimes_eq_filter]
  rfl

/-- Paper: lem:model (Lemma F.6), the true mean sums over the literal window. -/
theorem mu_eq_sum (d : MStarDataDiv a) (Y : ℕ) :
    mu d Y = ∑ p ∈ activePrimeWindow d.P₀ (w d Y) (z d Y), (p : ℝ)⁻¹ := by
  rw [mu, d.activeWindowMass_eq_sum_inv, ← primes_eq_window]
  rfl

/-- Paper: par:orders, active mass diverges on every natural scale.
-/
theorem lambda_tendsto (d : MStarDataDiv a) : Tendsto (lambda d) atTop atTop :=
  d.activeScale_tendsto.comp tendsto_natCast_atTop_atTop

/-- Paper: par:orders, active logarithmic mass diverges.
-/
theorem nu_tendsto (d : MStarDataDiv a) : Tendsto (nu d) atTop atTop :=
  Real.tendsto_log_atTop.comp (lambda_tendsto d)

/-- Paper: par:orders, true integer dilations diverge.
-/
theorem D_tendsto (d : MStarDataDiv a) : Tendsto (D d) atTop atTop :=
  d.activeDilation_tendsto.comp tendsto_natCast_atTop_atTop

/-- Paper: par:orders, true integer sample sizes diverge.
-/
theorem N_tendsto (d : MStarDataDiv a) : Tendsto (fun Y => (N d Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp d.activeSampleSizeNat_tendsto

/-- Paper: par:orders, actual word lengths diverge.
-/
theorem ell_tendsto (d : MStarDataDiv a) : Tendsto (ell d) atTop atTop :=
  d.wordLengthNat_tendsto

/-- Paper: par:orders, positive actual moduli.
-/
theorem Q_pos (d : MStarDataDiv a) (Y : ℕ) : 0 < Q d Y := d.modulusNat_pos Y

/-- Paper: par:orders, positive actual dilations.
-/
theorem D_pos (d : MStarDataDiv a) (Y : ℕ) : 0 < D d Y := d.dilationNat_pos Y

/-- Paper: par:orders, every retained dilation divides the actual modulus.
-/
theorem dilation_dvd_Q (d : MStarDataDiv a) (Y : ℕ) {r : ℕ}
    (hr : r ∈ Ioc (D d Y / 2) (D d Y)) : r ∣ Q d Y :=
  dvd_dilationCRTModulus (by have := (mem_Ioc.mp hr).1; omega) (mem_Ioc.mp hr).2

/-- Paper: lem:model (Lemma F.6), nonnegative actual prime intensity. -/
theorem mu_nonneg (d : MStarDataDiv a) (Y : ℕ) : 0 ≤ mu d Y :=
  d.activeWindowMass_nonneg (Y : ℝ)

/-- Paper: lem:model (Lemma F.6), full active intensity asymptotic to A. -/
theorem mu_div_lambda_tendsto (d : MStarDataDiv a) :
    Tendsto (fun Y => mu d Y / lambda d Y) atTop (𝓝 1) :=
  d.activeWindowMass_ratio_nat_tendsto_one

/-- Paper: lem:model (Lemma F.6), explicit active intensity bounds with no density constant. -/
theorem mu_bounds_eventually (d : MStarDataDiv a) :
    ∀ᶠ Y in atTop, lambda d Y / 2 ≤ mu d Y ∧ mu d Y ≤ lambda d Y :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually d.eventually_activeWindowMass_bounds

/-- Paper: lem:model (Lemma F.6), actual active prime intensity diverges. -/
theorem mu_tendsto (d : MStarDataDiv a) : Tendsto (mu d) atTop atTop :=
  d.activeWindowMass_tendsto.comp tendsto_natCast_atTop_atTop

/-- Paper: par:orders, logarithmic mass is negligible relative to active mass.
-/
theorem nu_div_lambda_tendsto_zero (d : MStarDataDiv a) :
    Tendsto (fun Y => nu d Y / lambda d Y) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, nu] using
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (lambda_tendsto d)

/-- Paper: par:orders, the literal truncation has quadratic active size.
-/
theorem J_add_one_le_two_lambda_sq_eventually (d : MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, (J d B Y : ℝ) + 1 ≤ 2 * lambda d Y ^ (2 : ℕ) :=
  d.eventually_truncationLengthNat_sq_bound hB

/-- Paper: par:orders, prime support of the actual CRT modulus.
-/
theorem Q_prime_support (d : MStarDataDiv a) (Y : ℕ) :
    ∀ p ∈ (Q d Y).factorization.support, p ≤ D d Y := by
  intro p hp
  rw [Nat.support_factorization] at hp
  exact dilationCRTModulus_prime_support (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

/-- Paper: par:orders, each small-prime cap exceeds the true dilation cutoff.
-/
theorem Q_prime_power (d : MStarDataDiv a) (Y : ℕ) {p : ℕ}
    (hp : p ∈ smallPrimeWindow (D d Y)) : D d Y < p ^ (Q d Y).factorization p :=
  dilationCRTModulus_small_prime_power (mem_smallPrimeWindow.mp hp).1
    (mem_smallPrimeWindow.mp hp).2

/-- Paper: par:orders, the actual CRT modulus grows more slowly than every sample power.
-/
theorem Q_le_N_rpow_eventually (d : MStarDataDiv a) (epsilon : ℝ)
    (hepsilon : 0 < epsilon) :
    ∀ᶠ Y in atTop, (Q d Y : ℝ) ≤ (N d Y : ℝ) ^ epsilon :=
  d.eventually_modulusNat_le_sampleSize_rpow epsilon hepsilon

/-- Paper: par:orders, the actual ambient offsets fit in the true sample.
-/
theorem T_le_N_eventually (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, T d B Y ≤ N d Y := by
  filter_upwards [(d.truncationLengthNat_div_scale_tendsto_zero hB).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (2 : ℕ)] with Y hJ hY
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hb := (div_le_iff₀ hYpos).mp hJ
  have hj : d.truncationLengthNat B Y + 1 ≤ Y := by
    have hr : (d.truncationLengthNat B Y : ℝ) + 1 ≤ (Y : ℝ) := by linarith
    exact_mod_cast hr
  exact Nat.mul_le_mul_left (d.dilationNat Y) hj

end LambertDigits.Normality.Divergence.Exponential.ActiveParameters

namespace LambertDigits.Normality.Divergence.Exponential.ModelData
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: lem:model (Lemma F.6), the model mean is the actual active prime intensity. -/
theorem mean_eq_paper {B : ℕ} (h : C.PaperParameters B) (Y : ℕ) :
    C.mean Y = ActiveParameters.mu d Y := C.mean_eq_actual h Y

/-- Paper: lem:model (Lemma F.6), the model mean diverges from the actual class hypothesis. -/
theorem mean_tendsto_of_paperParameters {B : ℕ} (h : C.PaperParameters B) :
    Tendsto C.mean atTop atTop := by
  change Tendsto (fun Y => C.mean Y) atTop atTop
  simpa only [C.mean_eq_paper h] using ActiveParameters.mu_tendsto d

end LambertDigits.Normality.Divergence.Exponential.ModelData
