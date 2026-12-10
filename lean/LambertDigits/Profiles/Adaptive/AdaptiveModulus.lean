import LambertDigits.Profiles.Adaptive.AdaptivePrimeWindow
import LambertDigits.Arithmetic.Model.ModelAssumptions
import LambertDigits.Foundations.Entropy.FrameworkParameter
import Mathlib.Data.Nat.Prime.Factorial

/-! # The literal frame modulus at the adaptive scale -/
noncomputable section
open Filter Real Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the actual frame modulus.
-/
theorem primeProductDvd (P : Finset ℕ) {Q : ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ Q) :
    (∏ p ∈ P, p) ∣ Q := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hpP ih =>
    rw [prod_insert hpP]
    have hp : p.Prime := hprime p (mem_insert_self p P)
    have hP : ∀ q ∈ P, q.Prime := fun q hq => hprime q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ P, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes hp (hP q hq)).mpr
      intro he
      exact hpP (he.symm ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p P))
      (ih hP (fun q hq => hdvd q (mem_insert_of_mem hq)))

/-- Paper: prop:positive (Proposition F.32), the actual frame modulus.
-/
theorem frameModulusDvdOfSquareReserve {D Q : ℕ} (hD : 1 ≤ D)
    (hreserve : ∀ d : ℕ, 0 < d → d ≤ D ^ 2 → d ∣ Q) :
    frameworkModulus D ∣ Q := by
  have hL : LambertDigits.Arithmetic.Model.divisorModulus D ∣ Q := by
    apply LambertDigits.Arithmetic.Model.divisor_modulus_dvd
    intro d hd
    obtain ⟨hd0, hdD⟩ := mem_Icc.mp hd
    exact hreserve d hd0 (by nlinarith)
  have hprime : ∀ p ∈ ((range (D+1)).filter Nat.Prime), p.Prime := fun p hp => (mem_filter.mp hp).2
  have hpdiv (p : ℕ) (hp : p ∈ ((range (D+1)).filter Nat.Prime)) : p ∣ Q / LambertDigits.Arithmetic.Model.divisorModulus D := by
    have hpP := hprime p hp
    have hpD : p ≤ D := by
      have hh := mem_range.mp (mem_filter.mp hp).1
      omega
    have hpQ : p ∣ Q := hreserve p hpP.pos (by nlinarith)
    have hLp : LambertDigits.Arithmetic.Model.divisorModulus D ∣ Q / p := by
      apply LambertDigits.Arithmetic.Model.divisor_modulus_dvd
      intro d hd
      obtain ⟨hd0, hdD⟩ := mem_Icc.mp hd
      apply (Nat.dvd_div_iff_mul_dvd hpQ).mpr
      exact hreserve (p * d) (Nat.mul_pos hpP.pos hd0) (by nlinarith)
    apply (Nat.dvd_div_iff_mul_dvd hL).mpr
    simpa only [mul_comm] using (Nat.dvd_div_iff_mul_dvd hpQ).mp hLp
  have hprod := primeProductDvd (((range (D+1)).filter Nat.Prime)) hprime hpdiv
  change LambertDigits.Arithmetic.Model.divisorModulus D * (∏ p ∈ ((range (D+1)).filter Nat.Prime), p) ∣ Q
  exact (Nat.dvd_div_iff_mul_dvd hL).mp hprod

/-- Paper: prop:positive (Proposition F.32), primes above D are coprime
to the lcm-times-squarefree-product frame modulus.
-/
theorem primeCoprimeFrameModulus {p D : ℕ} (hp : p.Prime) (hDp : D < p) :
    p.Coprime (frameworkModulus D) := by
  have hL : LambertDigits.Arithmetic.Model.divisorModulus D ∣ D.factorial := by
    apply LambertDigits.Arithmetic.Model.divisor_modulus_dvd
    intro d hd
    exact Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have hLcop : p.Coprime (LambertDigits.Arithmetic.Model.divisorModulus D) :=
    Nat.Coprime.of_dvd_right hL (hp.coprime_factorial_of_lt hDp)
  have hPcop : p.Coprime (∏ q ∈ (range (D+1)).filter Nat.Prime, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hqP := (mem_filter.mp hq).2
    have hqD : q ≤ D := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
    exact Nat.coprime_of_lt_prime hqP.ne_zero (hqD.trans_lt hDp) hp
  exact Nat.Coprime.mul_right hLcop hPcop

/-- Paper: prop:positive (Proposition F.32), the adaptive modulus divides
the already controlled larger arithmetic modulus.
-/
theorem frameModulusLeReserve
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, frameworkModulus (dilation s Y) ≤ LambertDigits.Arithmetic.Model.PaperParameter.Q Y := by
  filter_upwards [dilationLeFrameBound hK hs,lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1] with Y hD hlam hnu
  apply Nat.le_of_dvd (LambertDigits.Arithmetic.Model.PaperParameter.Q_pos Y)
  apply frameModulusDvdOfSquareReserve (Nat.succ_le_of_lt (dilationPos s Y))
  intro d hd hdD
  apply LambertDigits.Arithmetic.Model.PaperParameter.dvd_Q_of_le_D_sq hlam hnu hd
  exact hdD.trans (Nat.pow_le_pow_left hD 2)

/-- Paper: prop:positive (Proposition F.32), the frame modulus is below
every positive power of the actual new sample scale N=DY.
-/
theorem frameModulusPowerBound
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ Y : ℝ in atTop, (frameworkModulus (dilation s Y) : ℝ) ≤ (sampleScale s Y)^a := by
  filter_upwards [frameModulusLeReserve hK hs,
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_Q_le_N_rpow (a/2) (by positivity),
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_D_le_Y,eventually_gt_atTop (0 : ℝ)]
    with Y hQ hpow hD hY
  have hNold : LambertDigits.Arithmetic.Model.PaperParameter.N Y ≤ Y^2 := by
    change (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ)*Y ≤ Y^2
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hD hY.le
  calc
    (frameworkModulus (dilation s Y) : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.Q Y := by exact_mod_cast hQ
    _ ≤ (LambertDigits.Arithmetic.Model.PaperParameter.N Y)^(a/2) := hpow
    _ ≤ (Y^2)^(a/2) := Real.rpow_le_rpow (LambertDigits.Arithmetic.Model.PaperParameter.N_pos hY).le hNold (by positivity)
    _ = Y^a := by
      calc
        (Y^2)^(a/2) = Y^((2 : ℝ)*(a/2)) :=
          (Real.rpow_natCast_mul hY.le 2 (a/2)).symm
        _ = Y^a := by congr 1;ring
    _ ≤ (sampleScale s Y)^a := Real.rpow_le_rpow hY.le (scaleLeSample s hY.le) ha.le

/-- Paper: prop:positive (Proposition F.32), all model-window primes
lie above the adaptive modulus primes.
-/
theorem primeWindowAboveDilation
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∀ p ∈ primeWindow s Y, dilation s Y < p := by
  filter_upwards [dilationLeFrameBound hK hs,lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 16] with Y hD hlam hnu p hp
  have hold := LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda (by linarith) hnu
  have hlow := (mem_filter.mp hp).2
  have hpow : lambda Y ≤ lambda Y^12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hlam (by norm_num : (1 : ℕ) ≤ 12)
  have hDr : (dilation s Y : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y := by exact_mod_cast hD
  have hlt : (dilation s Y : ℝ) < p := by linarith
  exact_mod_cast hlt

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.frameModulusDvdOfSquareReserve
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.primeCoprimeFrameModulus
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.frameModulusPowerBound
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.primeWindowAboveDilation
