import LambertDigits.Foundations.Analytic.RealFrameModulus
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleScalesAssembly

/-! All literal the corresponding statement orders, simultaneously on both real output scales.
Only D, ell and H are rounded, exactly as in the paper. N remains real.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: par:orders, the complete list of orders with
literal M = #(D/2,D], L-star, ell, H, L' = ell+H, and real sample N.
-/
structure RealFrameOrders (lam nu : ℝ → ℝ) (D : ℝ → ℕ) (N : ℝ → ℝ)
    (ell H : ℝ → ℕ) (mu : ℝ → ℝ) : Prop where
  logarithmicDilation :
    Tendsto (fun Y => log (D Y : ℝ) - sqrt (nu Y)) atTop (𝓝 0)
  dilationCard : ∀ Y : ℝ, (D Y : ℝ) / 3 ≤ ((LambertDigits.Foundations.Entropy.dilations (D Y)).card : ℝ)
  modulus : ∀ᶠ Y : ℝ in atTop,
    (LambertDigits.Foundations.Entropy.frameworkModulus (D Y) : ℝ) ≤ exp (6 * (D Y : ℝ)) ∧
      exp (6 * (D Y : ℝ)) ≤ N Y ^ (1 / 8 : ℝ)
  padding : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, (H Y : ℝ) ≤ C * lam Y
  scaleSmall : Tendsto (fun Y => lam Y / (ell Y : ℝ)) atTop (𝓝 0)
  paddingSmall : Tendsto (fun Y => (H Y : ℝ) / (ell Y : ℝ)) atTop (𝓝 0)
  readBounds : ∀ᶠ Y : ℝ in atTop,
    ((D Y * (ell Y + H Y + 1) + 1 : ℕ) : ℝ) ≤ lam Y ^ (3 : ℕ) ∧
      ((D Y * (ell Y + H Y + 1) + 1 : ℕ) : ℝ) /
        (((LambertDigits.Foundations.Entropy.dilations (D Y)).card : ℝ) * ell Y) ≤ 4
  mean : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, |mu Y - lam Y| ≤ C * nu Y

/-- Paper: par:orders, a common proof from a divergent real
scale and the actual prime-window mean estimate.
-/
theorem realFrameOrdersOfScale (scale mu : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hupper : ∀ᶠ Y : ℝ in atTop, scale Y ≤ 2 * log (log Y))
    (hmean : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      |mu Y - scale Y| ≤ C * RealCoverage.logScale scale Y)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    RealFrameOrders scale (RealCoverage.logScale scale) (RealCoverage.dilation scale)
      (fun Y => (RealCoverage.dilation scale Y : ℝ) * Y)
      (RealCoverage.wordLength scale) (fun Y => ⌈Cpad * scale Y⌉₊) mu := by
  refine ⟨RealCoverage.logDilationErrorTendstoZero scale hscale, ?_,
    RealCoverage.frameModulusOrdersEventually scale hscale hupper,
    ⟨Cpad + 1, by linarith, RealCoverage.paddingLeScaleEventually scale hscale hCpad⟩,
    RealCoverage.scaleDivWordLengthTendstoZero scale hscale,
    RealCoverage.paddingDivWordLengthTendstoZero scale hscale hCpad, ?_, hmean⟩
  · intro Y
    have h := RealCoverage.dilationHalfCardLower (RealCoverage.dilation scale Y)
    have hp : (0 : ℝ) ≤ RealCoverage.dilation scale Y := by positivity
    linarith
  · exact RealCoverage.frameReadCardBoundsEventually scale hscale hCpad

/-- Paper: par:orders, all orders on the literal active real
scale A(Y), with the true active prime window, real N=D(Y)Y, and exact H0.
-/
theorem realActiveFrameOrders {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) :
    RealFrameOrders d.activeScale d.activeNu d.activeDilation d.activeSampleSize
      d.activeWordLength (fun Y => ⌈4 * d.activeScale Y / (η * log (B : ℝ))⌉₊)
      d.activeWindowMass := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hC : 0 ≤ 4 / (η * log (B : ℝ)) := by positivity
  have hm : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      |d.activeWindowMass Y - d.activeScale Y| ≤ C * RealCoverage.logScale d.activeScale Y := by
    obtain ⟨C, hC, hmean⟩ := d.activeWindowMass_error
    refine ⟨16 + C, by linarith, ?_⟩
    filter_upwards [hmean, d.activeNu_tendsto.eventually_ge_atTop 1] with Y hm hnu
    rw [RealCoverage.activeLogScaleEq]
    nlinarith
  have h := realFrameOrdersOfScale d.activeScale d.activeWindowMass d.activeScale_tendsto
    d.eventually_activeScale_le_two_log_log hm hC
  have hpad : (fun Y => ⌈(4 / (η * log (B : ℝ))) * d.activeScale Y⌉₊) =
      (fun Y => ⌈4 * d.activeScale Y / (η * log (B : ℝ))⌉₊) := by
    funext Y
    congr 1
    ring
  rw [show RealCoverage.logScale d.activeScale = d.activeNu from
    funext (RealCoverage.activeLogScaleEq d),
    show RealCoverage.dilation d.activeScale = d.activeDilation from
      funext (RealCoverage.activeDilationEq d),
    show RealCoverage.wordLength d.activeScale = d.activeWordLength from rfl, hpad] at h
  exact h

/-- Paper: par:orders, all orders on the literal additive
real scale log log Y, including the true open-lower prime-window mass.
-/
theorem realAdditiveFrameOrders {B : ℕ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) :
    RealFrameOrders LambertDigits.Arithmetic.Model.PaperParameter.lambda LambertDigits.Arithmetic.Model.PaperParameter.nu
      LambertDigits.Arithmetic.Model.PaperParameter.D LambertDigits.Arithmetic.Model.PaperParameter.N LambertDigits.Arithmetic.Model.PaperParameter.ell
      (fun Y => ⌈4 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / (η * log (B : ℝ))⌉₊)
      LambertDigits.Foundations.Entropy.ExampleParameters.mu := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hC : 0 ≤ 4 / (η * log (B : ℝ)) := by positivity
  have hupper : ∀ᶠ Y : ℝ in atTop,
      LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ≤ 2 * log (log Y) := by
    filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 0] with Y hY
    change log (log Y) ≤ 2 * log (log Y)
    change 0 ≤ log (log Y) at hY
    linarith
  have hm : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      |LambertDigits.Foundations.Entropy.ExampleParameters.mu Y - LambertDigits.Arithmetic.Model.PaperParameter.lambda Y| ≤
        C * RealCoverage.logScale LambertDigits.Arithmetic.Model.PaperParameter.lambda Y :=
    ⟨21, by norm_num, LambertDigits.Foundations.Entropy.ExampleParameters.mu_distance⟩
  have h := realFrameOrdersOfScale LambertDigits.Arithmetic.Model.PaperParameter.lambda LambertDigits.Foundations.Entropy.ExampleParameters.mu
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto hupper hm hC
  have hpad : (fun Y => ⌈(4 / (η * log (B : ℝ))) * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y⌉₊) =
      (fun Y => ⌈4 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / (η * log (B : ℝ))⌉₊) := by
    funext Y
    congr 1
    ring
  rw [hpad] at h
  exact h

end LambertDigits.Foundations.Analytic
