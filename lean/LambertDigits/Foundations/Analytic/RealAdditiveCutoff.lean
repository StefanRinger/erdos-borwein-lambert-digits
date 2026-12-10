import LambertDigits.Foundations.Analytic.RealActiveCutoff
import LambertDigits.Foundations.Analytic.OutsideScales
import LambertDigits.Arithmetic.Model.ModelAssumptions

/-! literal real additive cutoff. The additive scale is literally
lambda(Y)=log(log Y), and N=(D:Real)*Y remains real. The auxiliary
all-prime datum supplies only its active set, never its active scale.
-/
noncomputable section
open Finset Filter Real
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential.PaperVariance
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the literal additive prime
window uses an open real lower boundary and a closed real upper boundary. -/
theorem realAdditiveWindowMembership {Y : ℝ} (hY : 0 < Y) (p : ℕ) :
    p ∈ LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y ↔
      p.Prime ∧ LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 12 < (p : ℝ) ∧
        (p : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.N Y ^
          ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹) := by
  unfold LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet
  simp only [mem_filter, mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (rpow_nonneg (LambertDigits.Arithmetic.Model.PaperParameter.N_pos hY).le _)]
  tauto

/-- Paper: lem:rest, lem:var (Lemma F.2), the exact omitted prime
set at the real additive sample size. -/
def realAdditiveVariancePrimes (Y : ℝ) : Finset ℕ :=
  truncatedOutsidePrimes additivePrimeCountData (LambertDigits.Arithmetic.Model.PaperParameter.D Y)
    (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y)
    (realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y))

/-- Paper: lem:rest, lem:var (Lemma F.2), the common reciprocal
mean at the literal additive scale, before the residue and signed shift. -/
def realAdditiveVarianceMean (Y : ℝ) : ℝ :=
  outsideMean additivePrimeCountData (LambertDigits.Arithmetic.Model.PaperParameter.D Y)
    (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y)
    (realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y))

/-- Paper: lem:rest, lem:var (Lemma F.2), the prescribed common
rounded center at the literal additive scale. -/
def realAdditiveVarianceCenter (Y : ℝ) : ℤ :=
  roundedCenter (realAdditiveVarianceMean Y)

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual additive
arithmetic progression source is admissible at every sufficiently large real Y. -/
theorem realAdditiveSampleAdmissible :
    ∀ᶠ Y : ℝ in atTop,
      2 * (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y) : ℝ) ≤
        LambertDigits.Arithmetic.Model.PaperParameter.N Y := by
  filter_upwards [LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_div_n_tendsto.eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2), eventually_gt_atTop (0 : ℝ)]
    with Y hratio hY
  have hh := (div_le_iff₀ (LambertDigits.Arithmetic.Model.PaperParameter.N_pos hY)).mp hratio
  linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), the true finite omitted
set is bounded by the unchanged real cube-root cutoff. -/
theorem realAdditiveVariancePrimesCard (Y : ℝ) :
    (realAdditiveVariancePrimes Y).card ≤ realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y) := by
  have hsub : realAdditiveVariancePrimes Y ⊆
      Ioc 0 (realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y)) := by
    intro p hp
    obtain ⟨hprime, _hD, hC, _⟩ :=
      (mem_truncatedOutsidePrimes additivePrimeCountData
        (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y)
        (realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y)) p).mp hp
    exact mem_Ioc.mpr ⟨hprime.pos, hC⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub

/-- Paper: lem:rest, lem:var (Lemma F.2), the four-prime truncation
size bound at the real additive sample size. -/
theorem realAdditiveVarianceCutSize :
    ∀ᶠ Y : ℝ in atTop,
      3 * LambertDigits.Arithmetic.Model.PaperParameter.N Y <
        ((realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y) + 1 : ℕ) : ℝ) ^ 4 :=
  LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto.eventually realVarianceCutSizeEventually

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual additive
pair-count boundary vanishes with `frameworkModulus D` and real N. -/
theorem realAdditiveVarianceBoundaryTendsto :
    Tendsto (fun Y : ℝ =>
      24 * (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y) : ℝ) *
        (realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y) : ℝ) ^ 2 /
          LambertDigits.Arithmetic.Model.PaperParameter.N Y) atTop (𝓝 0) := by
  apply realVarianceCutBoundaryTendsto LambertDigits.Arithmetic.Model.PaperParameter.N
    (fun Y => LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y))
    LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto
  exact LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_le_n_rpow (1 / 8) (by norm_num)

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual omitted-prime
boundary is eventually at most one at the literal real additive scale. -/
theorem realAdditiveVariancePrimeBoundary :
    ∀ᶠ Y : ℝ in atTop,
      24 * (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y) : ℝ) *
        (realAdditiveVariancePrimes Y).card ^ 2 / LambertDigits.Arithmetic.Model.PaperParameter.N Y ≤ 1 := by
  filter_upwards [realAdditiveVarianceBoundaryTendsto.eventually_le_const
      (by norm_num : (0 : ℝ) < 1),
    LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto.eventually_gt_atTop 0] with Y hbound hN
  apply le_trans _ hbound
  have hcard : ((realAdditiveVariancePrimes Y).card : ℝ) ≤
      realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y) := by
    exact_mod_cast realAdditiveVariancePrimesCard Y
  gcongr

end LambertDigits.Foundations.Analytic
