import LambertDigits.Foundations.Analytic.RealCellMaskLoss
import LambertDigits.Foundations.Analytic.RealCellCoupledMean
import LambertDigits.Foundations.Analytic.RealCellCenters
import LambertDigits.Foundations.Analytic.RealMembershipLoss
import LambertDigits.Normality.Divergence.Pisot.Parameters

/-! Literal real-scale cell coverage for every coupling with the two true
field marginals. The mask is the actual Ecap decoder and every loss is
proved on the original real arithmetic source. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Averages
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer
open scoped Classical Topology

/-- Paper: lem:coverage (Lemma F.18), actual cell mean under arbitrary couplings on every real active scale.
-/
theorem realActiveCellCoverageMean :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℕ} (data : MStarDataDiv a), ∀ᶠ Y : ℝ in atTop,
      let D := data.activeDilation Y
      let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
      let N := data.activeSampleSize Y
      let P := data.activeWindowPrimes Y
      let μ := data.activeWindowMass Y
      let b := realActiveVarianceCenter data Y
      let H := poissonCellHeight μ
      ∀ (hN : 2 * (Q : ℝ) ≤ N) (L J : ℕ) (angle : ℝ) (ha : 0 < angle)
        (hbμ : (b : ℝ) < μ) (hH : 0 < H) (hLJ : L ≤ J)
        (hJsize : ((D * (J + 1) : ℕ) : ℝ) ≤ sqrt N)
        (L0 k : ℕ) (τ : ℝ) (hL0 : 0 < L0) (hτ : 0 < τ)
        (r : ℕ) (hr : r ∈ Ioc (D / 2) D) (c : ℤ)
        (hc : c ∈ paperCellNumbers angle μ L H)
        (hK : 0 < cellWindowLength angle μ b H c)
        (hreserve : 4 * τ ≤ ((cellWindowLength angle μ b H c : ℝ) * roughDensity D / 2) *
          centralPoissonConstant),
      ∀ Ω : Fin Q → Type, ∀ p : (s : Fin Q) → Ω s → ℝ,
      (∀ s ω, 0 ≤ p s ω) → (∀ s, HasSum (p s) 1) →
      ∀ W : (s : Fin Q) → Ω s →
        (↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D),
      (∀ s w, weightedPushforward (p s) (W s) w =
        (realAPSample N Q s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).law
          (Pisot.signedPaperRemainderField data D P Q (realCellReadWindow D J) s.val) w) →
      ∀ Z : (s : Fin Q) → Ω s → (↥(realCellReadWindow D J) → ℕ),
      (∀ s x, weightedPushforward (p s) (Z s) x =
        poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ) x) →
      let I : ℝ := ((H / (k + L0) : ℕ) : ℝ)
      let m : ℝ := (cellWindowLength angle μ b H c : ℝ) * roughDensity D
      let pout : ℝ := 2 / (D : ℝ) + (10 * data.activeNu Y + C) / (L0 : ℝ)^2
      I * (1 - 7 / m - exp (-(m / 2 * L0 * centralPoissonConstant / (H : ℝ))) -
        8 / (m * centralPoissonConstant)) - (1 + I / τ) * m * pout ≤
      uniformMean (fun s : Fin Q => ∑' ω : Ω s, p s ω *
        (realCellPivotCount data s.val ha (data.activeWindowMass_nonneg Y)
          (realActiveVarianceCenterNonneg data Y) hbμ hH hLJ (W s ω) L0 k τ (Z s ω) hr hc : ℝ)) := by
  obtain ⟨C,hC,hbad⟩ := realActiveMembershipBadBound
  refine ⟨C,hC,?_⟩
  intro a data
  filter_upwards [hbad data,
    data.activeWindowMass_tendsto.eventually realCellCoverageMeanEventually,
    data.activeDilation_tendsto.eventually_ge_atTop (data.S₀.sup id),
    data.activeNu_tendsto.eventually_ge_atTop 0]
    with Y hbad hmean hS hν
  obtain ⟨hN0,hbad⟩ := hbad
  dsimp only
  intro hN L J angle ha hbμ hH hLJ hJsize L0 k τ hL0 hτ r hr c hc hK hreserve
    Ω p hp hpsum W hW Z hZ
  have hr0 : 0 < r := by have := (mem_Ioc.mp hr).1; omega
  have hdiv : r * roughPeriod (data.activeDilation Y) ∣
      LambertDigits.Foundations.Entropy.frameworkModulus (data.activeDilation Y) := by
    rw [Pisot.framework_modulus_eq_dilation_crt_modulus]
    exact dilation_mul_roughPeriod_dvd_modulus hr0 (mem_Ioc.mp hr).2
  have hsmall : ∀ q ∈ data.S₀, q ≤ data.activeDilation Y :=
    fun q hq => (Finset.le_sup (f := id) hq).trans hS
  have hμ := data.activeWindowMass_nonneg Y
  have hb0 := realActiveVarianceCenterNonneg data Y
  let pout : ℝ := 2 / (data.activeDilation Y : ℝ) +
    (10 * data.activeNu Y + C) / (L0 : ℝ)^2
  have hpout : 0 ≤ pout := by dsimp only [pout]; positivity
  have hmask (s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (data.activeDilation Y)))
      (i : Fin (cellWindowLength angle (data.activeWindowMass Y)
        (realActiveVarianceCenter data Y) (poissonCellHeight (data.activeWindowMass Y)) c))
      (hi : i ∈ realCellBase (data.activeDilation Y) r s.val angle
        (data.activeWindowMass Y) (realActiveVarianceCenter data Y)
        (poissonCellHeight (data.activeWindowMass Y)) c) :
      weightedEventMass (p s) {ω | i ∉ realCellMembers data s.val ha hμ hb0 hbμ hH hLJ
        (W s ω) L0 hr hc} ≤ pout := by
    apply (realCellMaskLoss data (data.activeWindowPrimes Y) hN s ha hμ hb0 hbμ hH hc
      hLJ hr hsmall L0 (p s) (hpsum s) (W s) (hW s) i hi).trans
    have hb := realCellPhysicalOffsetBounds (s := s.val) ha hμ hb0 hbμ hH hc hLJ hr i
    have ht : |(activeRowsOffset r s.val (realCellPosition angle (data.activeWindowMass Y)
        (realActiveVarianceCenter data Y) (poissonCellHeight (data.activeWindowMass Y)) c i) : ℝ)| ≤
        sqrt (data.activeSampleSize Y) := by
      rw [abs_of_nonneg (by exact_mod_cast hb.1)]
      exact (by exact_mod_cast hb.2 :
        (activeRowsOffset r s.val (realCellPosition angle (data.activeWindowMass Y)
          (realActiveVarianceCenter data Y) (poissonCellHeight (data.activeWindowMass Y)) c i) : ℝ) ≤
          ((data.activeDilation Y * (J + 1) : ℕ) : ℝ)).trans hJsize
    exact hbad s _ ht L0 hL0
  have hh := hmean (data.activeDilation Y) r (LambertDigits.Foundations.Entropy.frameworkModulus (data.activeDilation Y)) L
    angle (realActiveVarianceCenter data Y) c L0 k τ pout
    (LambertDigits.Foundations.Entropy.framework_modulus_pos _) hr0 ha hb0 hbμ hH hc hdiv hK hτ hpout hreserve
    Ω p hp hpsum
    (fun s ω i => Z s ω (realCellPhysicalSite s.val ha hμ hb0 hbμ hH hc hLJ hr i))
    (fun s y => realCellPoissonProjectionLaw s.val ha hμ hb0 hbμ hH hc hLJ hr
      (p s) (hpsum s) (Z s) (hZ s) y)
    (fun s ω => realCellMembers data s.val ha hμ hb0 hbμ hH hLJ (W s ω) L0 hr hc)
    hmask
  simpa only [realCellPivotCount] using hh

end
end LambertDigits.Foundations.Analytic
