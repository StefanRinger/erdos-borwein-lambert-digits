import LambertDigits.Foundations.Analytic.RealCellGeometry
import LambertDigits.Resonance.Geometry.Converse.CoverageUniform
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CellCoverageMean

/-! Averaging actual full-cell pivots over the true residue modulus.
The real Poisson mean is quantified before every finite alphabet and
arbitrary coupling.  The mask-loss input is a one-coordinate marginal
bound; no conditional independence of the mask and Poisson field is used. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

/-- Paper: lem:coverage (Lemma F.18), the actual cell-coverage mean for arbitrary couplings at real scales.
-/
theorem realCellCoverageMeanEventually :
    ∀ᶠ μ : ℝ in atTop, ∀ D r Q L : ℕ, ∀ angle : ℝ, ∀ vbar c : ℤ,
      ∀ L0 k : ℕ, ∀ τ pout : ℝ,
      0 < Q → 0 < r → 0 < angle → 0 ≤ vbar → (vbar : ℝ) < μ →
      0 < poissonCellHeight μ → c ∈ paperCellNumbers angle μ L (poissonCellHeight μ) →
      r * roughPeriod D ∣ Q →
      0 < cellWindowLength angle μ vbar (poissonCellHeight μ) c →
      0 < τ → 0 ≤ pout →
      4 * τ ≤ ((cellWindowLength angle μ vbar (poissonCellHeight μ) c : ℝ) *
        roughDensity D / 2) * centralPoissonConstant →
      ∀ Ω : Fin Q → Type, ∀ p : (s : Fin Q) → Ω s → ℝ,
      (∀ s ω, 0 ≤ p s ω) → (∀ s, HasSum (p s) 1) →
      ∀ Z : (s : Fin Q) → Ω s →
        (Fin (cellWindowLength angle μ vbar (poissonCellHeight μ) c) → ℕ),
      (∀ s x, weightedPushforward (p s) (Z s) x =
        poissonProductWeight
          (fun _ : Fin (cellWindowLength angle μ vbar (poissonCellHeight μ) c) => μ) x) →
      ∀ M : (s : Fin Q) → Ω s →
        Finset (Fin (cellWindowLength angle μ vbar (poissonCellHeight μ) c)),
      (∀ s i, i ∈ realCellBase D r s.val angle μ vbar (poissonCellHeight μ) c →
        weightedEventMass (p s) {ω | i ∉ M s ω} ≤ pout) →
      let H := poissonCellHeight μ
      let K := cellWindowLength angle μ vbar H c
      let I : ℝ := ((H / (k + L0) : ℕ) : ℝ)
      let m : ℝ := (K : ℝ) * roughDensity D
      I * (1 - 7 / m - exp (-(m / 2 * L0 * centralPoissonConstant / (H : ℝ))) -
        8 / (m * centralPoissonConstant)) - (1 + I / τ) * m * pout ≤
      uniformMean (fun s : Fin Q =>
        ∑' ω : Ω s, p s ω *
          (paperCellPivotCount (M s ω)
            (modelHeights angle vbar (realCellPosition angle μ vbar H c) (Z s ω))
            ((H : ℤ) * c) H k L0 τ : ℝ)) := by
  filter_upwards [paper_cell_coverage_of_mask_budget_uniform_eventually,
    eventually_ge_atTop (0 : ℝ)] with μ hcover hμ
  intro D r Q L angle vbar c L0 k τ pout hQ hr ha hv0 hvμ hH hc hdiv hK
    hτ hp hreserve Ω p hpnonneg hpsum Z hZ M hmask
  letI : NeZero Q := ⟨hQ.ne'⟩
  dsimp only
  apply average_coverage_from_shortage
    (fun s : Fin Q => ((realCellBase D r s.val angle μ vbar (poissonCellHeight μ) c).card : ℝ))
    (fun s : Fin Q => ∑' ω : Ω s, p s ω *
      (paperCellPivotCount (M s ω)
        (modelHeights angle vbar
          (realCellPosition angle μ vbar (poissonCellHeight μ) c) (Z s ω))
        ((poissonCellHeight μ : ℤ) * c) (poissonCellHeight μ) k L0 τ : ℝ))
  · intro s
    positivity
  · intro s
    exact tsum_nonneg (fun ω => mul_nonneg (hpnonneg s ω) (Nat.cast_nonneg _))
  · exact mul_pos (by exact_mod_cast hK)
      (by rw [← RoughnessVariance.primeDensity_primesLE]
          exact RoughnessVariance.primeDensity_pos _ (fun p hp => (Nat.mem_primesLE.mp hp).2))
  · positivity
  · exact centralPoissonConstant_pos
  · exact_mod_cast hH
  · positivity
  · exact hτ
  · exact hp
  · exact realCellBaseMean ha hμ hv0 hvμ hH hc hr hQ hdiv
  · simpa only [mul_assoc] using realCellBaseShortage ha hμ hv0 hvμ hH hc hr hQ hdiv hK
  · intro s hs
    apply hcover (Ω s) (Fin (cellWindowLength angle μ vbar (poissonCellHeight μ) c))
      (p s) (hpnonneg s) (hpsum s) (Z s) (hZ s) angle
      ((poissonCellHeight μ : ℤ) * c) vbar
      (realCellPosition angle μ vbar (poissonCellHeight μ) c)
      (realCellBase D r s.val angle μ vbar (poissonCellHeight μ) c)
      ?_ (M s) k L0 τ pout hτ
      (hreserve.trans (mul_le_mul_of_nonneg_right hs centralPoissonConstant_pos.le))
      (hmask s)
    intro i hi
    simpa only [gridCellLower, Int.cast_mul, Int.cast_natCast] using
      realCellPositionInCell ha μ vbar (poissonCellHeight μ) c i

end
end LambertDigits.Foundations.Analytic
