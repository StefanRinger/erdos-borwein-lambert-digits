import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.UnitHistogram

/-! # The actual U-window means approximate the original series -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Binary
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- the original conditional pair interface.
-/
def unitFourierWindowMean (r R ψ : ℕ) (h : ℤ) (J : ℕ) (Y : ℝ) : ℂ :=
  (phasePeriod r t : ℂ) / (Y : ℂ) *
    ∑ m ∈ phasePositions (phasePeriod r t) ψ Y,
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.unitWindowArgument r R J m)

/-- the original conditional pair interface.
-/
theorem unitFourierWindowMean_eventually_eq_prefix (r : ℕ) (hr : 0 < r)
    (R ψ : ℕ) (h : ℤ) (J : ℕ) (hJR : J ≤ r * R) :
    d.unitFourierWindowMean r R ψ h J =ᶠ[atTop]
      d.physicalFourierPrefixMean r ψ h J := by
  filter_upwards [d.physical_window_sources_eventually r hr J,
    eventually_ge_atTop (0 : ℝ)] with Y hsource hY
  unfold unitFourierWindowMean physicalFourierPrefixMean
  congr 1
  apply sum_congr rfl
  intro m hm
  apply d.unitWindowArgument_fourier_eq_prefix r R J m _ hJR _ h
  intro j hj n hn hU hh
  apply hsource m _ j (mem_Ioc.mp hj).2 n hh
  exact (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hm).1).2).trans
    (Nat.floor_le (by positivity))

/-- the original conditional pair interface.
-/
theorem exists_unitFourierWindow_approximation (r : ℕ) (hr : 0 < r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R J : ℕ, J ≤ r * R → ∀ ψ : ℕ,
      ∀ᶠ Y : ℝ in atTop,
        ‖phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
            (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) h Y -
          d.unitFourierWindowMean r R ψ h J Y‖ ≤
            K * ((c : ℝ)⁻¹) ^ J + d.capFourierTailBound r h Y := by
  obtain ⟨K, hK, happ⟩ := d.exists_physicalFourierPrefix_approximation r hr h
  refine ⟨K, hK, ?_⟩
  intro R J hJR ψ
  filter_upwards [happ J ψ,
    d.unitFourierWindowMean_eventually_eq_prefix r hr R ψ h J hJR] with Y hY heq
  rwa [heq]

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
