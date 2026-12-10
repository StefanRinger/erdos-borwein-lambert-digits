import LambertDigits.MultiValue.Model.Exponential.FullCardMass
import LambertDigits.MultiValue.Model.Exponential.CardCoveragePoisson
import LambertDigits.MultiValue.Model.Exponential.SelectionParameters

/-! # The corrected full-card cell coverage estimate

the local event masses are proved from the
complete Poisson law and the variance calculation. The resulting
coverage estimate is uniform in the growing number of read sites and
in the adaptively chosen pivot class.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical Topology

variable {rank : ℕ}

/-- Full cards at arbitrary physical sites of the same cell. -/
def cellModelCard {Site : Type*} (P : CellParameters rank) (j : Site → ℤ)
    (u : Site) (z : Fin rank → ℕ) : MultiCard P.pivot :=
  cardOfCounts P.pivot (siteOffset P.angle (P.center P.pivot) (j u)) z

/-- the actual typical, real-size selection
has this quantitative lower expectation. All source types occur after
the eventual quantifier, so a growing source alphabet is permitted.
-/
theorem full_card_coverage_uniform_eventually (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ μ : ℝ in atTop, ∀ (Ω Site : Type) [Fintype Site] [DecidableEq Site],
      ∀ (mean : Fin rank → ℝ) (P : SelectionParameters rank) (b : ℝ) (j : Site → ℤ)
        (S : Finset Site),
      (∀ a, 0 ≤ mean a) → mean P.pivot = μ →
      1 ≤ P.H → 1 ≤ P.L0 → (P.H : ℝ) ^ 2 ≤ μ → μ ≤ 2 * (P.H : ℝ) ^ 2 →
      goodShiftConstant C ≤ P.L0 →
      (∑ a : NonPivot P.pivot, P.theta a ^ 2 * mean a) ≤ C * μ →
      (∀ u ∈ S, InMultiCell (pivot := P.pivot) P.theta mean P.center
        P.angle b P.H (j u)) →
      ∀ (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → HasSum p 1 →
      ∀ (Z : Ω → Site × Fin rank → ℕ),
      (∀ x, weightedPushforward p Z x =
        poissonProductWeight (fun tb : Site × Fin rank => mean tb.2) x) →
      ∀ (M : Ω → Finset Site) (pout : ℝ), 0 < P.threshold →
      4 * P.threshold ≤ (S.card : ℝ) * fullCardLocalConstant C →
      (∀ u ∈ S, weightedEventMass p {ω | u ∉ M ω} ≤ pout) →
      (P.blocks : ℝ) *
          (1 - Real.exp (-((S.card : ℝ) * (fullCardLocalConstant C * P.L0 / P.H))) -
            4 / ((S.card : ℝ) * fullCardLocalConstant C)) -
        (1 + (P.blocks : ℝ) / P.threshold) * (S.card : ℝ) * pout ≤
        ∑' ω, p ω *
          (realCellPivotCount ((M ω).filter (fun u =>
              IsTypicalCard P.theta mean P.L0 P.H
                (poissonModelCards (cellModelCard P j) (Z ω) u)))
            (fun u => cardSize P.theta P.center
              (poissonModelCards (cellModelCard P j) (Z ω) u))
            b P.H P.gap P.L0 P.blocks P.threshold : ℝ) := by
  have hlocals := Filter.eventually_all.mpr
    (fun pivot : Fin rank => fullCard_local_mass_lower_eventually pivot C hC)
  filter_upwards [hlocals] with μ hlocal
  intro Ω Site _ _ mean P b j S hmean hpivot hH hL0 hHsq hμH hL hvariance hcell
    p hp hs Z hmarginal M pout hthreshold hreserveSize hmask
  have hHreal : (1 : ℝ) ≤ P.H := by exact_mod_cast hH
  have hLreal : (1 : ℝ) ≤ P.L0 := by exact_mod_cast hL0
  have hHpos : (0 : ℝ) < P.H := by linarith
  let typical := IsTypicalCard (pivot := P.pivot) P.theta mean P.L0 P.H
  let size := cardSize (pivot := P.pivot) P.theta P.center
  have hbottom (i : ℕ) (hi : i ∈ range P.blocks) (u : Site) (hu : u ∈ S) :
      fullCardLocalConstant C * P.L0 / P.H ≤
        weightedEventMass (poissonProductWeight mean)
          {z | cellModelCard P j u z ∈ typicalCardBottom typical size b P.gap P.L0 i} := by
    have hfit := P.blocks_fit
    have hi' : (i : ℝ) + 1 ≤ P.blocks := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
    have hstep : 0 ≤ P.gap + P.L0 := add_nonneg P.gap_pos.le (Nat.cast_nonneg _)
    have hm := (mul_le_mul_of_nonneg_right hi' hstep).trans hfit
    have hn := mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hstep
    exact hlocal P.pivot mean P.theta P.center P.angle b P.H P.L0
      (b + (i : ℝ) * (P.gap + P.L0)) P.L0 (j u)
      hmean hpivot hHreal hHsq hμH hL hvariance (hcell u hu) hLreal
      (by linarith) (by linarith [P.gap_pos])
  have hreserve (u : Site) (hu : u ∈ S) :
      fullCardLocalConstant C ≤ weightedEventMass (poissonProductWeight mean)
        {z | cellModelCard P j u z ∈ typicalCardReserve typical size b P.H} := by
    have hh := hlocal P.pivot mean P.theta P.center P.angle b P.H P.L0
      (b - 2 * P.H) P.H (j u)
      hmean hpivot hHreal hHsq hμH hL hvariance (hcell u hu) hHreal
      (by rfl) (by linarith)
    have he : b - 2 * (P.H : ℝ) + P.H = b - P.H := by ring
    rw [he, mul_div_cancel_right₀ _ (ne_of_gt hHpos)] at hh
    exact hh
  have h := poisson_card_coverage_from_local_masses hmean p hp hs Z hmarginal
    (cellModelCard P j) S M (range P.blocks)
    (typicalCardBottom typical size b P.gap P.L0)
    (typicalCardReserve typical size b P.H) hthreshold hreserveSize
    (fun i _ k _ hik => typicalCardBottom_disjoint typical size
      P.gap_pos.le (Nat.cast_nonneg _) hik) hbottom hreserve hmask
  simpa only [card_range, cardActivePivotCount_eq_realCellPivotCount] using h

#print axioms full_card_coverage_uniform_eventually

end LambertDigits.MultiValue.Model.Exponential
