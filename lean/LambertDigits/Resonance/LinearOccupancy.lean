import LambertDigits.Resonance.LinearGlobal
import LambertDigits.Resonance.LinearMask

/-! # Mean occupancy of the marked cells -/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}

open LambertDigits.Averages

/-- Apply the full-card estimate before removing the sites that fail either test.
No conditional independence of the remainder and the mark is required. -/
theorem occupancy (C : ModelData d) (params : ℕ → SelectionParameters 2)
    {V : ℝ} (hV : 0 ≤ V) (hmean : Tendsto (fun Y => C.mean Y (params Y).pivot) atTop atTop) :
    ∀ᶠ Y in atTop, let P := params Y
      0 < C.Q Y → 2 * C.Q Y ≤ C.scale Y →
      1 ≤ P.H → 1 ≤ P.L0 → (P.H : ℝ) ^ 2 ≤ C.mean Y P.pivot →
      C.mean Y P.pivot ≤ 2 * (P.H : ℝ) ^ 2 → goodShiftConstant V ≤ P.L0 →
      (∑ b : NonPivot P.pivot, P.theta b ^ 2 * C.mean Y b) ≤ V * C.mean Y P.pivot →
      0 < P.angle → 0 ≤ P.totalMean (C.mean Y) → C.L Y ≤ C.J Y →
      ∀ r : C.Dilation Y, (r : ℕ) * roughPeriod (C.D Y) ∣ C.Q Y →
      ∀ u : ↥(C.actualCellNumbers Y P),
      let K := cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H u
      let m := (K : ℝ) * roughDensity (C.D Y)
      let a := fullCardLocalConstant V
      0 < K → ∀ loss : ℝ, 0 ≤ loss → 0 < P.threshold → 4 * P.threshold ≤ m / 2 * a →
      (∀ s : ℕ, ∀ j ∈ C.actualCellBase Y s P r u,
        weightedEventMass (C.coupling Y s) {z | j ∉ retained C Y s P (r,u) z} ≤ loss) →
      (P.blocks : ℝ) *
          (1 - 7 / m - Real.exp (-(m / 2 * P.L0 * a / P.H)) - 8 / (m * a)) -
        (1 + (P.blocks : ℝ) / P.threshold) * m * loss ≤ cellMean C Y P (r, u) := by
  filter_upwards [hmean.eventually (full_card_coverage_uniform_eventually (rank := 2) V hV)]
    with Y hlocal
  intro P hQ hN hH hL hsquare hheight hshift hvar hangle htotal hLJ r hdiv u K m a hK
    loss hloss hτ hreserve hmask
  have : NeZero (C.Q Y) := ⟨hQ.ne'⟩
  apply average_coverage_from_shortage
    (fun s : Fin (C.Q Y) => ((C.actualCellBase Y s.val P r u).card : ℝ))
    (fun s : Fin (C.Q Y) => ∑' z : ℕ × C.Source Y, C.coupling Y s.val z *
      (cellCount C Y s.val (C.remainder Y s.val z.1) P z.2 (r,u) : ℝ))
  · exact fun _ => Nat.cast_nonneg _
  · exact fun s => tsum_nonneg (fun z => mul_nonneg (C.coupling_nonneg Y s.val hQ hN z)
      (Nat.cast_nonneg _))
  · exact mul_pos (Nat.cast_pos.mpr hK)
      (by rw [← RoughnessVariance.primeDensity_primesLE]
          exact RoughnessVariance.primeDensity_pos _ (fun p hp => (Nat.mem_primesLE.mp hp).2))
  · exact Nat.cast_nonneg _
  · exact fullCardLocalConstant_pos V
  · exact Nat.cast_pos.mpr hH
  · exact Nat.cast_nonneg _
  · exact hτ
  · exact hloss
  · exact C.actualCellBase_mean Y P u hangle htotal hH hLJ u.property r hQ hdiv
  · simpa only [mul_assoc] using
      C.actualCellBase_shortage Y P u hangle htotal hH hLJ u.property r hQ hdiv hK
  · intro s hs
    have hh := hlocal (ℕ × C.Source Y) ↥(Ioc 0 (C.J Y)) (C.mean Y) P
      (gridCellLower P.H u) (fun j : ↥(Ioc 0 (C.J Y)) => (j : ℕ))
      (C.actualCellBase Y s.val P r u) (C.mean_nonneg Y) rfl
      hH hL hsquare hheight hshift hvar
      (fun j hj => (C.mem_actualCellWindow Y P u j).mp (mem_filter.mp hj).1)
      (C.coupling Y s.val) (C.coupling_nonneg Y s.val hQ hN) (C.coupling_hasSum Y s.val hQ hN)
      (fun z => C.rowSource Y s.val r z.2) (C.coupling_row_marginal Y s.val hQ hN r)
      (retained C Y s.val P (r,u)) loss hτ
      (hreserve.trans (mul_le_mul_of_nonneg_right hs (fullCardLocalConstant_pos _).le))
      (hmask s.val)
    simp only [cellCount_eq]
    refine le_trans (le_of_eq ?_) hh
    dsimp only [a]
    rw [mul_assoc _ (P.L0 : ℝ) (fullCardLocalConstant V),
      mul_comm (P.L0 : ℝ) (fullCardLocalConstant V), mul_div_assoc]

end LambertDigits.Resonance.Lattice.Linear
