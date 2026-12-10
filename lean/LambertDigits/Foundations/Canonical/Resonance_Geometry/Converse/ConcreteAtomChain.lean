import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RawMarginalization

/-!
# Deterministic actual chains of maps give full raw-fiber atom bounds

All sites, exponents, mantissas, and raw weights are the actual objects
already constructed. The record retains only finite selection and numerical
geometry conditions; no atom law, independence statement, or word identity
is a field.
-/

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialData

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

def actualMemberMantissa (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 : ℕ) (c : C.ActualCell Y angle)
    (u : C.ActualCellSites Y s w angle vbar L0 c) : ℝ :=
  powerMantissaValue a angle
    (fun _ => C.actualCellExponent Y s w angle vbar L0 c u - vbar) (u.val : ℕ)

structure ActualAtomChain (B Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (hangle : 0 < angle) (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (x₀ : C.Source Y)
    (ktype c₀ : ℝ) (ha : 1 < (a : ℝ)) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|) where
  R : ℕ
  cell : Fin R → C.ActualCell Y angle
  rank : ∀ i, C.ActualCellSites Y s w angle vbar L0 (cell i)
  opened : Fin R → ∀ c, Finset (C.ActualCellSites Y s w angle vbar L0 c)
  length_eq : R = ∑ r : C.Dilation Y, C.actualRowPivotCount Y s w angle vbar L0 k τ x₀ r
  rank_not_opened : ∀ i, rank i ∉ opened i (cell i)
  opened_mono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c
  earlier_opened : ∀ i j, j.val < i.val → rank j ∈ opened i (cell j)
  window_large : ∀ c : C.ActualCell Y angle, mantissaThreshold ha hk hc₀ htype ≤
    cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2
  free_cards : ∀ i r, r ∉ opened i (cell i) →
    gridCellLower (poissonCellHeight (C.mean Y)) (cell i).2 -
        2 * (poissonCellHeight (C.mean Y) : ℝ) ≤
          (C.actualCellHeight Y s w angle vbar L0 x₀ (cell i) r : ℝ) ∧
    (C.actualCellHeight Y s w angle vbar L0 x₀ (cell i) r : ℝ) ≤
      gridCellLower (poissonCellHeight (C.mean Y)) (cell i).2 +
        (poissonCellHeight (C.mean Y) : ℝ)
  H : Fin R → ℝ
  tail : Fin R → ℝ
  gap : ∀ i, H i + tail i <
    1 / |(d.coeff 1 : ℝ)| - (1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)|
  values_le : ∀ i u, (a : ℝ) ^ C.actualCellHeight Y s w angle vbar L0 x₀ (cell i) (rank i) *
    C.actualMemberMantissa Y s w angle vbar L0 (cell i) u ≤ H i
  hidden_le : ∀ i σ, towerHiddenValue (C.ActualCellSites Y s w angle vbar L0)
    Prod.fst (a : ℝ) (fun v => C.actualCellHeight Y s w angle vbar L0 x₀ v.1 v.2)
    (C.actualMemberMantissa Y s w angle vbar L0) (opened i) ⟨cell i, rank i⟩ σ ≤ tail i
  width_le : ∀ i,
    ((1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)| + tail i) /
        (a : ℝ) ^ C.actualCellHeight Y s w angle vbar L0 x₀ (cell i) (rank i) ≤
      (a : ℝ) ^ (-(L0 : ℝ)) * Real.log a * cellWidth ktype
        (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) (cell i).2)
  budget_le : ∀ i, Real.exp 7 *
    (4 * (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) (cell i).2 : ℝ) *
      cellWidth ktype (cellWindowLength angle (C.mean Y) vbar
        (poissonCellHeight (C.mean Y)) (cell i).2)) /
    ((Fintype.card (C.ActualCellSites Y s w angle vbar L0 (cell i)) -
      (opened i (cell i)).card : ℕ) : ℝ) ≤ C.theta Y

theorem actualPivotScore_pow (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x₀ : C.Source Y) (hθ : 0 < C.theta Y) (R : ℕ)
    (hR : R = ∑ r : C.Dilation Y, C.actualRowPivotCount Y s w angle vbar L0 k τ x₀ r) :
    C.theta Y ^ R = Real.exp (-C.score Y (C.actualPivotCounts Y s w angle vbar L0 k τ x₀)) := by
  have hs : (∑ r : C.Dilation Y,
      ((C.actualPivotCounts Y s w angle vbar L0 k τ x₀ r : ℕ) : ℝ)) = (R : ℝ) := by
    simp only [actualPivotCounts]
    rw [← Nat.cast_sum, ← hR]
  rw [score, hs, one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hθ]

/-- The complete raw atom on the full source, derived from a concrete
finite selection chain. All arithmetic geometry is already discharged. -/
theorem actual_raw_atom_of_chain {B : ℕ} (hB : 0 < B)
    (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (hangle : 0 < angle)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (x₀ : C.Source Y)
    (ktype c₀ : ℝ) (ha : 1 < (a : ℝ)) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hlog : Real.log a * angle = Real.log B)
    (hμ : 36 ≤ C.mean Y) (hH : 0 < poissonCellHeight (C.mean Y))
    (hθ : 0 < C.theta Y)
    (K : C.ActualAtomChain B Y s w angle hangle vbar L0 k τ x₀ ktype c₀ ha hk hc₀ htype)
    (word : JointWordAlphabet B (C.L Y) (C.D Y)) :
    weightedEventMass (C.reference Y)
      {x | C.actualRawProtocol Y s w angle vbar L0 x =
        C.actualRawProtocol Y s w angle vbar L0 x₀ ∧ C.code hB Y s w x = word} ≤
      weightedEventMass (C.reference Y)
        {x | C.actualRawProtocol Y s w angle vbar L0 x =
          C.actualRawProtocol Y s w angle vbar L0 x₀} *
        Real.exp (-C.score Y (C.actualPivotCounts Y s w angle vbar L0 k τ x₀)) := by
  let G := C.actualCellReadGeometry Y s w angle vbar L0 hH
  let q := C.actualCellHeight Y s w angle vbar L0 x₀
  let e := C.actualCellExponent Y s w angle vbar L0
  let j₀ := fun c : C.ActualCell Y angle =>
    cellWindowStart angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2
  let Δ := fun c : C.ActualCell Y angle =>
    cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2
  have h := G.actual_row_words_raw_fiber_atom hB (C.L Y) ha hk hc₀ hlog htype hμ vbar
    (fun c => gridCellLower (poissonCellHeight (C.mean Y)) c.2) e q
    (C.coefficient Y s w) (fun _ => (d.coeff 1 : ℝ))
    (fun _ => exceptional_constant_ne_zero d)
    (fun c u => (C.actualCellExponent_spec Y s w angle vbar L0 c u).1)
    (outsideCounts (C.ActualCellSites Y s w angle vbar L0)
      (C.actualCellLocation Y s w angle vbar L0) x₀) word
    K.cell K.rank K.opened K.rank_not_opened K.opened_mono K.earlier_opened
    j₀ Δ (C.actualCellExponentProfile Y s w angle vbar L0)
    (C.actualCellIndex Y s w angle hangle vbar L0)
    (C.actualCellIndex_injective Y s w angle hangle vbar L0)
    (C.actualCellIndex_spec Y s w angle hangle vbar L0)
    (C.actualCellExponentProfile_spec Y s w angle vbar L0) K.window_large
    (fun _ => (a : ℝ) ^ (-(L0 : ℝ)))
    (fun _ => Real.rpow_pos_of_pos (by linarith : 0 < (a : ℝ)) _)
    (fun c j hj => (C.actualCellMantissa_bounds Y s w angle vbar L0 ha c _).1)
    (C.actualCellIndex_in_paperCell Y s w angle hangle vbar L0)
    K.free_cards K.H K.tail K.gap K.values_le K.hidden_le K.width_le
    (C.theta Y) hθ.le K.budget_le
  rw [C.actualPivotScore_pow Y s w angle vbar L0 k τ x₀ hθ K.R K.length_eq] at h
  exact h

#print axioms actualPivotScore_pow
#print axioms actual_raw_atom_of_chain

end
end LambertDigits.Resonance.Geometry.Converse.ExponentialData
