import LambertDigits.MultiValue.Model.Exponential.ConcreteCells
import LambertDigits.MultiValue.Model.Exponential.IndexedMantissas

/-! # The literal multi-class mantissa profile of each arithmetic cell

Only actual member exponents enter the profile;
other integer positions carry zero deviations. The finite-type bound is
applied on the complete cell window and then restricted to its members.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential
namespace CellParameters
variable {rank : ℕ} (P : CellParameters rank)

def rhoMin (a : Fin rank → ℕ) : ℝ :=
  (a P.pivot : ℝ) ^ (-(∑ b, P.theta b) * P.L0)

def rhoMax (a : Fin rank → ℕ) : ℝ :=
  (a P.pivot : ℝ) ^ ((∑ b, P.theta b) * P.L0 + 1)

end CellParameters

namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

def actualCellExponentProfile (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (c : C.ActualCell Y P) (j : ℤ) (b : Fin rank) : ℤ :=
  if h : ∃ u : C.ActualCellSites Y s w P c, ((u.val : ℕ) : ℤ) = j then
    C.actualCellExponent Y s w P c h.choose b - P.center b
  else 0

theorem actualCellExponentProfile_spec (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (c : C.ActualCell Y P)
    (u : C.ActualCellSites Y s w P c) (b : Fin rank) :
    C.actualCellExponentProfile Y s w P c (u.val : ℕ) b =
      C.actualCellExponent Y s w P c u b - P.center b := by
  have h : ∃ v : C.ActualCellSites Y s w P c,
      ((v.val : ℕ) : ℤ) = ((u.val : ℕ) : ℤ) := ⟨u, rfl⟩
  rw [actualCellExponentProfile, dif_pos h]
  have he : h.choose = u := by
    apply Subtype.ext
    apply Subtype.ext
    exact_mod_cast h.choose_spec
  rw [he]

theorem actualCellExponentProfile_abs_le (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (c : C.ActualCell Y P) (j : ℤ) (b : Fin rank) :
    |C.actualCellExponentProfile Y s w P c j b| ≤ (P.L0 : ℤ) := by
  unfold actualCellExponentProfile
  split_ifs with h
  · exact (C.actualCellExponent_spec Y s w P c h.choose).2 b
  · simp

/-- The factor multiplying the real size at the true arithmetic member. -/
def actualMemberMantissa (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (c : C.ActualCell Y P) (u : C.ActualCellSites Y s w P c) : ℝ :=
  multiSiteMantissa (a P.pivot) P.angle P.theta
    (C.actualCellExponent Y s w P c u) P.center (u.val : ℕ)

theorem actualMemberMantissa_bounds (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (htheta : ∀ b, 0 ≤ P.theta b)
    (c : C.ActualCell Y P) (u : C.ActualCellSites Y s w P c) :
    P.rhoMin a ≤ C.actualMemberMantissa Y s w P c u ∧
      C.actualMemberMantissa Y s w P c u < P.rhoMax a := by
  have ha : 1 < (a P.pivot : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (d.two_le_value P.pivot)
  apply multiSiteMantissa_bounds ha htheta
  intro b
  have h := (C.actualCellExponent_spec Y s w P c u).2 b
  exact_mod_cast h

theorem actualMemberMantissa_pos (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (c : C.ActualCell Y P) (u : C.ActualCellSites Y s w P c) :
    0 < C.actualMemberMantissa Y s w P c u := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (d.two_le_value P.pivot)

/-- The genuine profile has the exact indexed form used in the mantissa
count; all coordinates, including the pivot deviation, are retained. -/
theorem actualMemberMantissa_indexed (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (hangle : 0 < P.angle) (c : C.ActualCell Y P)
    (u : C.ActualCellSites Y s w P c) :
    C.actualMemberMantissa Y s w P c u =
      multiPowerMantissaValue (a P.pivot) P.angle P.theta
        (C.actualCellExponentProfile Y s w P c)
        (cellWindowStart P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2 +
          ((C.actualCellIndex Y s w P hangle c u : ℕ) : ℤ)) := by
  exact multiSiteMantissa_eq_indexed (a P.pivot) P.angle P.theta
    (C.actualCellExponent Y s w P c) P.center (fun u => (u.val : ℕ))
    (C.actualCellExponentProfile Y s w P c) _ (C.actualCellIndex Y s w P hangle c)
    (C.actualCellIndex_spec Y s w P hangle c)
    (C.actualCellExponentProfile_spec Y s w P c) u

/-- the coefficient-interval count for the actual
member sites, with the exact nonpivot multiplicity and complete window.
-/
theorem actualMemberMantissa_interval_count_le
    (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (hangle : 0 < P.angle) (htheta : ∀ b, 0 ≤ P.theta b) (hpivot : P.theta P.pivot = 1)
    {kappa c₀ : ℝ} (hkappa : 2 ≤ kappa) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-kappa) ≤ |P.angle - (p : ℝ) / q|)
    (c : C.ActualCell Y P)
    (ha : 1 < (a P.pivot : ℝ))
    (hΔ : multiMantissaThreshold ha hkappa hc₀ htype P.pivot hpivot ≤
      cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2)
    (u v : ℝ)
    (hwidth : v - u ≤ P.rhoMin a * Real.log (a P.pivot) * cellWidth kappa
      (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2)) :
    (((univ : Finset (C.ActualCellSites Y s w P c)).filter
      (fun x => u ≤ C.actualMemberMantissa Y s w P c x ∧
        C.actualMemberMantissa Y s w P c x ≤ v)).card : ℝ) ≤
      4 * (cellWindowLength P.angle (P.effectiveMean (C.mean Y))
        (P.center P.pivot) P.H c.2 : ℝ) * cellWidth kappa
        (cellWindowLength P.angle (P.effectiveMean (C.mean Y))
          (P.center P.pivot) P.H c.2) * ((2 * P.L0 + 1) ^ (rank - 1) : ℕ) := by
  apply indexed_mantissa_interval_count_le_of_threshold (rhoMin := P.rhoMin a) ha hkappa hc₀ htype P.pivot
    hpivot hΔ _ (C.actualCellIndex Y s w P hangle c)
    (C.actualCellIndex_injective Y s w P hangle c)
    (C.actualCellExponentProfile Y s w P c) P.L0
  · intro x b
    exact abs_le.mp (C.actualCellExponentProfile_abs_le Y s w P c _ b)
  · exact C.actualMemberMantissa_indexed Y s w P hangle c
  · exact Real.rpow_pos_of_pos (lt_trans (by norm_num : (0 : ℝ) < 1) ha) _
  · intro x
    exact (C.actualMemberMantissa_bounds Y s w P htheta c x).1
  · exact hwidth

#print axioms actualMemberMantissa_bounds
#print axioms actualMemberMantissa_indexed
#print axioms actualMemberMantissa_interval_count_le

end ModelData
end LambertDigits.MultiValue.Model.Exponential
