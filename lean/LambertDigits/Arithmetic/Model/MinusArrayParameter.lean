import LambertDigits.Arithmetic.Model.MinusArray
import LambertDigits.Arithmetic.Model.ArrayParameter

/-! # The negative array at unchanged paper parameters

Source masks, the cell count and initial weights are exactly those
of the plus array; only the hypothetical landing is reflected.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.MinusArray
open PaperParameter PaperArray
set_option backward.isDefEq.respectTransparency false

def list (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) : Finset (Fin (J Y η)) :=
  minusTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val (kappa Y s)
    (retained Y gut s) i.val y

def admissible (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) : Finset (Finset (Fin (J Y η))) :=
  minusAdmissibleLists (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val (kappa Y s)
    (retained Y gut s) i.val

theorem unread_list (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (h : ¬read Y η gut s i.val) (y : ℕ) :
    list Y η gut s i y = ∅ := by
  by_cases hb : retained Y gut s i.val
  · have hinc : shiftIncidences (words Y η) (LPrime Y) s.val i.val = ∅ := by
      exact not_nonempty_iff_eq_empty.mp (fun hi => h ⟨hb, hi⟩)
    change encodeList (words Y η) (x0 Y) (ell Y)
      (rawMinusTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
        (kappa Y s) (retained Y gut s) i.val y) = ∅
    rw [rawMinusTargetList, if_pos hb, hinc]
    simp only [image_empty, filter_empty, encode_list_empty]
  · change encodeList (words Y η) (x0 Y) (ell Y)
      (rawMinusTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
        (kappa Y s) (retained Y gut s) i.val y) = ∅
    rw [rawMinusTargetList, if_neg hb, encode_list_empty]

theorem masked_path_preserves_lists (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) (i : Fin (k Y)) :
    list Y η gut s i (maskedPath Y η gut s y i) = list Y η gut s i (y i) := by
  by_cases hi : read Y η gut s i.val
  · simp only [maskedPath, if_pos hi]
  · rw [unread_list Y η gut s i hi, unread_list Y η gut s i hi]

theorem list_admissible (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) : list Y η gut s i y ∈ admissible Y η gut s i :=
  mem_minus_admissible_lists_iff.mpr ⟨y, rfl⟩

theorem list_one_read_value (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) {a : Fin (J Y η)} {y y' : ℕ}
    (hy : a ∈ list Y η gut s i y) (hy' : a ∈ list Y η gut s i y') : y = y' :=
  minus_target_list_one_read_value (fun _ hd => dilations_pos hd) hy hy'

/-- The concrete finite data structure for each real output scale. -/
def field (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    ReadField (Fin (Q Y)) (J Y η) (k Y) :=
  readFieldFromDiscreteLaws (initialDistribution Y) P q
    (list Y η gut) (admissible Y η gut) (list_admissible Y η gut) hll

theorem field_is_list_projection (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    isListProjection (field Y η gut P q hll) P q (list Y η gut) :=
  read_field_from_discrete_laws_is_list_projection (initialDistribution Y) P q
    (list Y η gut) (admissible Y η gut) (list_admissible Y η gut) hll

theorem cell_count_per_class (Y η : ℝ) (s : Fin (Q Y)) :
    (cells (words Y η) (x0 Y) (ell Y)).card = J Y η := by
  exact card_cells _ _ _

theorem bad_s_empty_lists (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (hs : ¬gut s) (i : Fin (k Y)) (y : ℕ) : list Y η gut s i y = ∅ := by
  apply unread_list
  intro h
  exact hs h.1.1

theorem initial_weights_unchanged (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0)
    (s : Fin (Q Y)) : (field Y η gut P q hll).π s = initialWeight Y s := rfl

/-- All deterministic geometry conditions, with the parameters of the paper.
`hdQ` is exactly the elementary parameter condition `∀1≤d≤D,d∣Q`. -/
theorem geometry (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    Geometry (field Y η gut P q hll) (I Y η) (codegree Y) (mStar Y)
      (arrayMultiplicity Y η gut) := by
  apply geometry_arithmetic_minus_array
    (fun _ hd => dilations_pos hd)
    (fun _ hd => dilations_le hd)
    (dilations_subset_half (D Y) hη)
    Fin.val gut (smallPartial Y)
    (fun s t => (small_partial_pos Y s t).ne')
    (fun s d hd t hdt => dvd_small_partial Y s d t
      (hdQ d (dilations_pos hd) (dilations_le hd)) hdt)
  intro s i
  rfl

theorem intensity_le (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    (field Y η gut P q hll).b ≤ (I Y η : ℝ) / J Y η :=
  ReadField.b_le_incidences (geometry Y η hη hdQ gut P q hll)

#print axioms geometry

end LambertDigits.Arithmetic.Model.MinusArray
