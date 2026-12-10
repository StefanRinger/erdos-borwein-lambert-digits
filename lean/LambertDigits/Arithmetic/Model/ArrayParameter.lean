import LambertDigits.Arithmetic.Model.Array
import LambertDigits.Arithmetic.Model.Positions
import LambertDigits.Arithmetic.Model.ListProjection

/-!
# The reading field at the concrete paper parameters

`Y` remains real. `η` is fixed before the construction; the reference
and path laws are mapped only to the target lists actually used.
Bad initial classes retain their original weights.
-/

namespace LambertDigits.Arithmetic.Model

open Finset
open scoped BigOperators Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PaperArray

open PaperParameter

def words (Y η : ℝ) : Finset ℕ := dilations (D Y) η

def fullWords (Y : ℝ) : Finset ℕ := Ioc (D Y / 2) (D Y)

def M (Y η : ℝ) : ℕ := (words Y η).card

def I (Y η : ℝ) : ℕ := M Y η * LPrime Y

def J (Y η : ℝ) : ℕ := M Y η * (ell Y - x0 Y)

def k (Y : ℝ) : ℕ := D Y * (LPrime Y + 1) + 1

def mStar (Y : ℝ) : ℕ := ⌊m1 Y⌋₊

def smallBudget (Y : ℝ) : ℕ := ⌊B1 Y⌋₊

def codegree (Y : ℝ) : ℕ := 2 * smallBudget Y + 1

/-- Exactly the two initial exclusions from the paper: a saturated
small valuation, or a small part with Ω greater than w. -/
def goodClass (Y : ℝ) (s : Fin (Q Y)) : Prop :=
  (∀ t ∈ candidates Y, ∀ p ∈ (P Y).primesLE, ¬p ^ exponentQ Y p ∣ s.val + t) ∧
  (∀ t ∈ candidates Y, ArithmeticFunction.cardFactors (smallPartial Y s t) ≤ w Y)

def retained (Y : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (t : ℕ) : Prop :=
  arithRetained (gut s) (fullWords Y) (D Y) s.val (mStar Y) (smallBudget Y)
    (smallPartial Y s) t

def kappa (Y : ℝ) (s : Fin (Q Y)) (d t : ℕ) : ℕ := omega (smallPartial Y s t / d)

def list (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) : Finset (Fin (J Y η)) :=
  targetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val (kappa Y s)
    (retained Y gut s) i.val y

def admissible (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) : Finset (Finset (Fin (J Y η))) :=
  admissibleLists (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val (kappa Y s)
    (retained Y gut s) i.val

def arrayMultiplicity (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) : ℕ :=
  listsMultiplicity (words Y η) (LPrime Y) s.val (retained Y gut s) i.val

/-- This mask is fixed from the initial class before reading.
Each candidate shift is counted as read at most once. -/
def read (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (t : ℕ) : Prop :=
  retained Y gut s t ∧ (shiftIncidences (words Y η) (LPrime Y) s.val t).Nonempty

def readOffsets (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) : Finset ℕ :=
  (candidates Y).filter (read Y η gut s)

def maskedPath (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (y : Fin (k Y) → ℕ) : Fin (k Y) → ℕ :=
  fun i => if read Y η gut s i.val then y i else 0

theorem retained_iff_real_bounds (Y : ℝ) (hm : 0 ≤ m1 Y)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (t : ℕ) :
    retained Y gut s t ↔ gut s ∧
      (wordDivisorMultiplicity (fullWords Y) (s.val + t) : ℝ) ≤ m1 Y ∧
      (smallOmega (D Y) (smallPartial Y s t) : ℝ) ≤ B1 Y := by
  have hB : 0 ≤ B1 Y := sq_nonneg _
  simp only [retained, arithRetained, mStar, smallBudget,
    Nat.le_floor_iff hm, Nat.le_floor_iff hB]

theorem codegree_le_paper (Y : ℝ) : (codegree Y : ℝ) ≤ 2 * B1 Y + 1 := by
  have hB := Nat.floor_le (show 0 ≤ B1 Y from sq_nonneg _)
  simp only [codegree, smallBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

theorem unread_list (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (h : ¬read Y η gut s i.val) (y : ℕ) :
    list Y η gut s i y = ∅ := by
  by_cases hb : retained Y gut s i.val
  · have hinc : shiftIncidences (words Y η) (LPrime Y) s.val i.val = ∅ := by
      exact not_nonempty_iff_eq_empty.mp (fun hi => h ⟨hb, hi⟩)
    change encodeList (words Y η) (x0 Y) (ell Y)
      (rawTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
        (kappa Y s) (retained Y gut s) i.val y) = ∅
    rw [rawTargetList, if_pos hb, hinc]
    simp only [image_empty, filter_empty, encode_list_empty]
  · change encodeList (words Y η) (x0 Y) (ell Y)
      (rawTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
        (kappa Y s) (retained Y gut s) i.val y) = ∅
    rw [rawTargetList, if_neg hb, encode_list_empty]

theorem masked_path_preserves_lists (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) (i : Fin (k Y)) :
    list Y η gut s i (maskedPath Y η gut s y i) = list Y η gut s i (y i) := by
  by_cases hi : read Y η gut s i.val
  · simp only [maskedPath, if_pos hi]
  · rw [unread_list Y η gut s i hi, unread_list Y η gut s i hi]

theorem read_has_divisor (Y η : ℝ) (hη : η ≤ 1 / 2)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) {t : ℕ}
    (ht : read Y η gut s t) :
    ∃ d ∈ fullWords Y, d ∣ s.val + t := by
  obtain ⟨⟨d, j⟩, hdj⟩ := ht.2
  rcases mem_filter.mp hdj with ⟨hdj, hdt⟩
  have hd := (mem_product.mp hdj).1
  exact ⟨d, dilations_subset_half (D Y) hη hd,
    hdt ▸ dvd_add_source_shift (dilations_pos hd)⟩

def initialDistribution (Y : ℝ) : DiscreteDistribution (Fin (Q Y)) where
  mass := initialWeight Y
  nonneg := initial_weight_nonneg Y
  sum := by
    simpa only [initial_weight_sum] using hasSum_fintype (initialWeight Y)

theorem list_admissible (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) : list Y η gut s i y ∈ admissible Y η gut s i :=
  mem_admissible_lists_iff.mpr ⟨y, rfl⟩

theorem list_one_read_value (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) {a : Fin (J Y η)} {y y' : ℕ}
    (hy : a ∈ list Y η gut s i y) (hy' : a ∈ list Y η gut s i y') : y = y' :=
  target_list_one_read_value (fun _ hd => dilations_pos hd) hy hy'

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
  apply geometry_arithmetic_array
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

theorem M_pos (Y : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) : 0 < M Y η :=
  card_pos.mpr (dilations_nonempty (D_pos Y) hη0 hη1)

theorem J_pos (Y : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hmargin : x0 Y < ell Y) : 0 < J Y η :=
  Nat.mul_pos (M_pos Y hη0 hη1) (Nat.sub_pos_of_lt hmargin)

end PaperArray

namespace PaperParameter

theorem sample_eq_sample (Y : ℝ) : probe Y = sample (N Y) := rfl

theorem class_sample_eq_initial_class (Y : ℝ) (s : Fin (Q Y)) :
    classSample Y s = initialClass (N Y) (Q Y) s.val := by
  unfold classSample probe initialClass sample
  apply filter_congr
  intro n hn
  change n % Q Y = s.val ↔ n % Q Y = s.val % Q Y
  rw [Nat.mod_eq_of_lt s.isLt]

theorem class_sample_nonempty (Y : ℝ) (s : Fin (Q Y)) (hN : 2 * (Q Y : ℝ) ≤ N Y) :
    (classSample Y s).Nonempty := by
  rw [class_sample_eq_initial_class]
  exact initial_class_nonempty (Q_pos Y) hN

def sampleDistribution (Y : ℝ) (s : Fin (Q Y)) (hN : 2 * (Q Y : ℝ) ≤ N Y) :
    DiscreteDistribution ℕ where
  mass := sampleWeight Y s
  nonneg := sample_weight_nonneg Y s
  sum := by
    have h : HasSum (sampleWeight Y s) (∑ n ∈ classSample Y s, sampleWeight Y s n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [sampleWeight, hn])
    rw [sample_weight_sum Y s (class_sample_nonempty Y s hN)] at h
    exact h

theorem total_weight_eq_point_mass (Y : ℝ) (n : ℕ) :
    totalWeight Y n = pointMass (N Y) (Q Y) n := by
  by_cases hn : n ∈ probe Y
  · let s : Fin (Q Y) := ⟨n % Q Y, Nat.mod_lt n (Q_pos Y)⟩
    have hns : n ∈ classSample Y s := mem_filter.mpr ⟨hn, rfl⟩
    have hmod : Nat.ModEq (Q Y) n s.val := by simp [Nat.ModEq, s]
    have hclass : classSample Y s = initialClass (N Y) (Q Y) n :=
      (class_sample_eq_initial_class Y s).trans (initial_class_eq_of_mod_eq hmod).symm
    unfold totalWeight
    rw [sum_eq_single s]
    · have hn' : n ∈ sample (N Y) := hn
      rw [sampleWeight, if_pos hns, hclass, pointMass, if_pos hn']
      simp [initialWeight, div_eq_mul_inv, mul_inv_rev, mul_comm]
    · intro s' hs' hne
      have hnot : n ∉ classSample Y s' := by
        intro h
        have heq := (mem_filter.mp h).2
        exact hne (Fin.ext heq.symm)
      simp [sampleWeight, hnot]
    · simp
  · have hn' : n ∉ sample (N Y) := hn
    have hnot : ∀ s : Fin (Q Y), n ∉ classSample Y s :=
      fun s h => hn (mem_filter.mp h).1
    simp [totalWeight, sampleWeight, hnot, pointMass, hn']

theorem total_weight_sum (Y : ℝ) (hN : 2 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n) = 1 := by
  simp_rw [total_weight_eq_point_mass]
  exact sum_point_mass (Q_pos Y) hN

theorem total_weight_atom (Y : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y) (n : ℕ) :
    totalWeight Y n ≤ (1 + 4 * Q Y / N Y) / N Y := by
  rw [total_weight_eq_point_mass]
  exact point_mass_le (Q_pos Y) hN

theorem total_weight_positions_bound (Y : ℝ) (hY : 0 < Y)
    {d : ℕ} (hd : 0 < d) (hdD : d ≤ D Y)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    |(∑ n ∈ probe Y, totalWeight Y n * f (coverIndex d n)) -
      positionsMean (N Y) d f| ≤ 4 * ((Q Y : ℝ) + D Y) / N Y := by
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample, sum_point_mass_mul (Q_pos Y)]
  exact positions_bound (N_pos hY) (Q_pos Y) hd hdD f hf0 hf1

end PaperParameter

end
end LambertDigits.Arithmetic.Model
