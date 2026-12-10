import LambertDigits.Probability.DilationFinite

/-!
# Actual residue-class intervals and their cardinality normalization

The definition averages over the actual integers in the fixed residue
class. Reindexing m=qk+r is an established theorem, not a change to
the normalized object.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual integers u<m≤2u in a fixed residue class. -/
def residueClassesInterval (q : ℕ) (r : Fin q) (u : ℝ) : Finset ℕ :=
  (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (fun m => m % q = r.val)

def residueClassesSum (a : ℕ → E) (q : ℕ) (r : Fin q) (u : ℝ) : E :=
  ∑ m ∈ residueClassesInterval q r u, a m

/-- Normalization by the exact count, with value zero for an empty interval. -/
def residueClassesMean (a : ℕ → E) (q : ℕ) (r : Fin q) (u : ℝ) : E :=
  ((residueClassesInterval q r u).card : ℝ)⁻¹ • residueClassesSum a q r u

/-- The fixed reindexed bounded sequence. -/
def residueClassesSequence (a : ℕ → E) (q : ℕ) (r : Fin q) (k : ℕ) : E :=
  a (q * k + r.val)

/-- Integer indices after affine reindexing. -/
def residueClassesIndex (q : ℕ) (r : Fin q) (u : ℝ) : Finset ℕ :=
  Ioc ⌊(u - r.val) / q⌋₊ ⌊(2 * u - r.val) / q⌋₊

theorem residue_classes_modulus_pos (q : ℕ) (r : Fin q) : 0 < q := by
  have h := r.isLt
  omega

theorem residue_classes_interval_mem (q : ℕ) (r : Fin q) {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    m ∈ residueClassesInterval q r u ↔
      (u < (m : ℝ) ∧ (m : ℝ) ≤ 2 * u) ∧ m % q = r.val := by
  simp only [residueClassesInterval, mem_filter, mem_Ioc, Nat.floor_lt hu,
    Nat.le_floor_iff (by positivity : 0 ≤ 2 * u)]

theorem residue_classes_index_mem (q : ℕ) (r : Fin q) {u : ℝ} (hu : (q : ℝ) ≤ u) (k : ℕ) :
    k ∈ residueClassesIndex q r u ↔
      u < ((q * k + r.val : ℕ) : ℝ) ∧ ((q * k + r.val : ℕ) : ℝ) ≤ 2 * u := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (residue_classes_modulus_pos q r)
  have hr : (r.val : ℝ) < q := by exact_mod_cast r.isLt
  have hl : 0 ≤ (u - r.val) / q := div_nonneg (by linarith) hq.le
  have hh : 0 ≤ (2 * u - r.val) / q := div_nonneg (by linarith) hq.le
  rw [residueClassesIndex, mem_Ioc, Nat.floor_lt hl, Nat.le_floor_iff hh,
    div_lt_iff₀ hq, le_div_iff₀ hq]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem residue_classes_map_injective (q : ℕ) (r : Fin q) :
    Function.Injective (fun k : ℕ => q * k + r.val) := by
  intro i j hij
  exact mul_left_cancel₀ (residue_classes_modulus_pos q r).ne' (Nat.add_right_cancel hij)

/-- Exact equality of the actual residue-class set with the reindexed image. -/
theorem residue_classes_interval_eq_image (q : ℕ) (r : Fin q) {u : ℝ} (hu : (q : ℝ) ≤ u) :
    residueClassesInterval q r u =
      (residueClassesIndex q r u).image (fun k => q * k + r.val) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (residue_classes_modulus_pos q r)
  ext m
  rw [residue_classes_interval_mem q r (by linarith)]
  constructor
  · rintro ⟨hm, hmod⟩
    have he : q * (m / q) + r.val = m := by
      simpa only [hmod, add_comm] using Nat.mod_add_div m q
    exact mem_image.mpr ⟨m / q, (residue_classes_index_mem q r hu _).mpr (by simpa only [he] using hm), he⟩
  · intro hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    refine ⟨(residue_classes_index_mem q r hu k).mp hk, ?_⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt]

/-- Cardinality is preserved by the actual bijective reindexing. -/
theorem residue_classes_interval_card (q : ℕ) (r : Fin q) {u : ℝ} (hu : (q : ℝ) ≤ u) :
    (residueClassesInterval q r u).card = (residueClassesIndex q r u).card := by
  rw [residue_classes_interval_eq_image q r hu]
  exact card_image_of_injective _ (residue_classes_map_injective q r)

/-- Summands are also reindexed without change. -/
theorem residue_classes_sum_reindexed (a : ℕ → E) (q : ℕ) (r : Fin q)
    {u : ℝ} (hu : (q : ℝ) ≤ u) :
    residueClassesSum a q r u = ∑ k ∈ residueClassesIndex q r u, residueClassesSequence a q r k := by
  unfold residueClassesSum
  rw [residue_classes_interval_eq_image q r hu, sum_image]
  · rfl
  · exact fun i _ j _ hij => residue_classes_map_injective q r hij

/-- The count differs from the main length u/q by at most one. -/
theorem residue_classes_interval_card_error (q : ℕ) (r : Fin q) {u : ℝ} (hu : (q : ℝ) ≤ u) :
    |((residueClassesInterval q r u).card : ℝ) - u / q| ≤ 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (residue_classes_modulus_pos q r)
  have hr : (r.val : ℝ) < q := by exact_mod_cast r.isLt
  have hl : 0 ≤ (u - r.val) / q := div_nonneg (by linarith) hq.le
  have hh : 0 ≤ (2 * u - r.val) / q := div_nonneg (by linarith) hq.le
  have hxy : (u - r.val) / (q : ℝ) ≤ (2 * u - r.val) / q := by gcongr; linarith
  rw [residue_classes_interval_card q r hu, residueClassesIndex, Nat.card_Ioc,
    Nat.cast_sub (Nat.floor_mono hxy)]
  have hf1 := Nat.floor_le hl
  have hf2 := Nat.floor_le hh
  have hf3 := Nat.lt_floor_add_one ((u - r.val) / (q : ℝ))
  have hf4 := Nat.lt_floor_add_one ((2 * u - r.val) / (q : ℝ))
  have he : (2 * u - r.val) / (q : ℝ) - (u - r.val) / q = u / q := by ring
  apply abs_le.mpr
  constructor <;> linarith

theorem residue_classes_interval_card_pos (q : ℕ) (r : Fin q) {u : ℝ} (hu : 2 * (q : ℝ) ≤ u) :
    0 < (residueClassesInterval q r u).card := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (residue_classes_modulus_pos q r)
  have hx : (2 : ℝ) ≤ u / q := (le_div_iff₀ hq).mpr (by linarith)
  have h := (abs_le.mp (residue_classes_interval_card_error q r (by linarith : (q : ℝ) ≤ u))).1
  have hp : (0 : ℝ) < (residueClassesInterval q r u).card := by linarith
  exact_mod_cast hp

/-- The actual sum is at most the actual number of summands. -/
theorem residue_classes_sum_norm (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    (q : ℕ) (r : Fin q) (u : ℝ) :
    ‖residueClassesSum a q r u‖ ≤ ((residueClassesInterval q r u).card : ℝ) := by
  calc
    _ ≤ ∑ m ∈ residueClassesInterval q r u, ‖a m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ residueClassesInterval q r u, (1 : ℝ) := sum_le_sum (fun m _ => ha m)
    _ = _ := by simp

/-- Cardinality normalization is bounded by one on all scales. -/
theorem residue_classes_mean_norm (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    (q : ℕ) (r : Fin q) (u : ℝ) : ‖residueClassesMean a q r u‖ ≤ 1 := by
  by_cases hz : (residueClassesInterval q r u).card = 0
  · simp [residueClassesMean, hz]
  · have hp : (0 : ℝ) < (residueClassesInterval q r u).card := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [residueClassesMean, norm_smul]
    simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hp]
    calc
      _ ≤ ((residueClassesInterval q r u).card : ℝ)⁻¹ *
          ((residueClassesInterval q r u).card : ℝ) :=
        mul_le_mul_of_nonneg_left (residue_classes_sum_norm a ha q r u) (inv_nonneg.mpr hp.le)
      _ = 1 := inv_mul_cancel₀ hp.ne'

#print axioms residue_classes_interval_eq_image
#print axioms residue_classes_interval_card_error
#print axioms residue_classes_mean_norm
end LambertDigits.Probability
