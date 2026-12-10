import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translated circle grids and word cylinders

The grid-count proof lifts each selected point to a distinct integer in one
real interval. It therefore handles cylinders that wrap around zero after
an arbitrary real translation without splitting them into two intervals.
-/

namespace LambertDigits.Digits.Foundation.Pivot

open Finset

/-- The actual canonical circle code with `M` equal subintervals. -/
noncomputable def circleCode (M : ℕ) (x : ℝ) : ℕ := ⌊(M : ℝ) * Int.fract x⌋₊

/-- The actual length-`ell` word code in base `B`. -/
noncomputable def wordCode (B ell : ℕ) (x : ℝ) : ℕ := circleCode (B ^ ell) x

@[simp] theorem circleCode_add_int (M : ℕ) (x : ℝ) (z : ℤ) :
    circleCode M (x + (z : ℝ)) = circleCode M x := by simp [circleCode]

theorem circleCode_lt {M : ℕ} (hM : 0 < M) (x : ℝ) : circleCode M x < M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold circleCode
  rw [Nat.floor_lt (mul_nonneg hMr.le (Int.fract_nonneg x))]
  nlinarith [Int.fract_lt_one x]

/-- Any finite set of integers contained in a real interval of width `b-a`
has at most `b-a+1` elements. Both endpoints may be included. -/
theorem card_integer_interval_le (s : Finset ℤ) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ z ∈ s, a ≤ (z : ℝ) ∧ (z : ℝ) ≤ b) :
    (s.card : ℝ) ≤ b - a + 1 := by
  have hsub : s ⊆ Icc (⌈a⌉ : ℤ) ⌊b⌋ := by
    intro z hz
    exact mem_Icc.mpr ⟨Int.ceil_le.2 (hs z hz).1, Int.le_floor.2 (hs z hz).2⟩
  have hle : (⌈a⌉ : ℤ) ≤ ⌊b⌋ + 1 :=
    (Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one b)
  have hcard : ((Icc (⌈a⌉ : ℤ) ⌊b⌋).card : ℝ) =
      (⌊b⌋ : ℤ) + 1 - (⌈a⌉ : ℤ) := by
    exact_mod_cast Int.card_Icc_of_le _ _ hle
  have hc : (s.card : ℝ) ≤ (Icc (⌈a⌉ : ℤ) ⌊b⌋).card := by
    exact_mod_cast Finset.card_le_card hsub
  rw [hcard] at hc
  linarith [Int.floor_le b, Int.le_ceil a]

/-- The translated grid fibre is defined using its genuine circle word code. -/
noncomputable def circleGridFibre (Q M : ℕ) (sigma : ℝ) (c : ℕ) : Finset (Fin Q) :=
  univ.filter fun y => circleCode M ((y : ℝ) / Q + sigma) = c

/-- The core equally-spaced-grid bound, valid for every real shift and including
all wraparound cases. -/
theorem card_circleGridFibre_le {Q M : ℕ} (hQ : 0 < Q) (hM : 0 < M)
    (sigma : ℝ) (c : ℕ) :
    ((circleGridFibre Q M sigma c).card : ℝ) ≤ (Q : ℝ) / M + 1 := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let lift (y : Fin Q) : ℤ := (y : ℕ) - (Q : ℤ) * ⌊(y : ℝ) / Q + sigma⌋
  have hinj : Function.Injective lift := by
    intro y z hyz
    have h := congrArg (fun r : ℤ => r % (Q : ℤ)) hyz
    simp only [lift, sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left] at h
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast y.isLt),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast z.isLt)] at h
    apply Fin.ext
    exact_mod_cast h
  let lo : ℝ := (Q : ℝ) * c / M - Q * sigma
  let hi : ℝ := (Q : ℝ) * (c + 1) / M - Q * sigma
  have hwidth : hi - lo = (Q : ℝ) / M := by dsimp [hi, lo]; ring
  have hlohi : lo ≤ hi := by rw [← sub_nonneg, hwidth]; positivity
  have hlift (y : Fin Q) : (lift y : ℝ) =
      (Q : ℝ) * Int.fract ((y : ℝ) / Q + sigma) - Q * sigma := by
    simp only [lift, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.fract]
    field_simp [hQr.ne']
    ring
  have hbounds : ∀ z ∈ (circleGridFibre Q M sigma c).image lift,
      lo ≤ (z : ℝ) ∧ (z : ℝ) ≤ hi := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have hcode := (mem_filter.mp hy).2
    have hnn : 0 ≤ (M : ℝ) * Int.fract ((y : ℝ) / Q + sigma) :=
      mul_nonneg hMr.le (Int.fract_nonneg _)
    have hc := (Nat.floor_eq_iff hnn).1 hcode
    rw [hlift]
    dsimp [lo, hi]
    constructor
    · have hscaled := mul_le_mul_of_nonneg_left hc.1 (div_nonneg hQr.le hMr.le)
      field_simp at hscaled ⊢
      nlinarith
    · have hscaled := mul_lt_mul_of_pos_left hc.2 (div_pos hQr hMr)
      field_simp at hscaled ⊢
      nlinarith
  have hcount := card_integer_interval_le
    ((circleGridFibre Q M sigma c).image lift) hlohi hbounds
  rw [Finset.card_image_of_injective _ hinj, hwidth] at hcount
  exact hcount

/-- Base-`B` specialization of the translated-grid word bound. -/
theorem card_gridWordFibre_le {Q B : ℕ} (hQ : 0 < Q) (hB : 0 < B)
    (ell : ℕ) (sigma : ℝ) (c : ℕ) :
    ((circleGridFibre Q (B ^ ell) sigma c).card : ℝ) ≤
      (Q : ℝ) / (B : ℝ) ^ ell + 1 := by
  simpa only [Nat.cast_pow] using card_circleGridFibre_le hQ (pow_pos hB ell) sigma c

/-- If `Q ≥ B^ell`, the extra endpoint costs at most another complete main term. -/
theorem card_gridWordFibre_le_twice {Q B : ℕ} (hQ : 0 < Q) (hB : 0 < B)
    (ell : ℕ) (hscale : B ^ ell ≤ Q) (sigma : ℝ) (c : ℕ) :
    ((circleGridFibre Q (B ^ ell) sigma c).card : ℝ) ≤
      2 * (Q : ℝ) / (B : ℝ) ^ ell := by
  have hp : (0 : ℝ) < (B : ℝ) ^ ell := pow_pos (by exact_mod_cast hB) ell
  have hscale' : (B : ℝ) ^ ell ≤ (Q : ℝ) := by exact_mod_cast hscale
  have hratio : 1 ≤ (Q : ℝ) / (B : ℝ) ^ ell := (le_div_iff₀ hp).2 (by simpa using hscale')
  have h := card_gridWordFibre_le hQ hB ell sigma c
  rw [mul_div_assoc]
  linarith

/-- Integer translates of an arc of length at most one that meet an interval
of width `S` number at most `S+2`. This allows closed boundary intersections. -/
theorem card_arc_lifts_le {a b alpha delta : ℝ} (hab : a ≤ b)
    (hdelta : 0 ≤ delta) (hdelta1 : delta ≤ 1) (s : Finset ℤ)
    (hs : ∀ z ∈ s, ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧
      alpha + z ≤ x ∧ x ≤ alpha + delta + z) :
    (s.card : ℝ) ≤ (b - a) + 2 := by
  have hbounds : ∀ z ∈ s, a - alpha - delta ≤ (z : ℝ) ∧ (z : ℝ) ≤ b - alpha := by
    intro z hz
    obtain ⟨x, hxa, hxb, hxl, hxu⟩ := hs z hz
    constructor <;> linarith
  have h := card_integer_interval_le s (by linarith : a - alpha - delta ≤ b - alpha) hbounds
  linarith

/-- All integer translates of a closed arc that can meet a real interval. -/
noncomputable def arcLifts (a b alpha delta : ℝ) : Finset ℤ :=
  Icc ⌈a - alpha - delta⌉ ⌊b - alpha⌋

theorem mem_arcLifts_iff {a b alpha delta : ℝ} (hab : a ≤ b) (hdelta : 0 ≤ delta)
    (z : ℤ) : z ∈ arcLifts a b alpha delta ↔
      ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ alpha + z ≤ x ∧ x ≤ alpha + delta + z := by
  simp only [arcLifts, mem_Icc, Int.ceil_le, Int.le_floor]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨max a (alpha + z), le_max_left _ _, ?_, le_max_right _ _, ?_⟩
    · exact max_le hab (by linarith)
    · exact max_le (by linarith) (by linarith)
  · rintro ⟨x, hxa, hxb, hxl, hxu⟩
    constructor <;> linarith

/-- Cardinality bound for the complete, explicitly defined set of lifts. -/
theorem card_all_arc_lifts_le {a b alpha delta : ℝ} (hab : a ≤ b)
    (hdelta : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    ((arcLifts a b alpha delta).card : ℝ) ≤ (b - a) + 2 := by
  apply card_arc_lifts_le hab hdelta hdelta1
  intro z hz
  exact (mem_arcLifts_iff hab hdelta z).1 hz

end LambertDigits.Digits.Foundation.Pivot
