import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.Digits
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Word

/-! # Word codes and finite digit words

The integer code used in the paper and the actual finite digit word determine
one another. Their finite-sample entropies therefore agree, allowing Lemma
to be applied directly to the coded arithmetic orbit.
-/

open Finset Real

namespace LambertDigits.Averages

/-- Dividing a nonempty word code by its tail base power recovers the first digit. -/
theorem wordCode_succ_div {B : ℕ} (hB : 0 < B) (R : ℕ) (x : ℝ) :
    wordCode B (R + 1) x / B ^ R = digit B x := by
  rw [wordCode_succ, add_comm, Nat.add_mul_div_right _ _ (pow_pos hB R),
    Nat.div_eq_of_lt (wordCode_lt hB R _), zero_add]

/-- Taking the remainder of a word code recovers its tail word code. -/
theorem wordCode_succ_mod {B : ℕ} (hB : 0 < B) (R : ℕ) (x : ℝ) :
    wordCode B (R + 1) x % B ^ R = wordCode B R ((B : ℝ) * x) := by
  rw [wordCode_succ, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (wordCode_lt hB R _)]

/-- Equality of word codes forces equality of every constituent digit. -/
theorem digit_eq_of_wordCode_eq {B : ℕ} (hB : 0 < B) :
    ∀ R : ℕ, ∀ x y : ℝ, wordCode B R x = wordCode B R y →
      ∀ j < R, digit B ((B : ℝ) ^ j * x) = digit B ((B : ℝ) ^ j * y)
  | 0, _, _, _, _, hj => by omega
  | R + 1, x, y, h, j, hj => by
    cases j with
    | zero =>
      have hd := congrArg (fun n : ℕ => n / B ^ R) h
      simpa only [wordCode_succ_div hB, pow_zero, one_mul] using hd
    | succ j =>
      have ht := congrArg (fun n : ℕ => n % B ^ R) h
      rw [wordCode_succ_mod hB, wordCode_succ_mod hB] at ht
      have hd := digit_eq_of_wordCode_eq hB R ((B : ℝ) * x) ((B : ℝ) * y)
        ht j (by omega)
      simpa only [pow_succ, mul_assoc] using hd

/-- Word-code equality is exactly equality of all digits in the finite word. -/
theorem wordCode_eq_iff_digit_eq {B : ℕ} (hB : 0 < B) (R : ℕ) (x y : ℝ) :
    wordCode B R x = wordCode B R y ↔
      ∀ j < R, digit B ((B : ℝ) ^ j * x) = digit B ((B : ℝ) ^ j * y) :=
  ⟨digit_eq_of_wordCode_eq hB R x y, wordCode_eq_of_digit_eq B R x y⟩

/-- The canonical base-`B` digit sequence, indexed from the first digit by zero. -/
noncomputable def canonicalDigits {B : ℕ} (hB : 0 < B) (x : ℝ) : ℕ → Fin B :=
  fun j => ⟨digit B ((B : ℝ) ^ j * x), digit_lt hB _⟩

/-- Equality of canonical finite words is exactly equality of their integer codes. -/
theorem wordAt_canonical_eq_iff {B : ℕ} (hB : 0 < B) (R : ℕ) (x y : ℝ) :
    wordAt (canonicalDigits hB x) 0 R = wordAt (canonicalDigits hB y) 0 R ↔
      wordCode B R x = wordCode B R y := by
  rw [wordCode_eq_iff_digit_eq hB]
  constructor
  · intro h j hj
    have hh := congrArg Fin.val (congrFun h ⟨j, hj⟩)
    simpa only [wordAt, canonicalDigits, zero_add] using hh
  · intro h
    funext j
    apply Fin.ext
    simpa only [wordAt, canonicalDigits, zero_add] using h j j.isLt

/-- Shifting the canonical sequence agrees exactly with multiplying its real input
by the corresponding base power. -/
theorem wordAt_canonical_shift {B : ℕ} (hB : 0 < B) (R m : ℕ) (x : ℝ) :
    wordAt (canonicalDigits hB x) m R =
      wordAt (canonicalDigits hB ((B : ℝ) ^ m * x)) 0 R := by
  funext j
  apply Fin.ext
  simp only [wordAt, canonicalDigits, zero_add, pow_add]
  congr 1
  ring

namespace Sample

variable {ι : Type*} (S : Sample ι)

/-- Finite digit words and their integer codes have exactly the same entropy. -/
theorem H_wordAt_canonical_eq {B : ℕ} (hB : 0 < B) (R : ℕ) (X : ι → ℝ) :
    S.H (fun i => wordAt (canonicalDigits hB (X i)) 0 R) =
      S.H (fun i => wordCode B R (X i)) := by
  apply le_antisymm
  · exact S.H_le_of_determined _ _ (fun i _ j _ h =>
      (wordAt_canonical_eq_iff hB R (X j) (X i)).mpr h)
  · exact S.H_le_of_determined _ _ (fun i _ j _ h =>
      (wordAt_canonical_eq_iff hB R (X j) (X i)).mp h)

/-- Lemma applied directly to coded real orbits. The extra sample index
uniformly chooses one of the first `ℓ` base-power shifts.
-/
theorem wordCode_entropy_ge_uniformShift {B ℓ r : ℕ} (hB : 2 ≤ B)
    (hr : 0 < r) (hrℓ : r ≤ ℓ) (X : ι → ℝ) :
    (S.uniformExtension ℓ (hr.trans_le hrℓ)).H
      (fun p => wordCode B r ((B : ℝ) ^ p.2.val * X p.1)) ≥
        (r : ℝ) / ℓ * S.H (fun i => wordCode B ℓ (X i)) -
          2 * (r : ℝ) ^ 2 * logb 2 B / ℓ := by
  have hB0 : 0 < B := by omega
  have h := S.lemma_2_4_wordEntropy hB hr hrℓ (fun i => canonicalDigits hB0 (X i))
  have hshift : (fun p : ι × Fin ℓ => wordAt (canonicalDigits hB0 (X p.1)) p.2 r) =
      (fun p => wordAt (canonicalDigits hB0 ((B : ℝ) ^ p.2.val * X p.1)) 0 r) :=
    funext fun p => wordAt_canonical_shift hB0 r p.2 (X p.1)
  rw [hshift] at h
  rw [H_wordAt_canonical_eq, H_wordAt_canonical_eq] at h
  exact h

end Sample

end LambertDigits.Averages
