import LambertDigits.Applications.Classical.Definitions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.Words
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Extreme digit blocks in thin Lambert series

The statement uses the existing canonical digits. The
paper's first digit has index h = 1; digitAt has index zero, hence h-1.

The cylinder estimate is weak on the upper side. This preserves the
left endpoint of the cylinder for an all-(B-1) block. The strict lower
bound from Proposition supplies the strict length conclusion.
-/

noncomputable section
open Filter Asymptotics
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Extensions
open LambertDigits.Applications.Classical

/-- Paper: prop:badic (paragraph after Proposition). A finite
extreme block begins at the h-th digit after the radix point. Results
using this definition explicitly require h ≥ 1.
-/
def ExtremeDigitBlock (B : ℕ) (x : ℝ) (h L : ℕ) : Prop :=
  (∀ j < L, LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x (h - 1 + j) = 0) ∨
    (∀ j < L, LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x (h - 1 + j) = B - 1)

theorem badicApproximationBoundNeg {B : ℕ} {x : ℝ}
    (hbound : BadicApproximationBound B x) :
    BadicApproximationBound B (-x) := by
  intro ε hε
  obtain ⟨H, hH, hlarge⟩ := hbound ε hε
  refine ⟨H, hH, ?_⟩
  intro h hh p
  have hp := hlarge h hh (-p)
  have he : |x - ((-p : ℤ) : ℝ) / (B : ℝ)^h| =
      |-x - (p : ℝ) / (B : ℝ)^h| := by
    rw [Int.cast_neg, neg_div, sub_neg_eq_add]
    rw [show -x - (p : ℝ) / (B : ℝ)^h =
      -(x + (p : ℝ) / (B : ℝ)^h) by ring, abs_neg]
  rwa [he] at hp

theorem badicApproximationBoundAbs {B : ℕ} {x : ℝ}
    (hbound : BadicApproximationBound B x) :
    BadicApproximationBound B |x| := by
  by_cases hx : 0 ≤ x
  · simpa only [abs_of_nonneg hx] using hbound
  · simpa only [abs_of_neg (lt_of_not_ge hx)] using
      badicApproximationBoundNeg hbound

theorem zeroDigitsWordCode (B L : ℕ) (y : ℝ)
    (hd : ∀ j < L, LambertDigits.Averages.digit B ((B : ℝ)^j * y) = 0) :
    LambertDigits.Averages.wordCode B L y = 0 := by
  have he := LambertDigits.Averages.wordCode_eq_of_digit_eq B L y 0
    (fun j hj => by simpa [LambertDigits.Averages.digit] using hd j hj)
  simpa [LambertDigits.Averages.wordCode] using he

theorem maximalDigitsWordCode {B : ℕ} (hB : 0 < B) (L : ℕ) (y : ℝ)
    (hd : ∀ j < L, LambertDigits.Averages.digit B ((B : ℝ)^j * y) = B - 1) :
    LambertDigits.Averages.wordCode B L y = B^L - 1 := by
  induction L generalizing y with
  | zero => simp only [LambertDigits.Averages.wordCode_zero, pow_zero, Nat.sub_self]
  | succ L ih =>
      have hd0 : LambertDigits.Averages.digit B y = B - 1 := by
        simpa only [pow_zero, one_mul] using hd 0 (Nat.succ_pos L)
      have htail : ∀ j < L,
          LambertDigits.Averages.digit B ((B : ℝ)^j * ((B : ℝ) * y)) = B - 1 := by
        intro j hj
        simpa only [pow_succ, mul_assoc] using hd (j + 1) (by omega)
      rw [LambertDigits.Averages.wordCode_succ, hd0, ih ((B : ℝ) * y) htail]
      have hpow : 1 ≤ B^L := Nat.one_le_pow L B hB
      have hB1 : 1 ≤ B := hB
      have hsum : (B - 1) * B^L + B^L = B * B^L := by
        calc
          (B - 1) * B^L + B^L = (B - 1) * B^L + 1 * B^L := by rw [one_mul]
          _ = ((B - 1) + 1) * B^L := (Nat.add_mul _ _ _).symm
          _ = B * B^L := by rw [Nat.sub_add_cancel hB1]
      have hnext : B * B^L = B^(L + 1) := by rw [pow_succ, Nat.mul_comm]
      omega

theorem extremeDigitBlockCode {B : ℕ} (hB : 0 < B) (x : ℝ) (h L : ℕ)
    (hblock : ExtremeDigitBlock B x h L) :
    LambertDigits.Averages.wordCode B L ((B : ℝ)^(h - 1) * x) = 0 ∨
      LambertDigits.Averages.wordCode B L ((B : ℝ)^(h - 1) * x) = B^L - 1 := by
  have hd (j : ℕ) :
      LambertDigits.Averages.digit B ((B : ℝ)^j * ((B : ℝ)^(h - 1) * x)) =
        LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x (h - 1 + j) := by
    change LambertDigits.Averages.digit B ((B : ℝ)^j * ((B : ℝ)^(h - 1) * x)) =
      LambertDigits.Averages.digit B ((B : ℝ)^(h - 1 + j) * x)
    congr 1
    rw [pow_add]
    ring
  rcases hblock with hzero | hmax
  · exact Or.inl (zeroDigitsWordCode B L _ (fun j hj => (hd j).trans (hzero j hj)))
  · exact Or.inr (maximalDigitsWordCode hB L _ (fun j hj => (hd j).trans (hmax j hj)))

/-- A genuine endpoint cylinder gives a nearby point of the prefix
grid. The all-maximal-digit case uses the next grid point. -/
theorem extremeWordCodeApproximation {B : ℕ} (hB : 0 < B)
    (x : ℝ) (n L : ℕ)
    (hcode : LambertDigits.Averages.wordCode B L ((B : ℝ)^n * x) = 0 ∨
      LambertDigits.Averages.wordCode B L ((B : ℝ)^n * x) = B^L - 1) :
    ∃ p : ℤ, |x - (p : ℝ) / (B : ℝ)^n| ≤ 1 / (B : ℝ)^(n + L) := by
  let y : ℝ := (B : ℝ)^n * x
  let d : ℝ := (B : ℝ)^n
  let e : ℝ := (B : ℝ)^L
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (B : ℝ) ≠ 0 := hBpos.ne'
  have hd : 0 < d := pow_pos hBpos n
  have he : 0 < e := pow_pos hBpos L
  have hquot : (1 / e) / d = 1 / (B : ℝ)^(n + L) := by
    dsimp [d, e]
    rw [pow_add]
    field_simp [hB0] <;> simp only [Int.fract] <;> ring
  rcases hcode with hzero | hmax
  · have hcyl := (LambertDigits.Averages.fract_mem_digitCylinder_iff hB L 0 y).mpr hzero
    have hfrac : Int.fract y ≤ 1 / e := by
      simpa only [PrimeGapNormality.BFree.digitCylinder, Set.mem_Ico,
        Nat.cast_zero, Nat.cast_one, Nat.cast_pow, zero_add, e] using hcyl.2.le
    refine ⟨⌊y⌋, ?_⟩
    have hid : x - (⌊y⌋ : ℝ) / d = Int.fract y / d := by
      rw [Int.fract]
      dsimp [d, y]
      field_simp [hB0] <;> simp only [Int.fract] <;> ring
    change |x - (⌊y⌋ : ℝ) / d| ≤ _
    rw [hid, abs_div, abs_of_nonneg (Int.fract_nonneg y), abs_of_pos hd]
    exact (div_le_div_of_nonneg_right hfrac hd.le).trans_eq hquot
  · have hcyl :=
      (LambertDigits.Averages.fract_mem_digitCylinder_iff hB L (B^L - 1) y).mpr hmax
    have hlower : ((B^L - 1 : ℕ) : ℝ) / e ≤ Int.fract y := hcyl.1
    have hpow : 1 ≤ B^L := Nat.one_le_pow L B hB
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hlower
    have hmul : e - 1 ≤ Int.fract y * e := (div_le_iff₀ he).mp hlower
    have hfrac : 1 - Int.fract y ≤ 1 / e := by
      apply (le_div_iff₀ he).mpr
      nlinarith
    have hfrac0 : 0 ≤ 1 - Int.fract y := sub_nonneg.mpr (Int.fract_lt_one y).le
    refine ⟨⌊y⌋ + 1, ?_⟩
    have hid : x - (((⌊y⌋ + 1 : ℤ) : ℝ)) / d = -(1 - Int.fract y) / d := by
      rw [Int.fract]
      push_cast
      dsimp [d, y]
      field_simp [hB0] <;> simp only [Int.fract] <;> ring
    change |x - (((⌊y⌋ + 1 : ℤ) : ℝ)) / d| ≤ _
    rw [hid, abs_div, abs_neg, abs_of_nonneg hfrac0, abs_of_pos hd]
    exact (div_le_div_of_nonneg_right hfrac hd.le).trans_eq hquot

theorem extremeDigitBlockApproximation {B : ℕ} (hB : 0 < B)
    (x : ℝ) (h L : ℕ) (hblock : ExtremeDigitBlock B x h L) :
    ∃ p : ℤ, |x - (p : ℝ) / (B : ℝ)^(h - 1)| ≤
      1 / (B : ℝ)^(h - 1 + L) :=
  extremeWordCodeApproximation hB x (h - 1) L
    (extremeDigitBlockCode hB x h L hblock)

theorem extremeDigitBlockLengthOfBound {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hbound : BadicApproximationBound B x) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ h : ℕ, H ≤ h → ∀ L : ℕ,
      ExtremeDigitBlock B x h L → (L : ℝ) < ε * (h : ℝ) := by
  obtain ⟨n₀, hn₀, hlarge⟩ := hbound ε hε
  refine ⟨n₀ + 1, by omega, ?_⟩
  intro h hh L hblock
  obtain ⟨p, hp⟩ := extremeDigitBlockApproximation (by omega : 0 < B) x h L hblock
  have hlow := hlarge (h - 1) (by omega) p
  have hpow : (B : ℝ)^(-(1 + ε) * ((h - 1 : ℕ) : ℝ)) <
      (B : ℝ)^(-((h - 1 + L : ℕ) : ℝ)) := by
    have hu := hlow.trans_le hp
    simpa only [Real.rpow_neg (Nat.cast_nonneg B), Real.rpow_natCast, one_div] using hu
  have hBreal : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hexp := (Real.rpow_lt_rpow_left_iff hBreal).mp hpow
  have hshort : (L : ℝ) < ε * ((h - 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_add] at hexp
    nlinarith
  exact hshort.trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le h 1)) hε.le)

end LambertDigits.Applications.Extensions
