import LambertDigits.Divisors.RightReturnAlgebra
import LambertDigits.Digits.Laws.UniformDistribution

/-! # Exact equivalence between right returns and recurring initial words

The words are the actual canonical radix digits. Their common cylinder
has diameter B to the negative word length, including every endpoint
under the fixed half-open cylinder convention.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.Divisors

/-- Equal literal radix words put their fractional parts at distance
strictly below the cylinder length. -/
theorem fract_difference_lt_of_wordCode_eq {B : ℕ} (hB : 0 < B)
    (k : ℕ) (x y : ℝ)
    (hword : LambertDigits.Averages.wordCode B k y = LambertDigits.Averages.wordCode B k x) :
    Int.fract y - Int.fract x < ((B : ℝ)^k)⁻¹ := by
  have hx := (LambertDigits.Digits.Laws.wordCode_eq_iff_fract_mem hB k
    (LambertDigits.Averages.wordCode B k x) x).mp rfl
  have hy := (LambertDigits.Digits.Laws.wordCode_eq_iff_fract_mem hB k
    (LambertDigits.Averages.wordCode B k x) y).mp hword
  have he : (((LambertDigits.Averages.wordCode B k x : ℝ)+1)/(B : ℝ)^k) -
      (LambertDigits.Averages.wordCode B k x : ℝ)/(B : ℝ)^k = ((B : ℝ)^k)⁻¹ := by ring
  linarith [hx.1, hy.2]

/-- the one-sided paragraph after `thm:pisot-large-divisors`:
strict right returns retain every actual initial radix digit.
-/
theorem right_returns_digit_blocks {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (hreturn : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ z : ℤ,
        (B : ℝ)^N*x = x+δ+z) (k : ℕ) :
    ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧
      Int.fract x < Int.fract ((B : ℝ)^N*x) ∧
      ∀ j : ℕ, j < k →
        LambertDigits.Averages.digit B ((B : ℝ)^(N+j)*x) =
          LambertDigits.Averages.digit B ((B : ℝ)^j*x) := by
  apply (right_returns_initial_blocks hB x hreturn k).mono
  intro N hN
  obtain ⟨hN,hgreater,hprefix⟩ := hN
  have hcode : LambertDigits.Averages.wordCode B k ((B : ℝ)^N*x) =
      LambertDigits.Averages.wordCode B k x := by
    simpa only [Int.floor_toNat, LambertDigits.Averages.wordCode] using
      congrArg Int.toNat (hprefix k le_rfl)
  have hd := LambertDigits.Averages.digit_eq_of_wordCode_eq (by omega : 0 < B) k _ _ hcode
  refine ⟨hN,hgreater,?_⟩
  intro j hj
  simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using hd j hj

/-- the converse of the printed equivalence: increasingly long
recurring initial digit words with larger fractional continuation give
arbitrarily small strict right returns modulo an actual integer.
-/
theorem right_returns_of_initial_digit_blocks {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (hblocks : ∀ k : ℕ, ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧
      Int.fract x < Int.fract ((B : ℝ)^N*x) ∧
      ∀ j : ℕ, j < k →
        LambertDigits.Averages.digit B ((B : ℝ)^(N+j)*x) =
          LambertDigits.Averages.digit B ((B : ℝ)^j*x)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ z : ℤ,
        (B : ℝ)^N*x = x+δ+z := by
  intro ε hε
  have hB1 : (1 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr hB0.le) (inv_lt_one_of_one_lt₀ hB1)
  obtain ⟨k,hk⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
  have hk' : ((B : ℝ)^k)⁻¹ < ε := by simpa only [inv_pow] using hk
  apply (hblocks k).mono
  intro N hN
  obtain ⟨hN,hgreater,hdigits⟩ := hN
  have hword : LambertDigits.Averages.wordCode B k ((B : ℝ)^N*x) =
      LambertDigits.Averages.wordCode B k x := by
    apply LambertDigits.Averages.wordCode_eq_of_digit_eq
    intro j hj
    simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using hdigits j hj
  let δ : ℝ := Int.fract ((B : ℝ)^N*x) - Int.fract x
  have hδ : δ < ε :=
    (fract_difference_lt_of_wordCode_eq (by omega : 0 < B) k x _ hword).trans hk'
  refine ⟨hN,δ,sub_pos.mpr hgreater,hδ,
    Int.floor ((B : ℝ)^N*x)-Int.floor x,?_⟩
  dsimp only [δ]
  rw [Int.cast_sub,Int.fract,Int.fract]
  ring

/-- the exact printed equivalence between strict right returns
and infinitely recurring initial digit words with larger continuation.
-/
theorem right_returns_iff_initial_digit_blocks {B : ℕ} (hB : 2 ≤ B) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ z : ℤ,
        (B : ℝ)^N*x = x+δ+z) ↔
    (∀ k : ℕ, ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧
      Int.fract x < Int.fract ((B : ℝ)^N*x) ∧
      ∀ j : ℕ, j < k →
        LambertDigits.Averages.digit B ((B : ℝ)^(N+j)*x) =
          LambertDigits.Averages.digit B ((B : ℝ)^j*x)) :=
  ⟨right_returns_digit_blocks hB x, right_returns_of_initial_digit_blocks hB x⟩

#print axioms fract_difference_lt_of_wordCode_eq
#print axioms right_returns_digit_blocks
#print axioms right_returns_of_initial_digit_blocks
#print axioms right_returns_iff_initial_digit_blocks
end LambertDigits.Divisors
