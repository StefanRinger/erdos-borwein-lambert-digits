import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Orbit
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.Indices
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.RemainderCosts

/-! # Exact arithmetic sub-window reconstruction

Equation (4.3) is applied to the exact integer roots from `Indices`. Splitting
each completely additive value into its small-prime part and its remainder
then gives the convergent phase-plus-remainder identity used in Proposition.
All identities are over the reals before reduction modulo one.
-/

open Finset

namespace LambertDigits.Averages

/-- The finite small-prime contribution subtracted in Proposition and used
as the phase in Proposition.
-/
noncomputable def smallPrimePart (f : ℕ → ℤ) (L : ℕ) (y : ℝ) (n : ℤ) : ℝ :=
  primeDivisorSum ((⌊y⌋₊).primesLE.filter fun p => ¬ p ∣ L) (fun p => (f p : ℝ)) n

/-- Splitting into small-prime and remainder contributions is exact (the relevant section).
-/
theorem smallPrimePart_add_remainder (f : ℕ → ℤ) (L : ℕ) (y : ℝ) (n : ℤ) :
    smallPrimePart f L y n + arithmeticRemainder f L y n = (f n.natAbs : ℝ) := by
  simp only [smallPrimePart, arithmeticRemainder]
  ring

/-- A weighted divisor sum is bounded by the sum of its coefficient magnitudes,
independently of the argument (Proposition, phase convergence).
-/
theorem abs_primeDivisorSum_le_sum_abs (P : Finset ℕ) (c : ℕ → ℝ) (n : ℤ) :
    |primeDivisorSum P c n| ≤ ∑ p ∈ P, |c p| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases hp : (p : ℤ) ∣ n <;> simp [hp]

/-- Every geometrically weighted small-prime sequence is absolutely summable,
even for an arbitrary sequence of integer arguments.
-/
theorem summable_smallPrimePart {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℤ) (L : ℕ)
    (y : ℝ) (n : ℕ → ℤ) :
    Summable (fun j => smallPrimePart f L y (n j) / (B : ℝ) ^ (j + 1)) := by
  have h := (summable_one_div_base_pow hB).mul_left
    (∑ p ∈ (⌊y⌋₊).primesLE.filter (fun p => ¬ p ∣ L), |(f p : ℝ)|)
  refine h.of_norm_bounded fun j => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ B ^ (j + 1))]
  simpa only [mul_one_div, smallPrimePart] using div_le_div_of_nonneg_right
    (abs_primeDivisorSum_le_sum_abs _ _ (n j)) (by positivity : (0 : ℝ) ≤ B ^ (j + 1))

/-- The exact dilation identity at a corner's actual integer root (the relevant section,
equation (4.3)).
-/
theorem cornerTail_dilation {B D W ℓ : ℕ} (hB : 2 ≤ B) {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f)
    (hs : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    (c : SubwindowCorner D W ℓ) (s n : ℤ) (hn : 0 ≤ n)
    (hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s) :
    arithmeticTail B f (cornerRoot c s n) =
      (∑' j : ℕ, (f (n + cornerShift c s j).natAbs : ℝ) / (B : ℝ) ^ (j + 1)) -
        (f c.divisor : ℝ) / ((B : ℝ) - 1) := by
  rw [arithmeticTail_dilation hB hf hs c.divisor_pos]
  congr 1
  apply tsum_congr
  intro j
  rw [natAbs_add_cornerShift c s n j hn hdiv]

/-- The dilated arithmetic series at a corner is absolutely summable (the relevant section).
-/
theorem summable_cornerArithmeticTail {B D W ℓ : ℕ} (hB : 2 ≤ B) {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f)
    (hs : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    (c : SubwindowCorner D W ℓ) (s n : ℤ) (hn : 0 ≤ n)
    (hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s) :
    Summable (fun j : ℕ => (f (n + cornerShift c s j).natAbs : ℝ) /
      (B : ℝ) ^ (j + 1)) := by
  have hfixed := (summable_one_div_base_pow hB).mul_left (f c.divisor : ℝ)
  have htail := summable_arithmeticTail_of_summable (by omega : B ≠ 0) hs (cornerRoot c s n)
  refine (hfixed.add htail).congr fun j => ?_
  rw [natAbs_add_cornerShift c s n j hn hdiv]
  exact (hf.dilatedTailTerm B (cornerRoot c s n) j c.divisor_pos).symm

/-- The small-prime phase `S_{d,t}(n)` of a sub-window corner (the relevant section).
-/
noncomputable def cornerPhase {D W ℓ : ℕ} (B : ℕ) (f : ℕ → ℤ) (L : ℕ) (y : ℝ)
    (c : SubwindowCorner D W ℓ) (s n : ℤ) : ℝ :=
  ∑' j : ℕ, smallPrimePart f L y (n + cornerShift c s j) / (B : ℝ) ^ (j + 1)

/-- The complete geometrically weighted remainder at a corner (the relevant section).
-/
noncomputable def cornerRemainderTail {D W ℓ : ℕ} (B : ℕ) (f : ℕ → ℤ) (L : ℕ) (y : ℝ)
    (c : SubwindowCorner D W ℓ) (s n : ℤ) : ℝ :=
  ∑' j : ℕ, arithmeticRemainder f L y (n + cornerShift c s j) / (B : ℝ) ^ (j + 1)

/-- The corner remainder series is absolutely summable (the relevant section).
-/
theorem summable_cornerRemainderTail {B D W ℓ : ℕ} (hB : 2 ≤ B) {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f)
    (hs : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    (L : ℕ) (y : ℝ) (c : SubwindowCorner D W ℓ) (s n : ℤ) (hn : 0 ≤ n)
    (hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s) :
    Summable (fun j : ℕ => arithmeticRemainder f L y (n + cornerShift c s j) /
      (B : ℝ) ^ (j + 1)) := by
  have ha := summable_cornerArithmeticTail hB hf hs c s n hn hdiv
  have hp := summable_smallPrimePart hB f L y (fun j => n + cornerShift c s j)
  exact (ha.sub hp).congr fun j => by simp only [arithmeticRemainder, smallPrimePart, sub_div]

/-- Exact reconstruction from the small-prime phase, full arithmetic remainder
and deterministic dilation shift (the relevant section--4.2).
-/
theorem cornerTail_eq_phase_add_remainder {B D W ℓ : ℕ} (hB : 2 ≤ B) {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f)
    (hs : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    (L : ℕ) (y : ℝ) (c : SubwindowCorner D W ℓ) (s n : ℤ) (hn : 0 ≤ n)
    (hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s) :
    arithmeticTail B f (cornerRoot c s n) = cornerPhase B f L y c s n +
      cornerRemainderTail B f L y c s n - (f c.divisor : ℝ) / ((B : ℝ) - 1) := by
  rw [cornerTail_dilation hB hf hs c s n hn hdiv, cornerPhase, cornerRemainderTail,
    ← (summable_smallPrimePart hB f L y (fun j => n + cornerShift c s j)).tsum_add
      (summable_cornerRemainderTail hB hf hs L y c s n hn hdiv)]
  congr 1
  apply tsum_congr
  intro j
  rw [← add_div, smallPrimePart_add_remainder]

end LambertDigits.Averages
