import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CanonicalWords
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.MaskedSwapEntropy
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SmallTailCode

/-!
# The swap, tail, and normality interfaces use the same actual word

The finite integer code in the swap theorem, the circle code in the small
tail theorem, and the canonical digit code in the normality criterion
are identified explicitly. No equality of abstract replacement observables
is assumed. The only algebraic conversion is casting a natural base power
to the real numbers.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

theorem pivot_wordCode_eq_wordCode (B L : ℕ) (x : ℝ) :
    Pivot.wordCode B L x = wordCode B L x := by
  simp only [Pivot.wordCode, Pivot.circleCode, wordCode, Nat.cast_pow]

theorem finiteCircleWord_eq_wordCodeFin {B : ℕ} (hB : 0 < B)
    (L : ℕ) (x : ℝ) :
    finiteCircleWord B L hB x = wordCodeFin hB L x := by
  apply Fin.ext
  exact pivot_wordCode_eq_wordCode B L x

theorem wordCodeFin_eq_circleCodeFin {B : ℕ} (hB : 0 < B)
    (L : ℕ) (x : ℝ) :
    wordCodeFin hB L x = Pivot.circleCodeFin (B^L) (pow_pos hB L) x := by
  apply Fin.ext
  exact (pivot_wordCode_eq_wordCode B L x).symm

theorem finiteCircleWord_orbit_eq {B : ℕ} (hB : 0 < B)
    (L n : ℕ) (x : ℝ) :
    finiteCircleWord B L hB ((B : ℝ)^n*x) = orbitWord hB L x n :=
  finiteCircleWord_eq_wordCodeFin hB L ((B : ℝ)^n*x)

theorem circleCodeFin_orbit_eq {B : ℕ} (hB : 0 < B)
    (L n : ℕ) (x : ℝ) :
    Pivot.circleCodeFin (B^L) (pow_pos hB L) ((B : ℝ)^n*x) =
      orbitWord hB L x n :=
  (wordCodeFin_eq_circleCodeFin hB L ((B : ℝ)^n*x)).symm

namespace Sample

variable {ι : Type*} (S : Sample ι)

theorem H_swap_words_eq_canonical {B m : ℕ} (hB : 0 < B)
    (L : ℕ) (X : ι → Fin m → ℝ) :
    S.H (fun i d => finiteCircleWord B L hB (X i d)) =
      S.H (fun i d => wordCodeFin hB L (X i d)) := by
  simp_rw [finiteCircleWord_eq_wordCodeFin]

theorem H_circle_orbit_words_eq {B m : ℕ} (hB : 0 < B)
    (L : ℕ) (x : ℝ) (index : ι → Fin m → ℕ) :
    S.H (fun i d => Pivot.circleCodeFin (B^L) (pow_pos hB L)
      ((B : ℝ)^(index i d)*x)) =
      S.H (fun i d => orbitWord hB L x (index i d)) := by
  exact congrArg S.H (funext fun i => funext fun d =>
    circleCodeFin_orbit_eq hB L (index i d) x)

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
