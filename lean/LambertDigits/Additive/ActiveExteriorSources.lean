import LambertDigits.Additive.ActiveExteriorMoment
import LambertDigits.Additive.ActivePhaseFieldParameters

/-! # Exterior sources under the actual active AP sample -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all literal ceiling sources in the restricted half-word family lie below the true fixed multiple 6Y. -/
theorem ceilingSourceLeSixOutput {w : ℕ → ℕ} {η Y : ℝ} (hY : 1 ≤ Y)
    (hη : η ≤ 1/2) {d n : ℕ} (hd : d ∈ phaseWordSet w η Y)
    (hn : n ∈ sample (sampleScale w Y)) :
    coverIndex d n ≤ ⌊6*Y⌋₊ := by
  have hdpos := dilations_pos hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hD0 : (0 : ℝ) ≤ dilation w Y := Nat.cast_nonneg _
  have hdD : (d : ℝ) ≤ dilation w Y := by exact_mod_cast dilations_le hd
  have hhalf : (dilation w Y : ℝ) ≤ 2*(d : ℝ) := by
    have hr := dilations_restricted hd
    have hηD := mul_le_mul_of_nonneg_right hη hD0
    nlinarith
  have hshift : (d : ℝ)*(0+1 : ℝ) ≤ sampleScale w Y := by
    simp only [zero_add,mul_one]
    exact hdD.trans (by unfold sampleScale; nlinarith)
  have hc := (shiftedCeilingSourceBounds (j := 0) hdpos hn (by simpa using hshift)).2
  simp only [Nat.add_zero] at hc
  have hratio : 3*sampleScale w Y/(d : ℝ) ≤ 6*Y := by
    apply (div_le_iff₀ hdR).mpr
    have hm := mul_le_mul_of_nonneg_right hhalf (by linarith : 0 ≤ Y)
    dsimp only [sampleScale]
    nlinarith
  exact hc.trans (Nat.floor_mono hratio)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual active exterior error, with the fixed small-prime correction retained. -/
def exteriorError (w : ℕ → ℕ) (C P k : ℕ) (Y : ℝ) : ℝ :=
  12 * (3/2 : ℝ) ^ ((P.primesLE.card : ℝ) -
      (margin w (primePreservingBound w C P k) Y : ℝ) / primePreservingBound w C P k) *
    Real.exp ((1/2 : ℝ)*activeScale w (6*Y) + momentError (3/2))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual original AP mean of exterior target cells for one restricted dilation. -/
theorem exteriorWordMeanLe (w : ℕ → ℕ) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    {g : ℕ} {η Y : ℝ} (hY : 1 ≤ Y) (hη : η ≤ 1/2)
    (hN : 4*(modulus w Y : ℝ) ≤ sampleScale w Y)
    (hx : margin w (primePreservingBound w C P k) Y <
      wordLength w (primePreservingBound w C P k) g Y)
    {d : ℕ} (hd : d ∈ phaseWordSet w η Y) :
    samplesMean (sampleScale w Y) (modulus w Y) (fun n =>
      outsideCellTest (primePreservingTruncation w P k) (coverIndex d n)
        (phaseReadLength w (primePreservingBound w C P k) g Y)
        (margin w (primePreservingBound w C P k) Y)
        (wordLength w (primePreservingBound w C P k) g Y)) ≤ exteriorError w C P k Y := by
  have hY0 : 0 < Y := by linarith
  have hN0 := sampleScalePos (w := w) hY0
  have hw0 : ∀ n ∈ sample (sampleScale w Y), 0 ≤ pointMass (sampleScale w Y) (modulus w Y) n :=
    fun n _ => point_mass_nonneg _ _ _
  have hw1 : ∀ n ∈ sample (sampleScale w Y),
      pointMass (sampleScale w Y) (modulus w Y) n ≤ 2/sampleScale w Y :=
    fun n _ => point_mass_le_two_div (modulusPos w Y) hN
  have hfin := weighted_outside_cell_test_le (primePreservingTruncation w P k)
    (sample (sampleScale w Y)) (dilations_pos hd) hx
    (show wordLength w (primePreservingBound w C P k) g Y ≤
      phaseReadLength w (primePreservingBound w C P k) g Y by unfold phaseReadLength; omega)
    (fun n hn => ceilingSourceLeSixOutput hY hη hd hn)
    (pointMass (sampleScale w Y) (modulus w Y)) (by positivity : 0 ≤ 2/sampleScale w Y) hw0 hw1
  have htail := truncatedExteriorPrefixLe w C P k ⌊6*Y⌋₊
    (margin w (primePreservingBound w C P k) Y) hC
    (by norm_num : (1 : ℝ) < 3/2) (by norm_num : (3/2 : ℝ) < 2)
  norm_num only [show (3/2 : ℝ)-1=1/2 by norm_num] at htail
  change ((outsideSources (primePreservingTruncation w P k) ⌊6*Y⌋₊
      (margin w (primePreservingBound w C P k) Y)).card : ℝ) ≤
    (3/2 : ℝ) ^ ((P.primesLE.card : ℝ) -
      (margin w (primePreservingBound w C P k) Y : ℝ)/primePreservingBound w C P k) *
      (⌊6*Y⌋₊ : ℝ) * Real.exp ((1/2 : ℝ)*activeScale w (6*Y) + momentError (3/2)) at htail
  have hdD : (d : ℝ) ≤ dilation w Y := by exact_mod_cast dilations_le hd
  have hfactor : (d : ℝ)*(2/sampleScale w Y) ≤ 2/Y := by
    calc
      _ ≤ (dilation w Y : ℝ)*(2/sampleScale w Y) := mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = _ := by
        have hD : (dilation w Y : ℝ) ≠ 0 := by exact_mod_cast (dilationPos w Y).ne'
        unfold sampleScale
        field_simp
  have hUfactor : (2/Y)*(⌊6*Y⌋₊ : ℝ) ≤ 12 := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 6*Y))
      (by positivity : 0 ≤ 2/Y)
    have heq : (2/Y)*(6*Y)=12 := by field_simp; norm_num
    exact h.trans_eq heq
  rw [←sum_point_mass_mul (modulusPos w Y)]
  calc
    _ ≤ (d : ℝ)*(2/sampleScale w Y)*
        (outsideSources (primePreservingTruncation w P k) ⌊6*Y⌋₊
          (margin w (primePreservingBound w C P k) Y)).card := hfin
    _ ≤ (2/Y)*(outsideSources (primePreservingTruncation w P k) ⌊6*Y⌋₊
          (margin w (primePreservingBound w C P k) Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2/Y)*((3/2 : ℝ)^((P.primesLE.card : ℝ)-
      (margin w (primePreservingBound w C P k) Y : ℝ)/primePreservingBound w C P k)*
      (⌊6*Y⌋₊ : ℝ)*Real.exp ((1/2 : ℝ)*activeScale w (6*Y)+momentError (3/2))) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2/Y)*(⌊6*Y⌋₊ : ℝ))*((3/2 : ℝ)^((P.primesLE.card : ℝ)-
      (margin w (primePreservingBound w C P k) Y : ℝ)/primePreservingBound w C P k)*
      Real.exp ((1/2 : ℝ)*activeScale w (6*Y)+momentError (3/2))) := by ring
    _ ≤ 12*((3/2 : ℝ)^((P.primesLE.card : ℝ)-
      (margin w (primePreservingBound w C P k) Y : ℝ)/primePreservingBound w C P k)*
      Real.exp ((1/2 : ℝ)*activeScale w (6*Y)+momentError (3/2))) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by unfold exteriorError; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the original AP exterior-cell mean, averaged over the actual restricted dilation family. -/
def exteriorCellMean (f w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ) : ℝ :=
  (∑ d ∈ phaseWordSet w η Y,
    samplesMean (sampleScale w Y) (modulus w Y) (fun n =>
      outsideCellTest f (coverIndex d n) (phaseReadLength w C' g Y)
        (margin w C' Y) (wordLength w C' g Y))) / (phaseWordSet w η Y).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), nonnegativity of the literal exterior-cell mean. -/
theorem exteriorCellMeanNonneg (f w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η Y : ℝ) :
    0 ≤ exteriorCellMean f w C' g η Y := by
  unfold exteriorCellMean samplesMean classesMean LambertDigits.Additive.Model.TameModel.outsideCellTest
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro d hd
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro a ha
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro n hn
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun x _ => by split_ifs <;> norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual exterior mean has no lost window-length factor. -/
theorem exteriorCellMeanLe (w : ℕ → ℕ) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    {g : ℕ} {η Y : ℝ} (hY : 1 ≤ Y) (hη0 : 0 < η) (hη : η ≤ 1/2)
    (hN : 4*(modulus w Y : ℝ) ≤ sampleScale w Y)
    (hx : margin w (primePreservingBound w C P k) Y <
      wordLength w (primePreservingBound w C P k) g Y) :
    exteriorCellMean (primePreservingTruncation w P k) w
      (primePreservingBound w C P k) g η Y ≤ exteriorError w C P k Y := by
  have hcard : (0 : ℝ) < (phaseWordSet w η Y).card := by
    exact_mod_cast card_pos.mpr (dilations_nonempty (dilationPos w Y) hη0 (by linarith))
  unfold exteriorCellMean
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ ∑ _d ∈ phaseWordSet w η Y, exteriorError w C P k Y :=
      sum_le_sum (fun d hd => exteriorWordMeanLe w C P k hC hY hη hN hx hd)
    _ = _ := by simp [mul_comm]

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.exteriorWordMeanLe
#print axioms LambertDigits.Additive.Active.exteriorCellMeanLe
