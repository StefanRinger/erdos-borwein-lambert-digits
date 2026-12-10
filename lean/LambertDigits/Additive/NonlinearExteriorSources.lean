import LambertDigits.Additive.NonlinearExteriorMoment
import LambertDigits.Additive.ActiveIncidenceExceptions

/-! # Original exterior sources under the nonlinear AP sample -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Nonlinear
open LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), all
original ceiling sources in a retained word lie below the fixed height 6Y. -/
theorem ceilingSourceLeSixOutput {η Y : ℝ} (hY : 1 ≤ Y)
    (hη : η ≤ 1/2) {d n : ℕ} (hd : d ∈ words η Y)
    (hn : n ∈ sample (PaperParameter.N Y)) : coverIndex d n ≤ ⌊6*Y⌋₊ := by
  have hdpos := dilations_pos hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hD0 : (0 : ℝ) ≤ PaperParameter.D Y := Nat.cast_nonneg _
  have hdD : (d : ℝ) ≤ PaperParameter.D Y := by exact_mod_cast dilations_le hd
  have hhalf : (PaperParameter.D Y : ℝ) ≤ 2*(d : ℝ) := by
    have hr := dilations_restricted hd
    have hηD := mul_le_mul_of_nonneg_right hη hD0
    nlinarith
  have hshift : (d : ℝ)*(0+1 : ℝ) ≤ PaperParameter.N Y := by
    simp only [zero_add,mul_one]
    exact hdD.trans (by unfold PaperParameter.N; nlinarith)
  have hc := (Active.shiftedCeilingSourceBounds (j := 0) hdpos hn (by simpa using hshift)).2
  simp only [Nat.add_zero] at hc
  have hratio : 3*PaperParameter.N Y/(d : ℝ) ≤ 6*Y := by
    apply (div_le_iff₀ hdR).mpr
    have hm := mul_le_mul_of_nonneg_right hhalf (by linarith : 0 ≤ Y)
    dsimp only [PaperParameter.N]
    nlinarith
  exact hc.trans (Nat.floor_mono hratio)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
exterior error uses the unchanged omega moment and actual nonlinear margin. -/
def exteriorError (Y : ℝ) : ℝ :=
  12*(3/2 : ℝ)^(-(12*scale Y))*
    Real.exp ((1/2 : ℝ)*primeReciprocal (6*Y)+momentError (3/2))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
literal exterior-cell AP mean of every retained word obeys the same tail. -/
theorem exteriorWordMeanLe {alpha η Y : ℝ} (ha : 0 < alpha)
    (hl : 0 ≤ scale Y) (hY : 1 ≤ Y) (hη : η ≤ 1/2)
    (hN : 4*(PaperParameter.Q Y : ℝ) ≤ PaperParameter.N Y)
    (hx : margin alpha Y < wordLength alpha Y)
    {d : ℕ} (hd : d ∈ words η Y) :
    samplesMean (PaperParameter.N Y) (PaperParameter.Q Y) (fun n =>
      LambertDigits.Additive.Model.TameModel.outsideCellTest (powerOmegaShift alpha) (coverIndex d n)
        (readLength alpha Y) (margin alpha Y) (wordLength alpha Y)) ≤ exteriorError Y := by
  have hY0 : 0 < Y := by linarith
  have hN0 := PaperParameter.N_pos hY0
  have hw0 : ∀ n ∈ sample (PaperParameter.N Y),
      0 ≤ pointMass (PaperParameter.N Y) (PaperParameter.Q Y) n :=
    fun n _ => point_mass_nonneg _ _ _
  have hw1 : ∀ n ∈ sample (PaperParameter.N Y),
      pointMass (PaperParameter.N Y) (PaperParameter.Q Y) n ≤ 2/PaperParameter.N Y :=
    fun n _ => point_mass_le_two_div (PaperParameter.Q_pos Y) hN
  have hfin := weighted_outside_cell_test_le (powerOmegaShift alpha)
    (sample (PaperParameter.N Y)) (dilations_pos hd) hx
    (show wordLength alpha Y ≤ readLength alpha Y by unfold readLength; omega)
    (fun n hn => ceilingSourceLeSixOutput hY hη hd hn)
    (pointMass (PaperParameter.N Y) (PaperParameter.Q Y))
    (by positivity : 0 ≤ 2/PaperParameter.N Y) hw0 hw1
  have htail := exteriorPrefixLe ha hl ⌊6*Y⌋₊
    (by norm_num : (1 : ℝ)<3/2) (by norm_num : (3/2 : ℝ)<2)
  norm_num only [show (3/2 : ℝ)-1=1/2 by norm_num] at htail
  change ((outsideSources (powerOmegaShift alpha) ⌊6*Y⌋₊ (margin alpha Y)).card : ℝ) ≤
    (3/2 : ℝ)^(-(12*scale Y))*(⌊6*Y⌋₊ : ℝ)*
      Real.exp ((1/2 : ℝ)*primeReciprocal (6*Y)+momentError (3/2)) at htail
  have hdD : (d : ℝ) ≤ PaperParameter.D Y := by exact_mod_cast dilations_le hd
  have hfactor : (d : ℝ)*(2/PaperParameter.N Y) ≤ 2/Y := by
    calc
      _ ≤ (PaperParameter.D Y : ℝ)*(2/PaperParameter.N Y) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = _ := by
        have hD : (PaperParameter.D Y : ℝ) ≠ 0 := by exact_mod_cast (PaperParameter.D_pos Y).ne'
        unfold PaperParameter.N
        field_simp
  have hUfactor : (2/Y)*(⌊6*Y⌋₊ : ℝ) ≤ 12 := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 6*Y))
      (by positivity : 0 ≤ 2/Y)
    have heq : (2/Y)*(6*Y)=12 := by field_simp; norm_num
    exact h.trans_eq heq
  rw [←sum_point_mass_mul (PaperParameter.Q_pos Y)]
  calc
    _ ≤ (d : ℝ)*(2/PaperParameter.N Y)*
        (outsideSources (powerOmegaShift alpha) ⌊6*Y⌋₊ (margin alpha Y)).card := hfin
    _ ≤ (2/Y)*(outsideSources (powerOmegaShift alpha) ⌊6*Y⌋₊ (margin alpha Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2/Y)*((3/2 : ℝ)^(-(12*scale Y))*(⌊6*Y⌋₊ : ℝ)*
        Real.exp ((1/2 : ℝ)*primeReciprocal (6*Y)+momentError (3/2))) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2/Y)*(⌊6*Y⌋₊ : ℝ))*((3/2 : ℝ)^(-(12*scale Y))*
        Real.exp ((1/2 : ℝ)*primeReciprocal (6*Y)+momentError (3/2))) := by ring
    _ ≤ 12*((3/2 : ℝ)^(-(12*scale Y))*
        Real.exp ((1/2 : ℝ)*primeReciprocal (6*Y)+momentError (3/2))) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by unfold exteriorError; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
original exterior-cell mean averaged over exactly the retained dilations. -/
def exteriorCellMean (alpha η Y : ℝ) : ℝ :=
  (∑ d ∈ words η Y, samplesMean (PaperParameter.N Y) (PaperParameter.Q Y) (fun n =>
    LambertDigits.Additive.Model.TameModel.outsideCellTest (powerOmegaShift alpha) (coverIndex d n)
      (readLength alpha Y) (margin alpha Y) (wordLength alpha Y)))/(words η Y).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
actual exterior mean is nonnegative at every scale. -/
theorem exteriorCellMeanNonneg (alpha η Y : ℝ) : 0 ≤ exteriorCellMean alpha η Y := by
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

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
actual nonlinear exterior bound loses no word-length factor. -/
theorem exteriorCellMeanLe {alpha η Y : ℝ} (ha : 0 < alpha)
    (hl : 0 ≤ scale Y) (hY : 1 ≤ Y) (hη0 : 0 < η) (hη : η ≤ 1/2)
    (hN : 4*(PaperParameter.Q Y : ℝ) ≤ PaperParameter.N Y)
    (hx : margin alpha Y < wordLength alpha Y) :
    exteriorCellMean alpha η Y ≤ exteriorError Y := by
  have hcard : (0 : ℝ) < (words η Y).card := by
    exact_mod_cast card_pos.mpr (dilations_nonempty (PaperParameter.D_pos Y) hη0 (by linarith))
  unfold exteriorCellMean
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ ∑ _d ∈ words η Y, exteriorError Y :=
      sum_le_sum (fun d hd => exteriorWordMeanLe ha hl hY hη hN hx hd)
    _ = _ := by simp [mul_comm]

end LambertDigits.Additive.Nonlinear
