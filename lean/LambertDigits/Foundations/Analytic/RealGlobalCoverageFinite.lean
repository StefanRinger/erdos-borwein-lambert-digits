import LambertDigits.Foundations.Analytic.FiniteCoverageSum
import LambertDigits.Foundations.Analytic.RealCoverageErrors
import LambertDigits.Foundations.Analytic.RealCoverageRoughness
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowAssembly

/-! The finite the corresponding statement normalization with the actual real parameters.
Only the local cell estimates remain as inputs to this algebraic lemma;
the subsequent arbitrary-coupling assembly supplies their actual masks.
-/
noncomputable section
open Finset Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: lem:coverage (Lemma F.18), the quantitative bound for one
actual full cell, including all model and marginal mask losses.
-/
def cellLower (a κ : ℝ) (scale mean : ℝ → ℝ) (angle C : ℝ)
    (b : ℤ) (Y : ℝ) (c : ℤ) : ℝ :=
  let H := cellHeight mean Y
  let L0 := tolerance scale Y
  let I : ℝ := ((H / blockStep a κ scale mean Y : ℕ) : ℝ)
  let K := cellWindowLength angle (mean Y) b H c
  let m : ℝ := (K : ℝ) * roughness scale Y
  I * (1 - 7 / m - exp (-(m / 2 * L0 * centralPoissonConstant / (H : ℝ))) -
    8 / (m * centralPoissonConstant)) -
    (1 + I / reserveThreshold scale mean angle Y) * m * memberOutBound scale C Y

/-- Paper: lem:coverage (Lemma F.18), the exact finite full-cell sum
has the prescribed real-parameter lower normalization, with no change
of mean, center, word length or row-count normalization.
-/
theorem globalCoverageFinite {Row : Type*} [Fintype Row]
    (a κ : ℝ) (scale mean : ℝ → ℝ) {angle C Y : ℝ} (b : ℤ)
    (hangle : 0 < angle) (hμ : 0 ≤ mean Y) (hb0 : 0 ≤ b) (hbμ : (b : ℝ) < mean Y)
    (hH : 0 < cellHeight mean Y) (hL : 0 < wordLength scale Y)
    (hRows : 0 < Fintype.card Row) (hp : 0 ≤ memberOutBound scale C Y)
    (hK : ∀ c ∈ paperCellNumbers angle (mean Y) (wordLength scale Y) (cellHeight mean Y),
      (cellHeight mean Y : ℝ) / (2 * angle) ≤
        (cellWindowLength angle (mean Y) b (cellHeight mean Y) c : ℝ))
    (score : Row → ↥(paperCellNumbers angle (mean Y) (wordLength scale Y)
      (cellHeight mean Y)) → ℝ)
    (hcell : ∀ r c, cellLower a κ scale mean angle C b Y c.val ≤ score r c) :
    countLower a κ scale mean angle C Y ≤
      (∑ r, ∑ c, score r c) * (blockStep a κ scale mean Y : ℝ) /
        ((Fintype.card Row : ℝ) * (wordLength scale Y : ℝ)) := by
  let Cell := ↥(paperCellNumbers angle (mean Y) (wordLength scale Y) (cellHeight mean Y))
  let H := cellHeight mean Y
  let L0 := tolerance scale Y
  let step := blockStep a κ scale mean Y
  let I : ℝ := ((H / step : ℕ) : ℝ)
  let rho := roughness scale Y
  let τ := reserveThreshold scale mean angle Y
  let pout := memberOutBound scale C Y
  let E := modelLoss scale mean angle Y
  let cost := (1 + I / τ) * rho * pout
  let K : Cell → ℕ := fun c => cellWindowLength angle (mean Y) b H c.val
  have hrho : 0 < rho := roughnessPos scale Y
  have hτ : 0 < τ := reserveThresholdPos scale mean hangle hH
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hcost : 0 ≤ cost := by
    dsimp only [cost]
    exact mul_nonneg (mul_nonneg (by positivity) hrho.le) hp
  have hsumK : (∑ c : Cell, (K c : ℝ)) ≤ (wordLength scale Y : ℝ) := by
    have hn : (∑ c : Cell, K c) ≤ wordLength scale Y := by
      calc
        _ = ∑ c ∈ paperCellNumbers angle (mean Y) (wordLength scale Y) H,
            cellWindowLength angle (mean Y) b H c := sum_coe_sort _ _
        _ ≤ _ := sum_cellWindowLength_le hangle hμ hb0 hbμ hH
    exact_mod_cast hn
  have hpoint (r : Row) (c : Cell) : I * (1 - E) - cost * (K c : ℝ) ≤ score r c := by
    have hc := hcell r c
    change I * (1 - 7 / ((K c : ℝ) * rho) -
      exp (-(((K c : ℝ) * rho) / 2 * L0 * centralPoissonConstant / (H : ℝ))) -
        8 / (((K c : ℝ) * rho) * centralPoissonConstant)) -
      (1 + I / τ) * ((K c : ℝ) * rho) * pout ≤ score r c at hc
    have he := cellModelLossLe scale mean hangle hH hrho (hK c.val c.property)
    have he' : 1 - E ≤ 1 - 7 / ((K c : ℝ) * rho) -
        exp (-(((K c : ℝ) * rho) / 2 * L0 * centralPoissonConstant / (H : ℝ))) -
          8 / (((K c : ℝ) * rho) * centralPoissonConstant) := by
      change 7 / ((K c : ℝ) * rho) +
        exp (-(((K c : ℝ) * rho) / 2 * L0 * centralPoissonConstant / (H : ℝ))) +
          8 / (((K c : ℝ) * rho) * centralPoissonConstant) ≤ E at he
      linarith
    have hm := mul_le_mul_of_nonneg_left he' hI
    calc
      _ = I * (1 - E) - (1 + I / τ) * ((K c : ℝ) * rho) * pout := by
        dsimp only [cost]
        ring
      _ ≤ _ := sub_le_sub_right hm _
      _ ≤ _ := hc
  have hn := finiteCoverageSumNormalized score K I E cost (step : ℝ)
    (wordLength scale Y : ℝ) hRows (by exact_mod_cast hL)
    (Nat.cast_nonneg _) hcost hsumK hpoint
  have hfull : (Fintype.card Cell : ℝ) * I =
      (fullBottomCount a κ scale mean angle Y : ℝ) := by
    simp only [Cell, Fintype.card_coe, fullBottomCount, fullCellCount, Nat.cast_mul, I, H, step]
  rw [hfull] at hn
  have hmask : cost * (step : ℝ) ≤ maskLoss a κ scale mean angle C Y :=
    maskCostLe scale mean a κ hangle hH hrho hp
  exact (sub_le_sub_left hmask _).trans hn

end LambertDigits.Foundations.Analytic.RealCoverage
