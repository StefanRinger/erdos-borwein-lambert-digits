import LambertDigits.Additive.ActiveArithmeticExceptions
import LambertDigits.Additive.ColoredPhaseGeometry
import LambertDigits.Arithmetic.Model.DeletionCost

/-! # The literal active read mask and its finite deletion cost -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the prescribed integer multiplicity cutoff at the exact active parameter. -/
def readMultiplicityCap (w : ℕ → ℕ) (Y : ℝ) : ℕ :=
  ⌊LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y)⌋₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the prescribed integer small-factor deletion budget. -/
def readSmallFactorCap (w : ℕ → ℕ) (Y : ℝ) : ℕ :=
  ⌊LambertDigits.Arithmetic.Model.PaperParameter.B1 (parameterIndex w Y)⌋₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the full dilation interval used by the original read-multiplicity deletion. -/
def fullReadDilations (w : ℕ → ℕ) (Y : ℝ) : Finset ℕ :=
  Ioc (dilation w Y/2) (dilation w Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the already proved scalar deletion rate evaluated at the exact active parameter. -/
def readDeletionRate (w : ℕ → ℕ) (Y : ℝ) : ℝ :=
  LambertDigits.Arithmetic.Model.PaperArray.deletionRate (parameterIndex w Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the two literal deletion tests in the actual active read mask. -/
def readDeletionFailure (w : ℕ → ℕ) (Y : ℝ) (a t : ℕ) : Prop :=
  readMultiplicityCap w Y < wordDivisorMultiplicity (fullReadDilations w Y) (a+t) ∨
    readSmallFactorCap w Y < smallOmega (dilation w Y) (Nat.gcd (modulus w Y) (a+t))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true incidence cost of either deletion rule at one actual offset. -/
def readDeletionCost (w : ℕ → ℕ) (Y : ℝ) (ds : Finset ℕ) (L a t : ℕ) : ℝ :=
  if readDeletionFailure w Y a t then ((shiftIncidences ds L a t).card : ℝ) else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the unchanged original class mean of all actual deletion incidences. -/
def readDeletionMean (w : ℕ → ℕ) (Y : ℝ) (ds T : Finset ℕ) (L : ℕ) : ℝ :=
  residueAverage (modulus w Y) (fun a => ∑ t ∈ T, readDeletionCost w Y ds L a t)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the small-factor count in the read mask is exactly the restricted Omega used by the existing weighted moment. -/
theorem smallOmegaEqRestrictedOmega (D n : ℕ) :
    smallOmega D n = OmegaIn (Set.Iic D) n := by
  unfold smallOmega smallPrimeFactors OmegaIn
  apply sum_congr
  · ext p
    simp only [mem_filter,Set.mem_Iic]
  · intro p hp
    rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the floor cutoffs give exactly the existing real-threshold deletion event. -/
theorem readDeletionFailureIffReal (w : ℕ → ℕ) (Y : ℝ)
    (hm : 0 ≤ LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y)) (a t : ℕ) :
    readDeletionFailure w Y a t ↔
      LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y) < (wordMultiplicity (fullReadDilations w Y) (a+t) : ℝ) ∨
      LambertDigits.Arithmetic.Model.PaperParameter.B1 (parameterIndex w Y) <
        (OmegaIn (Set.Iic (dilation w Y)) (Nat.gcd (modulus w Y) (a+t)) : ℝ) := by
  have hw (n : ℕ) : wordDivisorMultiplicity (fullReadDilations w Y) n =
      wordMultiplicity (fullReadDilations w Y) n := rfl
  have hB : 0 ≤ LambertDigits.Arithmetic.Model.PaperParameter.B1 (parameterIndex w Y) := by
    unfold LambertDigits.Arithmetic.Model.PaperParameter.B1
    exact sq_nonneg _
  simp only [readDeletionFailure,readMultiplicityCap,readSmallFactorCap,hw,
    smallOmegaEqRestrictedOmega,Nat.floor_lt hm,Nat.floor_lt hB]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual fiber cost is bounded by the full original word multiplicity on the same deletion event. -/
theorem readDeletionCostLe (w : ℕ → ℕ) (Y : ℝ)
    (hm : 0 ≤ LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y))
    (ds : Finset ℕ) (hds : ds ⊆ fullReadDilations w Y) (L a t : ℕ) :
    readDeletionCost w Y ds L a t ≤
      if LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y) < (wordMultiplicity (fullReadDilations w Y) (a+t) : ℝ) ∨
        LambertDigits.Arithmetic.Model.PaperParameter.B1 (parameterIndex w Y) <
          (OmegaIn (Set.Iic (dilation w Y)) (Nat.gcd (modulus w Y) (a+t)) : ℝ)
      then (wordMultiplicity (fullReadDilations w Y) (a+t) : ℝ) else 0 := by
  have hpos : ∀ d ∈ ds, 0 < d := by
    intro d hd
    have := (mem_Ioc.mp (hds hd)).1
    omega
  have hc := card_shift_incidences_le_word_multiplicity hpos hds L a t
  unfold readDeletionCost
  rw [propext (readDeletionFailureIffReal w Y hm a t)]
  split_ifs
  · exact_mod_cast hc
  · exact le_rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the existing free deletion moment bounds the actual active per-offset incidence loss. -/
theorem readDeletionOffsetMeanLe (w : ℕ → ℕ) (Y : ℝ)
    (hm : 0 < LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y))
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ dilation w Y → d ∣ modulus w Y)
    (ds : Finset ℕ) (hds : ds ⊆ fullReadDilations w Y) (L t : ℕ) :
    residueAverage (modulus w Y) (fun a => readDeletionCost w Y ds L a t) ≤ readDeletionRate w Y := by
  have hdiv : ∀ d ∈ fullReadDilations w Y, d ∣ modulus w Y := by
    intro d hd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    exact hdQ d (by omega) hu
  have hfin := residueAverage_deletion_cost_le (Set.Iic (dilation w Y))
    (modulusPos w Y) (dilationPos w Y) (fullReadDilations w Y) (fun _ h => h) hdiv
    (z := (3/2 : ℝ)) (m := LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y))
    (B := LambertDigits.Arithmetic.Model.PaperParameter.B1 (parameterIndex w Y))
    (by norm_num) (by norm_num) hm (fun _ _ h => h) t
  have hexp : 2*(((3/2 : ℝ)-1)*
      (∑ p ∈ (dilation w Y).primesLE, (p : ℝ)⁻¹)+momentError (3/2)) =
      (∑ p ∈ (dilation w Y).primesLE, (p : ℝ)⁻¹)+6 := by norm_num [momentError]; ring
  rw [hexp] at hfin
  calc
    _ ≤ residueAverage (modulus w Y) (fun a =>
      if LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y) < (wordMultiplicity (fullReadDilations w Y) (a+t) : ℝ) ∨
        LambertDigits.Arithmetic.Model.PaperParameter.B1 (parameterIndex w Y) <
          (OmegaIn (Set.Iic (dilation w Y)) (Nat.gcd (modulus w Y) (a+t)) : ℝ)
      then (wordMultiplicity (fullReadDilations w Y) (a+t) : ℝ) else 0) := by
        unfold residueAverage
        exact div_le_div_of_nonneg_right (sum_le_sum (fun a _ => readDeletionCostLe w Y hm.le ds hds L a t))
          (Nat.cast_nonneg _)
    _ ≤ readDeletionRate w Y := by
      simpa only [readDeletionRate,LambertDigits.Arithmetic.Model.PaperArray.deletionRate,← dilationEqPaper] using hfin

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual deletion losses are summed before normalization; their class mean is at most the offset count times the existing scalar rate. -/
theorem readDeletionMeanLe (w : ℕ → ℕ) (Y : ℝ)
    (hm : 0 < LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y))
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ dilation w Y → d ∣ modulus w Y)
    (ds T : Finset ℕ) (hds : ds ⊆ fullReadDilations w Y) (L : ℕ) :
    readDeletionMean w Y ds T L ≤ (T.card : ℝ)*readDeletionRate w Y := by
  unfold readDeletionMean residueAverage
  rw [sum_comm,Finset.sum_div]
  calc
    _ ≤ ∑ _t ∈ T, readDeletionRate w Y :=
      sum_le_sum (fun t _ => readDeletionOffsetMeanLe w Y hm hdQ ds hds L t)
    _ = _ := by simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the already proved scalar deletion rate vanishes at the exact active parameter through all real scales. -/
theorem readDeletionRateTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (readDeletionRate w) atTop (𝓝 0) := by
  have hindex : Tendsto (parameterIndex w) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp (activeScaleTendsto hdiv))
  exact LambertDigits.Arithmetic.Model.PaperArray.deletionRate_tendsto.comp hindex

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.readDeletionMeanLe
#print axioms LambertDigits.Additive.Active.readDeletionRateTendsto
