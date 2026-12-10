import LambertDigits.Additive.PowerLaws
import LambertDigits.Additive.UniformLaws

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the natural-prefix atom
error has one eventual bound for every multiplicity simultaneously. -/
theorem powerNaturalAtomsUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ k,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H (powerOmegaShift alpha) m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε := by
  have hsize : ∀ᶠ X : ℝ in atTop,
      0 < X ∧ (((Icc 1 ⌊X⌋₊).card : ℕ) : ℝ) ≤ X + 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    refine ⟨hX, ?_⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      (show (⌊X⌋₊ : ℝ) ≤ X + 1 from (Nat.floor_le hX.le).trans (by linarith))
  have hp0 : ∀ k : ℕ, 0 ≤ Real.exp (-1) / (Nat.factorial k : ℝ) :=
    fun _ => by positivity
  have hpoint : ∀ k : ℕ,
      Tendsto (fun X : ℝ =>
        (((Icc 1 ⌊X⌋₊).filter (fun m => H (powerOmegaShift alpha) m = k)).card : ℝ) / X)
        atTop (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
    intro k
    apply (powerNaturalAtom hAS ha ha3 k).congr'
    filter_upwards [] with X
    exact naturalAtomFrequencyCount (H (powerOmegaShift alpha)) k X
  have hall := empiricalAtomsUniform (fun X => Icc 1 ⌊X⌋₊) (H (powerOmegaShift alpha)) hsize _ hp0
    poissonUnitMassHasSum hpoint ε hε
  filter_upwards [hall] with X hX
  intro k
  rw [naturalAtomFrequencyCount]
  exact hX k

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the dyadic atom error
has one eventual bound for every multiplicity simultaneously. -/
theorem powerDyadicAtomsUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ k,
      |LambertDigits.Digits.Laws.realScaleMean (fun m => if H (powerOmegaShift alpha) m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε := by
  have hsize : ∀ᶠ X : ℝ in atTop,
      0 < X ∧ ((LambertDigits.Arithmetic.Model.sample X).card : ℝ) ≤ X + 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    refine ⟨hX, ?_⟩
    have h := (abs_lt.mp (LambertDigits.Arithmetic.Model.sample_card_error hX.le)).2
    linarith
  have hp0 : ∀ k : ℕ, 0 ≤ Real.exp (-1) / (Nat.factorial k : ℝ) :=
    fun _ => by positivity
  have hpoint : ∀ k : ℕ,
      Tendsto (fun X : ℝ =>
        (((LambertDigits.Arithmetic.Model.sample X).filter (fun m => H (powerOmegaShift alpha) m = k)).card : ℝ) / X)
        atTop (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
    intro k
    apply (powerDyadicAtom hAS ha ha3 k).congr'
    filter_upwards [] with X
    simp only [LambertDigits.Digits.Laws.realScaleMean, LambertDigits.Arithmetic.Model.sample,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hall := empiricalAtomsUniform LambertDigits.Arithmetic.Model.sample (H (powerOmegaShift alpha)) hsize _ hp0
    poissonUnitMassHasSum hpoint ε hε
  filter_upwards [hall] with X hX
  intro k
  simpa only [LambertDigits.Digits.Laws.realScaleMean, LambertDigits.Arithmetic.Model.sample,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    using hX k

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), one threshold independent of k
works for both the natural-prefix and dyadic count laws. -/
theorem powerAtomsCommonThreshold (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H (powerOmegaShift alpha) m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε ∧
      |LambertDigits.Digits.Laws.realScaleMean (fun m => if H (powerOmegaShift alpha) m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε := by
  have h : ∀ᶠ X : ℝ in atTop, ∀ k : ℕ,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H (powerOmegaShift alpha) m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε ∧
      |LambertDigits.Digits.Laws.realScaleMean (fun m => if H (powerOmegaShift alpha) m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε := by
    filter_upwards [powerNaturalAtomsUniform hAS ha ha3 ε hε,
      powerDyadicAtomsUniform hAS ha ha3 ε hε] with X hnat hdyad
    exact fun k => ⟨hnat k, hdyad k⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h
  exact ⟨max 1 X₀, le_max_left _ _, fun X hX => hX₀ X ((le_max_right _ _).trans hX)⟩

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerNaturalAtomsUniform
#print axioms LambertDigits.Additive.powerDyadicAtomsUniform
#print axioms LambertDigits.Additive.powerAtomsCommonThreshold
