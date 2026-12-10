import LambertDigits.Additive.Laws
import LambertDigits.Additive.UniformAtoms

/-! # A common threshold for all additive representation multiplicities -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the positive-prefix
atom uses exactly its finite filtered count. -/
theorem naturalAtomFrequencyCount (a : ℕ → ℕ) (k : ℕ) (X : ℝ) :
    LambertDigits.Correlation.Natural.natFrequencyReal (fun m => a m = k) X =
      (((Icc 1 ⌊X⌋₊).filter (fun m => a m = k)).card : ℝ) / X := by
  unfold LambertDigits.Correlation.Natural.natFrequencyReal LambertDigits.Arithmetic.Model.prefixCount
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / X)
  ext m
  simp only [mem_filter]

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), empirical atom convergence
is uniform when the finite sample has size at most the scale plus one. -/
theorem empiricalAtomsUniform
    (S : ℝ → Finset ℕ) (H : ℕ → ℕ)
    (hsize : ∀ᶠ X in atTop, 0 < X ∧ ((S X).card : ℝ) ≤ X + 1)
    (p : ℕ → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp : HasSum p 1)
    (hpoint : ∀ k, Tendsto (fun X => (((S X).filter (fun m => H m = k)).card : ℝ) / X)
      atTop (𝓝 (p k))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ k,
      |(((S X).filter (fun m => H m = k)).card : ℝ) / X - p k| < ε := by
  apply uniformAtomsOfPointwise
    (fun X k => (((S X).filter (fun m => H m = k)).card : ℝ) / X)
    (fun X => 1 + X⁻¹) p hp0 hp
  · filter_upwards [hsize] with X hX
    intro k
    exact div_nonneg (Nat.cast_nonneg _) hX.1.le
  · filter_upwards [hsize] with X hX
    intro T
    rw [← sum_div]
    calc
      (∑ k ∈ T, (((S X).filter (fun m => H m = k)).card : ℝ)) / X ≤
          ((S X).card : ℝ) / X :=
        div_le_div_of_nonneg_right (finiteCountAtomMass (S X) T H) hX.1.le
      _ ≤ (X + 1) / X := div_le_div_of_nonneg_right hX.2 hX.1.le
      _ = 1 + X⁻¹ := by rw [add_div, div_self (ne_of_gt hX.1), one_div]
  · simpa only [add_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0)).const_add 1
  · exact hpoint
  · exact hε

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the natural-prefix atom
error has one eventual bound for every multiplicity simultaneously. -/
theorem additiveNaturalAtomsUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ k,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = k) X -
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
        (((Icc 1 ⌊X⌋₊).filter (fun m => H w m = k)).card : ℝ) / X)
        atTop (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
    intro k
    apply (additiveNaturalAtom hAS hw k).congr'
    filter_upwards [] with X
    exact naturalAtomFrequencyCount (H w) k X
  have hall := empiricalAtomsUniform (fun X => Icc 1 ⌊X⌋₊) (H w) hsize _ hp0
    poissonUnitMassHasSum hpoint ε hε
  filter_upwards [hall] with X hX
  intro k
  rw [naturalAtomFrequencyCount]
  exact hX k

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the dyadic atom error
has one eventual bound for every multiplicity simultaneously. -/
theorem additiveDyadicAtomsUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ k,
      |LambertDigits.Digits.Laws.realScaleMean (fun m => if H w m = k then 1 else 0) X -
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
        (((LambertDigits.Arithmetic.Model.sample X).filter (fun m => H w m = k)).card : ℝ) / X)
        atTop (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) := by
    intro k
    apply (additiveDyadicAtom hAS hw k).congr'
    filter_upwards [] with X
    simp only [LambertDigits.Digits.Laws.realScaleMean, LambertDigits.Arithmetic.Model.sample,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hall := empiricalAtomsUniform LambertDigits.Arithmetic.Model.sample (H w) hsize _ hp0
    poissonUnitMassHasSum hpoint ε hε
  filter_upwards [hall] with X hX
  intro k
  simpa only [LambertDigits.Digits.Laws.realScaleMean, LambertDigits.Arithmetic.Model.sample,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    using hX k

/-- Paper: thm:main-missing (Theorem B), one threshold independent of k
works for both the natural-prefix and dyadic count laws. -/
theorem additiveAtomsCommonThreshold (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε ∧
      |LambertDigits.Digits.Laws.realScaleMean (fun m => if H w m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε := by
  have h : ∀ᶠ X : ℝ in atTop, ∀ k : ℕ,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε ∧
      |LambertDigits.Digits.Laws.realScaleMean (fun m => if H w m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε := by
    filter_upwards [additiveNaturalAtomsUniform hAS hw ε hε,
      additiveDyadicAtomsUniform hAS hw ε hε] with X hnat hdyad
    exact fun k => ⟨hnat k, hdyad k⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h
  exact ⟨max 1 X₀, le_max_left _ _, fun X hX => hX₀ X ((le_max_right _ _).trans hX)⟩

end LambertDigits.Additive

#print axioms LambertDigits.Additive.empiricalAtomsUniform
#print axioms LambertDigits.Additive.naturalAtomFrequencyCount
#print axioms LambertDigits.Additive.additiveNaturalAtomsUniform
#print axioms LambertDigits.Additive.additiveDyadicAtomsUniform
#print axioms LambertDigits.Additive.additiveAtomsCommonThreshold
