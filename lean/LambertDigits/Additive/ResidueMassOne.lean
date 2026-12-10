import LambertDigits.Additive.ResidueDensities

/-! # The residue densities form a probability vector -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each
actual shift-residue density lies in the probability interval. -/
theorem shiftResidueDensityBounds {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) (b : ℕ) :
    0 ≤ shiftResidueDensity w g b ∧ shiftResidueDensity w g b ≤ 1 := by
  have h := shiftResidueProportionTendsto hw hg hs b
  exact ⟨ge_of_tendsto h (Eventually.of_forall (fun N => (predicateProportionBounds _ N).1)),
    le_of_tendsto h (Eventually.of_forall (fun N => (predicateProportionBounds _ N).2))⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
finite residue classes partition every positive prefix exactly. -/
theorem shiftResidueProportionsSum (w : ℕ → ℕ) {g : ℕ} (hg : 0 < g)
    {N : ℕ} (hN : 0 < N) :
    (∑ b ∈ range g,
      LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => (n + w n) % g = b) N) = 1 := by
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  rw [← sum_div]
  have hnum : (∑ b ∈ range g,
      (((Ioc 0 N).filter (fun n => (n + w n) % g = b)).card : ℝ)) = N := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    have hsingle (n : ℕ) :
        (∑ b ∈ range g, if (n + w n) % g = b then (1 : ℝ) else 0) = 1 := by
      simp [eq_comm, Nat.mod_lt _ hg]
    simp_rw [hsingle]
    simp
  calc
    _ = (N : ℝ) / N := by
      convert congrArg (fun x : ℝ => x / (N : ℝ)) hnum using 1 <;> congr
      funext b
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
      ext n
      simp only [mem_filter]
    _ = 1 := div_self (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
actual residue densities sum to one. -/
theorem shiftResidueDensitiesSumOne {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) :
    (∑ b ∈ range g, shiftResidueDensity w g b) = 1 := by
  have hsum := tendsto_finsetSum (range g)
    (fun b _ => shiftResidueProportionTendsto hw hg hs b)
  have hone : Tendsto (fun N : ℕ => ∑ b ∈ range g,
      LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => (n + w n) % g = b) N)
      atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (shiftResidueProportionsSum w hg hN).symm
  exact tendsto_nhds_unique hsum hone

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
literal bounded-prime-value hypotheses produce the positive phase
modulus and all natural residue densities, with total mass one.
This head does not assert the later coloured Poisson or void laws. -/
theorem boundedPrimeResidueDensities {w : ℕ → ℕ} (hw : additive w)
    (C : ℕ) (_hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence {p : ℕ | p.Prime ∧ w p ≠ 0}) :
    0 < activePrimeGcd w C ∧ activePrimeGcd w C ≤ C ∧
    (∀ b : ℕ,
      0 ≤ shiftResidueDensity w (activePrimeGcd w C) b ∧
      shiftResidueDensity w (activePrimeGcd w C) b ≤ 1 ∧
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal
        (fun n => (n + w n) % activePrimeGcd w C = b)) atTop
        (𝓝 (shiftResidueDensity w (activePrimeGcd w C) b))) ∧
    (∑ b ∈ range (activePrimeGcd w C),
      shiftResidueDensity w (activePrimeGcd w C) b) = 1 := by
  have hg := activePrimeGcdPosLe w C hbound (activePrimeWeightNotSummable w hdiv)
  have hs : Summable (primeResidueErrorWeight w (activePrimeGcd w C)) :=
    exceptionalPrimeReciprocalsSummable w C hbound
  refine ⟨hg.1, hg.2, ?_, shiftResidueDensitiesSumOne hw hg.1 hs⟩
  intro b
  have hb := shiftResidueDensityBounds hw hg.1 hs b
  exact ⟨hb.1, hb.2, shiftResidueNaturalDensity hw hg.1 hs b⟩

end LambertDigits.Additive

#print axioms LambertDigits.Additive.shiftResidueDensityBounds
#print axioms LambertDigits.Additive.shiftResidueProportionsSum
#print axioms LambertDigits.Additive.shiftResidueDensitiesSumOne
#print axioms LambertDigits.Additive.boundedPrimeResidueDensities
