import LambertDigits.Additive.ResidueMassOne
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! # The constant-prime-value modulus is exactly c -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a
constant prime-value colour carries the full divergent prime reciprocal sum. -/
theorem constantPrimeColorNotSummable (w : ℕ → ℕ) (c : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p = c) :
    ¬ Summable (primeColorWeight w c) := by
  intro hs
  apply not_summable_one_div_on_primes
  apply hs.congr
  intro p
  by_cases hp : p.Prime
  · simp [primeColorWeight, Set.indicator, hp, hprime p hp, one_div]
  · simp [primeColorWeight, Set.indicator, hp]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), for
constant positive prime value the divergent colour set is the singleton c. -/
theorem constantPrimeColors (w : ℕ → ℕ) {c : ℕ} (hc : 1 ≤ c)
    (hprime : ∀ p : ℕ, p.Prime → w p = c) :
    divergentPrimeColors w c = {c} := by
  ext b
  simp only [divergentPrimeColors, mem_filter, mem_singleton]
  constructor
  · intro hb
    by_contra hbc
    have hzero : primeColorWeight w b = (fun _ : ℕ => (0 : ℝ)) := by
      funext p
      by_cases hp : p.Prime
      · simp [primeColorWeight, hp, hprime p hp, Ne.symm hbc]
      · simp [primeColorWeight, hp]
    exact hb.2 (by rw [hzero]; exact summable_zero)
  · intro hbc
    subst b
    exact ⟨mem_Icc.mpr ⟨hc, le_rfl⟩, constantPrimeColorNotSummable w c hprime⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
arithmetic phase modulus g is exactly c when every prime value is c. -/
theorem constantPrimeGcdEq (w : ℕ → ℕ) {c : ℕ} (hc : 1 ≤ c)
    (hprime : ∀ p : ℕ, p.Prime → w p = c) :
    activePrimeGcd w c = c := by
  simp [activePrimeGcd, constantPrimeColors w hc hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
constant prime value has no thin-prime phase error modulo c. -/
theorem constantPrimeResidueErrorZero (w : ℕ → ℕ) (c : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p = c) :
    primeResidueErrorWeight w c = (fun _ : ℕ => (0 : ℝ)) := by
  funext p
  by_cases hp : p.Prime
  · simp [primeResidueErrorWeight, hp, hprime p hp]
  · simp [primeResidueErrorWeight, hp]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
constant-prime-value case has its literal phase modulus and a probability
vector of actual source-image residue densities before any collision input. -/
theorem constantPrimeResidueDensities {w : ℕ → ℕ} (hw : additive w)
    {c : ℕ} (hc : 2 ≤ c) (hprime : ∀ p : ℕ, p.Prime → w p = c) :
    activePrimeGcd w c = c ∧
    (∀ b : ℕ, 0 ≤ shiftResidueDensity w c b ∧ shiftResidueDensity w c b ≤ 1 ∧
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun n => (n + w n) % c = b)) atTop
        (𝓝 (shiftResidueDensity w c b))) ∧
    (∑ b ∈ range c, shiftResidueDensity w c b) = 1 := by
  have hc0 : 0 < c := by omega
  have hs : Summable (primeResidueErrorWeight w c) := by
    rw [constantPrimeResidueErrorZero w c hprime]
    exact summable_zero
  refine ⟨constantPrimeGcdEq w (by omega) hprime, ?_, shiftResidueDensitiesSumOne hw hc0 hs⟩
  intro b
  have hb := shiftResidueDensityBounds hw hc0 hs b
  exact ⟨hb.1, hb.2, shiftResidueNaturalDensity hw hc0 hs b⟩

end LambertDigits.Additive

#print axioms LambertDigits.Additive.constantPrimeColorNotSummable
#print axioms LambertDigits.Additive.constantPrimeColors
#print axioms LambertDigits.Additive.constantPrimeGcdEq
#print axioms LambertDigits.Additive.constantPrimeResidueErrorZero
#print axioms LambertDigits.Additive.constantPrimeResidueDensities
