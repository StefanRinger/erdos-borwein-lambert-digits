import LambertDigits.Partial.GaussianModel

/-! # The actual original Gaussian unit density

This fixes the arithmetic quantity which the Euler product must evaluate.
The real number is not merely a formal liminf: the original positive-prefix
proportions converge to it by the existing local-type density theorem.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6) and eq:gaussian-unit-mass
(Equation (9.8)), the density of the actual positive Gaussian unit mark u.
-/
def gaussianUnitDensity (u : ℕ) : ℝ := gaussianData.markDensity 1 (u : ℤ) 0

/-- Paper: cor:galois-ternary (Corollary G.6), exact equality of
the actual ordCompl[3] positive-prefix proportion and the original marked
proportion. The irrelevant value at source zero never enters either count.
-/
theorem gaussianUnitProportion (u N : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => ordCompl[3] (idealDivisorCount GaussianNumberField n) = u) N =
    LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => gaussianData.unitMark n = (u : ℤ) ∧
      ((gaussianData.exponent n : ℤ) - (1 : ℤ) * n) % 1 = (0 : ℤ) % 1) N := by
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  congr 2
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]
  by_cases hn : n ∈ Ioc 0 N
  · simp only [hn, true_and]
    rw [gaussianDataUnitMark (mem_Ioc.mp hn).1]
    simp only [Int.emod_one, and_true]
    norm_cast
  · simp only [hn, false_and]

/-- Paper: cor:galois-ternary (Corollary G.6) and eq:gaussian-unit-mass
(Equation (9.8)), the original Gaussian unit density is an actual natural
density of the literal coefficient after removing all factors of three.
-/
theorem gaussianUnitDensityNatural (u : ℕ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => ordCompl[3] (idealDivisorCount GaussianNumberField n) = u))
      atTop (𝓝 (gaussianUnitDensity u)) := by
  have h := gaussianData.markProportion_tendsto 1 (u : ℤ) 0
  exact h.congr' (Eventually.of_forall (fun N => (gaussianUnitProportion u N).symm))

end LambertDigits.Partial
