import LambertDigits.Pairs.Arithmetic.CountingWindowWeak
import LambertDigits.Pairs.Arithmetic.CountingVectorSelection

/-! # Literal coordinate restrictions of joint counting laws -/
noncomputable section
open Finset Filter LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology NNReal
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem selectedCountPhaseMean {k n : ℕ} (q ψ : ℕ)
    (a : ℕ → Fin n → ℕ) (e : Fin k ↪ Fin n) (θ : Fin k → ℝ) :
    countPhaseMean q ψ (fun m j => a m (e j)) θ =
      countPhaseMean q ψ a (Function.extend e θ (fun _ => 0)) := by
  funext Y
  unfold countPhaseMean
  simp only [selectedVectorTest]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem selectedCountPhaseCharacteristic {k n q : ℕ}
    (ψ : Fin q) (a : ℕ → Fin n → ℕ) (μ : Fin n → ℝ≥0)
    (e : Fin k ↪ Fin n) {l : Filter ℝ}
    (hchar : ∀ θ : Fin n → ℝ, Tendsto (countPhaseMean q ψ.val a θ) l
      (𝓝 (poissonVectorCF μ θ))) (θ : Fin k → ℝ) :
    Tendsto (countPhaseMean q ψ.val (fun m j => a m (e j)) θ) l
      (𝓝 (poissonVectorCF (fun j => μ (e j)) θ)) := by
  have hh := hchar (Function.extend e θ (fun _ => 0))
  rw [selectedPoissonCF] at hh
  rwa [selectedCountPhaseMean]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
Every literal injective selection of coordinates has its original
uniform sampling law and the corresponding independent Poisson limit. -/
theorem selectedUniformPhaseCountsWeak {k n q : ℕ} (hq : 0 < q)
    (ψ : Fin q) (a : ℕ → Fin n → ℕ) (μ : Fin n → ℝ≥0)
    (e : Fin k ↪ Fin n) {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hchar : ∀ θ : Fin n → ℝ, Tendsto (countPhaseMean q ψ.val a θ) l
      (𝓝 (poissonVectorCF μ θ))) :
    Tendsto (fun Y => uniformCountLaw (LambertDigits.Binary.phasePositions q ψ.val Y)
      (fun m j => a m (e j))) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun j => μ (e j)))) :=
  uniformPhaseCountsWeak hq ψ _ _ hl (selectedCountPhaseCharacteristic ψ a μ e hchar)

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.Pairs.Arithmetic.selectedUniformPhaseCountsWeak
