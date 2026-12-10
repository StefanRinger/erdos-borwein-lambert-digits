import LambertDigits.Partial.QuadraticFieldPoissonModel

/-! # The exact Poisson rates of every quadratic ideal Lambert series

These are model statements and need no correlation or distance provider. -/

noncomputable section
open Filter LambertDigits.Partial
open scoped Classical NumberField Topology
universe u
namespace LambertDigits.Distribution
variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6), pi_u is the genuine
natural density of the actual unit mark U = g_K / 3^v_3(g_K).
-/
theorem quadraticUnitProportionTendsto (hdegree : Module.finrank ℚ K = 2)
    (u : ℤ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n =>
      (ordCompl[3] (LambertDigits.Applications.Classical.idealDivisorCount K n) : ℤ) = u))
      atTop (𝓝 (quadraticUnitDensity K u)) :=
  LambertDigits.Partial.quadraticUnitProportionTendsto K hdegree u

/-- Paper: cor:galois-ternary (Corollary G.6), every original Poisson
coordinate has the printed mean pi_u / r for positive marks coprime to
three, and all auxiliary coordinates have rate zero.
-/
theorem quadraticPoissonRateExact (hdegree : Module.finrank ℚ K = 2)
    (r ψ j : ℕ) (ρ : Fin r) (u : ℤ) :
    (quadraticIdealData K hdegree).rate r ψ (j, ρ, u) =
      if 0 < u ∧ Nat.Coprime u.natAbs 3 then
        Real.toNNReal (quadraticUnitDensity K u / (r : ℝ)) else 0 :=
  LambertDigits.Partial.quadraticPoissonRateExact K hdegree r ψ j ρ u

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.quadraticUnitProportionTendsto
#print axioms LambertDigits.Distribution.quadraticPoissonRateExact
