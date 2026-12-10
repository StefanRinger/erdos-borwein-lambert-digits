

import LambertDigits.Applications.Classical.AbelMertens
import LambertDigits.Resonance.ZeroBlocks.Coefficients
import Mathlib.Topology.Algebra.Order.Field

noncomputable section
open Finset Filter LambertDigits.Applications.Classical
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Applications.Extensions

/-- The already proved uniform Abel/prime-prefix comparison is reversible
at x=exp(1/(s-1)). This introduces no analytic input for the selected primes. -/
theorem primeAbelBoundOfActiveMertens (P : Set ℕ) (κ : ℝ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ) : LambertDigits.Applications.Classical.PrimeAbelBound P κ := by
  obtain ⟨C₀, X, hC₀, hX, hcompare⟩ := LambertDigits.Applications.Classical.exists_uniform_primeAbel_comparison
  obtain ⟨C₁, hC₁, hM⟩ := hM
  have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1)).sub_const 1
      simpa only [id_eq, sub_self] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s - 1
      exact sub_pos.mpr (Set.mem_Ioi.mp hs)
  have hx : Tendsto (fun s : ℝ => Real.exp (1 / (s - 1))) (𝓝[>] 1) atTop := by
    have hi := tendsto_inv_nhdsGT_zero.comp hsub
    simpa only [Function.comp_def, one_div] using Real.tendsto_exp_atTop.comp hi
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, ?_⟩
  filter_upwards [hx.eventually_ge_atTop X, hx.eventually hM, self_mem_nhdsWithin]
    with s hsX hsM hs
  have heval : 1 + 1 / Real.log (Real.exp (1 / (s - 1))) = s := by
    rw [Real.log_exp, one_div_one_div]
    ring
  have hcomp := hcompare P (Real.exp (1 / (s - 1))) hsX
  rw [heval] at hcomp
  rw [Real.log_exp] at hsM
  have ht := abs_sub_le (LambertDigits.Applications.Classical.selectedPrimeDirichletSum P s)
    (LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P (Real.exp (1 / (s - 1))))
    (κ * Real.log (1 / (s - 1)))
  rw [abs_sub_comm] at hcomp
  linarith

/-- Paper: prime:mertens (Equation (the corresponding statement)), the full prime Abel law
needed for the subtraction, obtained from the existing Mertens theorem.
-/
theorem allPrimesAbelBound :
    LambertDigits.Applications.Classical.PrimeAbelBound {p : ℕ | p.Prime} 1 :=
  primeAbelBoundOfActiveMertens _ _ LambertDigits.Resonance.ZeroBlocks.activeMertens_all_primes

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.primeAbelBoundOfActiveMertens
#print axioms LambertDigits.Applications.Extensions.allPrimesAbelBound
