import LambertDigits.Foundations.Analytic.FreeDeletionCircuitBudget
import LambertDigits.Foundations.Analytic.IntegerResidueSampling

/-! # Exact-state sampling with a free residue deletion circuit

This keeps the original joint state expansion and its full signed
coefficient mass. Only the residual circuit allowance is enlarged to
exp(L^4), as required after adjoining divisor tests to the printed
free exp(L^3) deletion circuit. Every origin is an arbitrary integer.
-/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, bounded state costs with an
arbitrary surviving residue circuit transfer at every integer origin.
The circuit remains free; no prohibited-word event is substituted.
-/
theorem freeDeletionWeightedSampling :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n t Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L → (t : ℝ) ≤ L ^ 2 →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (qindex : Fin R → Fin n → Fin Ninput) (pindex : Fin t → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ)
        (c : AC0Circuit Ninput),
      (∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 4) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := residueCircuitInputs s coord test z
        if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |uniformAverage (fun x : Fin N => F
          (fun j => ((a + (x.val : ℤ) : ℤ) : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hevent⟩ := literalIntegerResidueComparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hevent, eventually_scalar_error 1 (by norm_num),
    eventually_ge_atTop (4800 : ℝ)] with L hevent herror hL
  intro m s _ hmexp hcop hs R n t Ninput M hn hM hR ht
    coord test qindex pindex f c hf hc hsize a N hN
  let circuits := fun b : (Fin R → boundedActiveStates n M) × BooleanCube t =>
    weightedStateCircuit qindex pindex (fun r => (b.1 r).val) b.2 c
  let coeff := fun b : (Fin R → boundedActiveStates n M) × BooleanCube t =>
    f (fun r => (b.1 r).val) b.2
  have hcompare := scalar_average_comparison_uniform
    (fun b (x : Fin N) => eventIndicator (residueCircuitEvent s coord test (circuits b))
      (fun j => ((a + (x.val : ℤ) : ℤ) : ZMod (s j))))
    (fun b r => eventIndicator (residueCircuitEvent s coord test (circuits b)) r)
    coeff (Real.exp (-(L ^ 10)))
    (fun b => hevent m s hmexp hcop hs Ninput coord test (circuits b)
      (weightedStateCircuit_depth qindex pindex _ _ c hc)
      (freeDeletionStateCircuitSize L qindex pindex _ _ c (by linarith) hn hR ht hsize)
      a N hN)
  have hmass : (∑ b, |coeff b|) ≤ Real.exp (L ^ 5) :=
    weightedWord_coefficient_budget L f hL hn hM hR ht hf
  have hfinal := hcompare.trans
    ((mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le).trans
      (by simpa only [one_mul] using herror))
  have hexpand (z : ∀ j, ZMod (s j)) :
      (if (∀ r, (activeState (fun i => residueCircuitInputs s coord test z (qindex r i))).card ≤ M) ∧
          c.eval (residueCircuitInputs s coord test z) = true
        then f (fun r => activeState (fun i => residueCircuitInputs s coord test z (qindex r i)))
          (fun i => residueCircuitInputs s coord test z (pindex i)) else 0) =
      ∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t, coeff b *
        eventIndicator (residueCircuitEvent s coord test (circuits b)) z :=
    weightedWord_scalar_expansion M qindex pindex f c (residueCircuitInputs s coord test z)
  dsimp only
  simpa only [← hexpand] using hfinal

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.freeDeletionWeightedSampling
