import LambertDigits.Foundations.Analytic.FreeDeletionSampling
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PositiveWeightComparison

/-! Positive tuple and padding weights with a free residue circuit. -/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, positive cost sampling with the
full free circuit budget and every integer origin.
-/
theorem freeDeletionPositiveWeightSampling :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (t r Ninput : ℕ) (p : Fin t → ℕ),
      (∀ i, 1 ≤ p i) → (t : ℝ) ≤ L ^ 2 → (r : ℝ) ≤ 100 * Real.log L →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (pindex : Fin t → Fin Ninput)
        (c : AC0Circuit Ninput), c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 4) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := residueCircuitInputs s coord test z
        positivePrimeTable p r (fun i => bits (pindex i)) * c.indicator bits
      |uniformAverage (fun x : Fin N => F (fun j => ((a + (x.val : ℤ) : ℤ) : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := freeDeletionWeightedSampling
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro m s _ hmexp hcop hs t r Ninput p hp ht hr coord test pindex c hc hsize a N hN
  let qindex : Fin 0 → Fin 0 → Fin Ninput := fun i => Fin.elim0 i
  let f : (Fin 0 → Finset (Fin 0)) → BooleanCube t → ℝ :=
    fun _ bits => positivePrimeTable p r bits
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hh := hb m s hmexp hcop hs 0 0 t Ninput 0
    (by simpa only [Nat.cast_zero] using (Real.exp_pos L).le)
    (by simpa only [Nat.cast_zero] using hlog)
    (by simp only [Nat.cast_zero]; linarith) ht coord test qindex pindex f c
    (fun b => positivePrimeTable_budget p hp r L hL ht hr b.2) hc hsize a N hN
  have he (z : ∀ j, ZMod (s j)) :
      (if (∀ i : Fin 0, (activeState (fun j => residueCircuitInputs s coord test z
          (qindex i j))).card ≤ 0) ∧ c.eval (residueCircuitInputs s coord test z) = true
        then f (fun i => activeState (fun j => residueCircuitInputs s coord test z (qindex i j)))
          (fun i => residueCircuitInputs s coord test z (pindex i)) else 0) =
      positivePrimeTable p r (fun i => residueCircuitInputs s coord test z (pindex i)) *
        c.indicator (residueCircuitInputs s coord test z) := by
    simp only [Fin.forall_fin_zero, true_and, f, AC0Circuit.indicator]
    split_ifs <;> simp
  dsimp only at hh ⊢
  simpa only [he] using hh

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.freeDeletionPositiveWeightSampling
