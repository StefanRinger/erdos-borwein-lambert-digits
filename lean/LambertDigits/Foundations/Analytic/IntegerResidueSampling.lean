import LambertDigits.Foundations.Analytic.FiniteSamplingAdapters
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.EventualResidueComparison
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Circuits.BravermanDepth22Theorem

/-! Circuit comparison at every integer origin, with one common threshold.
Literal finite sampling ( as:sampling, Lemma).
-/

noncomputable section
open Filter Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic

/-- Paper: as:sampling, the existing closed circuit
comparison at every integer origin, also including an empty modulus
family. The threshold precedes all circuits, moduli, and origins.
-/
theorem literalIntegerResidueComparison :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n),
      c.depth ≤ 20 → (c.size : ℝ) ≤ Real.exp (L ^ 6) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N =>
          eventIndicator (residueCircuitEvent s coord test c)
            (fun i => ((a + (x.val : ℤ) : ℤ) : ZMod (s i)))) -
        uniformAverage (eventIndicator (residueCircuitEvent s coord test c))| ≤
          Real.exp (-(L ^ 10)) := by
  obtain ⟨A, hA, hbound⟩ := bravermanDepth22Input.eventually_residue_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbound] with L hbound
  intro m s _ hmexp hcop hs n coord test c hc hsize a N hN
  by_cases hm : 0 < m
  · obtain ⟨b, hb⟩ := existsNaturalResidueOrigin s a
    have hh := hbound m s hm hmexp hcop hs n coord test c hc hsize b N hN
    simpa only [Nat.cast_add, Int.cast_add, Int.cast_natCast, hb] using hh
  · have hmzero : m = 0 := by omega
    subst m
    have hNpos : 0 < N := by
      exact_mod_cast (Real.exp_pos _).trans_le hN
    letI : NeZero N := ⟨hNpos.ne'⟩
    let E := eventIndicator (residueCircuitEvent s coord test c)
    have hconst (r : ∀ i : Fin 0, ZMod (s i)) :
        E r = E (fun i => Fin.elim0 i) := by
      apply congrArg E
      funext i
      exact Fin.elim0 i
    have havg : uniformAverage E = E (fun i => Fin.elim0 i) := by
      calc
        _ = uniformAverage (fun _ : (∀ i : Fin 0, ZMod (s i)) =>
            E (fun i => Fin.elim0 i)) := congrArg uniformAverage (funext hconst)
        _ = _ := uniformAverage_const _
    change |uniformAverage (fun x : Fin N => E
      (fun i => ((a + (x.val : ℤ) : ℤ) : ZMod (s i)))) - uniformAverage E| ≤ _
    simp only [hconst, havg, uniformAverage_const, sub_self, abs_zero]
    exact (Real.exp_pos _).le

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.literalIntegerResidueComparison
