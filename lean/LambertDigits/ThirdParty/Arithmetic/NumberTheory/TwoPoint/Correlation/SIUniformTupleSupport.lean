/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.UniformMass
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.CanonicalTupleSlices
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QualitativePrimeScale

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

theorem eventually_uniform_tuple_support (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let E := sievePrimesUpTo L
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      (∀ j, (P j).Nonempty) ∧
      (∀ j, ∀ p ∈ P j, L < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L) ∧
      (∀ I : Finset (Fin J), I.Nonempty → ∀ z ∈ primeTupleSlice P I,
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
        (z : ℝ) ≤ Real.exp (2 * L) ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z) := by
  filter_upwards [eventually_uniform_actual_prime_supplies W hW,
    eventually_centered_supply_above_cutoff, eventually_ge_atTop (2 : ℝ)]
      with L hs hcut hL
  dsimp only
  let E := sievePrimesUpTo L
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := centeredPrimeBands E A W J
  have hLp : 0 < L := by linarith
  have hA : 0 < A := Real.rpow_pos_of_pos hLp _
  have hend := primeSupplyScale_endpoint W L (by linarith) (by linarith)
  have hp : ∀ j, ∀ p ∈ P j, p.Prime := centeredPrimeBands_prime E A W J
  have hb (j : Fin J) (p : ℕ) (hp : p ∈ P j) :
      Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L :=
    centeredPrimeSupply_global_bounds hA.le (by linarith) j.isLt hend hp
  have hne (j : Fin J) : (P j).Nonempty := by
    simpa only [P, E, A, centeredPrimeBands] using (hs.2.2 j.val).1
  refine ⟨hne, ?_, ?_⟩
  · intro j p hp
    exact ⟨hcut.2.trans_lt (hb j p hp).1, (hb j p hp).2⟩
  · intro I hI z hz
    have hy : Real.exp (L ^ (99 / 100 : ℝ)) < Real.exp A := by
      apply Real.exp_lt_exp.mpr
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    refine ⟨primeTupleSlice_lower P I hp (Real.exp A)
      (fun j p hp => (hb j p hp).1.le) hI hz,
      primeTupleSlice_le_full_bound P I hp hne _ (fun d hd => ?_) hz, ?_⟩
    · exact (show (d : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by
        exact_mod_cast centeredPrimeTuple_upper E A W L J hA hW hend hd).trans
          (Nat.floor_le (Real.exp_pos _).le)
    · intro p hprime hsmall hdiv
      obtain ⟨j, _, hj⟩ := prime_dvd_primeTupleSlice P I hp hz hprime hdiv
      exact (not_lt_of_ge (hy.le.trans (hb j p hj).1.le)) hsmall

end LambertDigits.Correlation.Construction
