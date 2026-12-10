import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.TupleSliceSupport
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QualitativePrimeScale

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

/-- Paper: as:rough and as:centering, every
actual prime divisor is strictly above the roughness cutoff. This also
excludes primes exactly at the printed inclusive forbidden endpoint.
-/
theorem paperTupleSlicePrimeStrictLower {L W:ℝ} (hL:1<L) (hW:1≤W)
    (I:Finset (Fin (primeSupplyCount W L))) {z:ℕ}
    (hz:z∈primeTupleSlice
      (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)) I)
    {p:ℕ} (hp:p.Prime) (hpz:p∣z) :
    Real.exp (L^(99/100:ℝ))<(p:ℝ) := by
  obtain ⟨j,_,hj⟩ := prime_dvd_primeTupleSlice _ I
    (paperCenteredPrimeBands_prime _ W _) hz hp hpz
  have hb := paperCenteredPrimeSupply_bounds
    (Real.rpow_nonneg (zero_le_one.trans hL.le) _)
    (zero_le_one.trans hW) j.isLt
    (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL.le) hj
  have hy : Real.exp (L^(99/100:ℝ))<Real.exp (L^(199/200:ℝ)) := by
    apply Real.exp_lt_exp.mpr
    exact Real.rpow_lt_rpow_of_exponent_lt hL (by norm_num)
  exact hy.trans_le hb.1

/-- Paper: as:centering, every nonempty removed tuple
from the literal half-open prime columns has the actual H0 support,
the full exp(2L) upper bound, and the required strict roughness.
-/
theorem eventuallyPaperTupleSliceSupport (W : ℝ) (hW : 1≤W) :
    ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W J
      (∀j,(P j).Nonempty) ∧
      ∀I:Finset (Fin J), I.Nonempty → ∀z∈primeTupleSlice P I,
        Real.exp (L^(199/200:ℝ))≤(z:ℝ) ∧
        (z:ℝ)≤Real.exp (2*L) ∧
        HasNoPrimeFactorBelow (Real.exp (L^(99/100:ℝ))) z := by
  filter_upwards [eventually_paperPrimePoolMasses W hW,
    eventually_ge_atTop (2:ℝ)] with L hmass hL
  dsimp only
  let J := primeSupplyCount W L
  let A := L^(199/200:ℝ)
  let P := paperCenteredPrimeBands A W J
  have hLp : 0<L := by linarith
  have hA : 0<A := Real.rpow_pos_of_pos hLp _
  have hend : primeSupplyEndpoint A W J≤L :=
    primeSupplyScale_endpoint W L (by linarith) (by linarith)
  have hp : ∀j,∀p∈P j,p.Prime := paperCenteredPrimeBands_prime A W J
  have hb (j:Fin J) (p:ℕ) (hmem:p∈P j) :
      Real.exp A≤(p:ℝ) ∧ (p:ℝ)<Real.exp L :=
    paperCenteredPrimeSupply_bounds hA.le (by linarith) j.isLt hend hmem
  have hne (j:Fin J) : (P j).Nonempty := by
    by_contra hn
    have he : P j=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hm : 1≤primeHarmonicMass (P j) := (hmass.2.1 j).1
    rw [he] at hm
    norm_num [primeHarmonicMass] at hm
  refine ⟨hne,?_⟩
  intro I hI z hz
  have hy : Real.exp (L^(99/100:ℝ))<Real.exp A := by
    apply Real.exp_lt_exp.mpr
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  refine ⟨primeTupleSlice_lower P I hp (Real.exp A)
    (fun j p hmem => (hb j p hmem).1) hI hz,
    primeTupleSlice_le_full_bound P I hp hne _ (fun d hd => ?_) hz,?_⟩
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    exact (show ((∏j,(x j).val:ℕ):ℝ)≤(⌊Real.exp (2*L)⌋₊:ℝ) from
      by exact_mod_cast paperPrimeTupleUpper hA hW hend x).trans
        (Nat.floor_le (Real.exp_pos _).le)
  · intro p hprime hsmall hdiv
    obtain ⟨j,_,hj⟩ := prime_dvd_primeTupleSlice P I hp hz hprime hdiv
    exact (not_lt_of_ge (hy.le.trans (hb j p hj).1)) hsmall

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperTupleSlicePrimeStrictLower
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperTupleSliceSupport
