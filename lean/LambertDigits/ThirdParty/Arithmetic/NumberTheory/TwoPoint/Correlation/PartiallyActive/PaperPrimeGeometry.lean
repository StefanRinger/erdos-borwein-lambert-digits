/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeMass
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeBlockDimension

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:mass (Lemma E.3), numerical support of the columns.
-/
theorem paperCenteredPrimeSupply_bounds {A W L : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W)
    {J i p : ℕ} (hi : i < J) (hend : primeSupplyEndpoint A W J ≤ L)
    (hp : p ∈ paperCenteredPrimeSupply A W i) :
    Real.exp A ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp L := by
  have hh := paperCenteredPrimeSupply_mem.mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hh.1.pos
  have hlo : A ≤ Real.log p := by
    have hm := primeSupplyEndpoint_mono A W hA hW (Nat.zero_le i)
    rw [primeSupplyEndpoint_zero] at hm
    exact hm.trans hh.2.2.1
  have hhi : Real.log p < L := hh.2.2.2.trans_le
    ((primeSupplyEndpoint_mono A W hA hW (Nat.succ_le_of_lt hi)).trans hend)
  exact ⟨by simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hlo,
    by simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hhi⟩

/-- Paper: as:mass (Lemma E.3), numerical support of the actual pool. -/
theorem paperCenteredPrimePool_bounds (A W L : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hend : primeSupplyEndpoint A W J ≤ L)
    {p : ℕ} (hp : p ∈ paperCenteredPrimePool A W J) :
    Real.exp A ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp L := by
  obtain ⟨j, hj⟩ := mem_primeTuplePool.mp hp
  exact paperCenteredPrimeSupply_bounds hA hW j.isLt hend hj

/-- Paper: as:mass (Lemma E.3), literal one-prime-per-column products. -/
theorem paperPrimeTupleLogBound {A W L : ℝ} {J : ℕ}
    (hA : 0 < A) (hW : 1 ≤ W) (hend : primeSupplyEndpoint A W J ≤ L)
    (x : (j : Fin J) → paperCenteredPrimeBands A W J j) :
    Real.log ((∏ j, (x j).val : ℕ) : ℝ) < 2 * L := by
  have hlog : Real.log ((∏ j, (x j).val : ℕ) : ℝ) = ∑ j, Real.log ((x j).val : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro j _
    exact_mod_cast (paperCenteredPrimeBands_prime A W J j _ (x j).property).ne_zero
  rw [hlog]
  calc
    _ ≤ ∑ j : Fin J, primeSupplyEndpoint A W (j.val + 1) :=
      sum_le_sum (fun j _ => (paperCenteredPrimeSupply_mem.mp (x j).property).2.2.2.le)
    _ = ∑ j ∈ range J, primeSupplyEndpoint A W (j + 1) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => primeSupplyEndpoint A W (j + 1)) J
    _ < 2 * primeSupplyEndpoint A W J := primeSupplyEndpoint_sum_lt A W hA hW J
    _ ≤ 2 * L := by linarith

/-- Paper: as:graph (Lemma E.9), the actual tuple-size budget. -/
theorem paperPrimeTupleUpper {A W L : ℝ} {J : ℕ}
    (hA : 0 < A) (hW : 1 ≤ W) (hend : primeSupplyEndpoint A W J ≤ L)
    (x : (j : Fin J) → paperCenteredPrimeBands A W J j) :
    (∏ j, (x j).val) ≤ ⌊Real.exp (2 * L)⌋₊ := by
  have hp : (0 : ℝ) < (∏ j, (x j).val : ℕ) := by
    exact_mod_cast prod_pos (fun j _ => (paperCenteredPrimeBands_prime A W J j _ (x j).property).pos)
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr (paperPrimeTupleLogBound hA hW hend x).le

/-- Paper: as:graph (Lemma E.9), the complementary product budget in every column. -/
theorem paperPrimeTupleComplementUpper {A W L : ℝ} {J : ℕ}
    (hA : 0 < A) (hW : 1 ≤ W) (hend : primeSupplyEndpoint A W J ≤ L)
    (x : (j : Fin J) → paperCenteredPrimeBands A W J j) (j : Fin J) :
    (∏ i ∈ univ.erase j, (x i).val) ≤ ⌊Real.exp (2 * L)⌋₊ := by
  apply le_trans _ (paperPrimeTupleUpper hA hW hend x)
  exact Nat.le_of_dvd (prod_pos (fun i _ =>
    (paperCenteredPrimeBands_prime A W J i _ (x i).property).pos))
    (prod_dvd_prod_of_subset (univ.erase j) univ (fun i => (x i).val) (erase_subset _ _))

/-- Paper: as:graph (Lemma E.9), uniform shift exclusion for the exact columns. -/
theorem paperPrimeCanonicalExclusion (h : ℕ) (W L : ℝ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)) :
    ∀ p ∈ paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L), ¬p ∣ h := by
  intro p hp hph
  have hple : (p : ℝ) ≤ h := by exact_mod_cast Nat.le_of_dvd hh hph
  have hpa := (paperCenteredPrimePool_bounds _ W L _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
    (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL) hp).1
  have hshiftA : (h : ℝ) ≤ L ^ (199 / 200 : ℝ) := hshift.trans
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 / 100 : ℝ) ≤ 199 / 200))
  linarith [Real.add_one_le_exp (L ^ (199 / 200 : ℝ))]

/-- Paper: as:graph (Lemma E.9), the actual block and tuple copies fit the trace dimension budget. -/
theorem paperPrimeBlockDimension (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    let J := primeSupplyCount W L
    let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
    (Fintype.card (((j : Fin J) → P j) × Fin ⌈Real.exp (103 * L)⌉₊) : ℝ) ≤
      Real.exp (106 * L) := by
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := paperCenteredPrimeBands A W J
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hend : primeSupplyEndpoint A W J ≤ L :=
    primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL
  have hd : Fintype.card ((j : Fin J) → P j) ≤ ⌊Real.exp (2 * L)⌋₊ :=
    primeTuple_card_le P (paperCenteredPrimeBands_prime A W J)
      (paperCenteredPrimeBands_disjoint A W J hA.le (zero_le_one.trans hW)) _
      (paperPrimeTupleUpper hA hW hend)
  have hd' : (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ Real.exp (2 * L) :=
    (show (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by exact_mod_cast hd).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have hm : (⌈Real.exp (103 * L)⌉₊ : ℝ) ≤ 2 * Real.exp (103 * L) := by
    have he := Real.one_le_exp (show 0 ≤ 103 * L by linarith)
    have hc := (Nat.ceil_lt_add_one (Real.exp_pos (103 * L)).le).le
    linarith
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  calc
    _ ≤ Real.exp (2 * L) * (2 * Real.exp (103 * L)) :=
      mul_le_mul hd' hm (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = 2 * (Real.exp (2 * L) * Real.exp (103 * L)) := by ring
    _ = 2 * Real.exp (105 * L) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp L * Real.exp (105 * L) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp L]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

#print axioms paperCenteredPrimeSupply_bounds
#print axioms paperCenteredPrimePool_bounds
#print axioms paperPrimeTupleLogBound
#print axioms paperPrimeTupleUpper
#print axioms paperPrimeTupleComplementUpper
#print axioms paperPrimeCanonicalExclusion
#print axioms paperPrimeBlockDimension

end LambertDigits.Correlation.Construction
