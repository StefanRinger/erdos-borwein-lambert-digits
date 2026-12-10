/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeBands

namespace LambertDigits.Correlation.Construction

open Finset Filter
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:mass (Lemma E.3), the prescribed harmonic masses with exact endpoints.
-/
theorem paperCenteredPrimeSupply_masses (hP : ModFiveThetaInput) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ i : ℕ,
      W ≤ primeHarmonicMass (paperCenteredPrimeSupply A W i) ∧
        primeHarmonicMass (paperCenteredPrimeSupply A W i) ≤ 2 * W := by
  obtain ⟨K, hK, herror⟩ := hP.band_error ∅
  refine ⟨max 1 (2 * (4 * K + 1) / W), le_max_left _ _, fun A hA i => ?_⟩
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  let a := primeSupplyEndpoint A W i
  have haA : A ≤ a := by
    simpa only [primeSupplyEndpoint_zero] using primeSupplyEndpoint_mono A W hA0 hW.le (Nat.zero_le i)
  have ha1 : 1 ≤ a := hA1.trans haA
  have hap : 0 < a := zero_lt_one.trans_le ha1
  have hab : a ≤ a * Real.exp (6 * W) := by
    have hh := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ 6 * W)) hap.le
    simpa only [mul_one] using hh
  have hb := herror true a (a * Real.exp (6 * W)) ha1 hab
  have he : Real.log (a * Real.exp (6 * W)) - Real.log a = 6 * W := by
    rw [Real.log_mul hap.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [he] at hb
  change |(∑ p ∈ modFivePrimeBand ∅ true (Real.exp a) (Real.exp (a * Real.exp (6 * W))),
    1 / (p : ℝ)) - (1 / 4 : ℝ) * (6 * W)| ≤ 4 * K / a at hb
  rw [← primeHarmonicMass_eq_sum] at hb
  have hc := paperModFivePrimeBand_mass_comparison ∅ true (Real.exp a)
    (Real.exp (a * Real.exp (6 * W))) (Real.exp_pos _) (Real.exp_le_exp.mpr hab)
  have hinv : 1 / Real.exp a ≤ 1 / a := one_div_le_one_div_of_le hap
    (by linarith [Real.add_one_le_exp a])
  have hsmall : 4 * K / a + 1 / a ≤ W / 2 := by
    rw [← add_div]
    apply (div_le_iff₀ hap).mpr
    have hbound := (div_le_iff₀ hW).mp (((le_max_right _ _).trans hA).trans haA)
    nlinarith
  have hbl := (abs_le.mp hb).1
  have hbu := (abs_le.mp hb).2
  have hcl := (abs_le.mp hc).1
  have hcu := (abs_le.mp hc).2
  change W ≤ primeHarmonicMass (paperModFivePrimeBand ∅ true
    (Real.exp a) (Real.exp (primeSupplyEndpoint A W (i + 1)))) ∧
      primeHarmonicMass (paperModFivePrimeBand ∅ true
        (Real.exp a) (Real.exp (primeSupplyEndpoint A W (i + 1)))) ≤ 2 * W
  rw [primeSupplyEndpoint_succ]
  change W ≤ primeHarmonicMass (paperModFivePrimeBand ∅ true
    (Real.exp a) (Real.exp (a * Real.exp (6 * W)))) ∧
      primeHarmonicMass (paperModFivePrimeBand ∅ true
        (Real.exp a) (Real.exp (a * Real.exp (6 * W)))) ≤ 2 * W
  constructor <;> linarith

/-- Paper: as:mass (Lemma E.3), the family of the `J` actual columns. -/
noncomputable def paperCenteredPrimeBands (A W : ℝ) (J : ℕ) (j : Fin J) : Finset ℕ :=
  paperCenteredPrimeSupply A W j.val

/-- Paper: as:mass (Lemma E.3), the actual centered-prime pool. -/
noncomputable def paperCenteredPrimePool (A W : ℝ) (J : ℕ) : Finset ℕ :=
  primeTuplePool (paperCenteredPrimeBands A W J)

/-- Paper: as:mass (Lemma E.3), primality of the actual finite columns. -/
theorem paperCenteredPrimeBands_prime (A W : ℝ) (J : ℕ)
    (j : Fin J) (p : ℕ) (hp : p ∈ paperCenteredPrimeBands A W J j) : p.Prime :=
  (paperCenteredPrimeSupply_mem.mp hp).1

/-- Paper: as:mass (Lemma E.3), disjointness of the actual finite columns. -/
theorem paperCenteredPrimeBands_disjoint (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (j l : Fin J) (hne : l ≠ j) :
    Disjoint (paperCenteredPrimeBands A W J j) (paperCenteredPrimeBands A W J l) :=
  paperCenteredPrimeSupply_disjoint A W hA hW (fun he => hne (Fin.ext he.symm))

/-- Paper: as:mass (Lemma E.3), each actual column lies in the actual pool. -/
theorem paperCenteredPrimeBand_subset_pool (A W : ℝ) (J : ℕ) (j : Fin J) :
    paperCenteredPrimeBands A W J j ⊆ paperCenteredPrimePool A W J :=
  fun _ hp => mem_primeTuplePool.mpr ⟨j, hp⟩

/-- Paper: as:mass (Lemma E.3), the full canonical collection of trace mass hypotheses. -/
theorem eventually_paperPrimePoolMasses (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let A := L ^ (199 / 200 : ℝ)
      1 ≤ J ∧
      (∀ j : Fin J, 1 ≤ primeHarmonicMass (paperCenteredPrimeBands A W J j) ∧
        primeHarmonicMass (paperCenteredPrimeBands A W J j) ≤ 2 * W ∧
        primeHarmonicMass (paperCenteredPrimeBands A W J j) ≤ L ^ (2 : ℕ)) ∧
      1 ≤ primeHarmonicMass (paperCenteredPrimePool A W J) ∧
      primeHarmonicMass (paperCenteredPrimePool A W J) ≤ Real.log L / 600 ∧
      primeHarmonicMass (paperCenteredPrimePool A W J) ≤ L ^ (2 : ℕ) ∧
      primeHarmonicMass (truncatedPaddingSupply L) ≤ L ^ (2 : ℕ) := by
  have hWp : 0 < W := zero_lt_one.trans_le hW
  obtain ⟨A₀, _, hmass⟩ := paperCenteredPrimeSupply_masses modFiveThetaInput W hWp
  have hlarge := (tendsto_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop A₀)
  filter_upwards [hlarge, eventually_primeSupplyCount_pos W hWp,
    modFiveThetaInput.eventually_padding_pool_mass ∅, eventually_ge_atTop (1 : ℝ)]
      with L hA₀ hJ hq hL
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 ≤ A := Real.rpow_nonneg hLp.le _
  have hm (j : Fin J) : W ≤ primeHarmonicMass (paperCenteredPrimeBands A W J j) ∧
      primeHarmonicMass (paperCenteredPrimeBands A W J j) ≤ 2 * W := hmass A hA₀ j.val
  have hpool : primeHarmonicMass (paperCenteredPrimePool A W J) =
      ∑ j : Fin J, primeHarmonicMass (paperCenteredPrimeBands A W J j) :=
    primeTuplePool_mass _ (paperCenteredPrimeBands_disjoint A W J hA hWp.le)
  have hlo : (J : ℝ) * W ≤ primeHarmonicMass (paperCenteredPrimePool A W J) := by
    rw [hpool]
    calc
      _ = ∑ _j : Fin J, W := by simp
      _ ≤ _ := sum_le_sum (fun j _ => (hm j).1)
  have hhi : primeHarmonicMass (paperCenteredPrimePool A W J) ≤ J * (2 * W) := by
    rw [hpool]
    calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => (hm j).2)
      _ = _ := by simp
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hpoolone : 1 ≤ primeHarmonicMass (paperCenteredPrimePool A W J) := by
    nlinarith
  have hpoollog : primeHarmonicMass (paperCenteredPrimePool A W J) ≤ Real.log L / 600 := by
    have hb := primeSupplyCount_mul_bound W L hWp hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hb
    nlinarith
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hLsq : L ≤ L ^ (2 : ℕ) := by nlinarith
  have hpoolpoly : primeHarmonicMass (paperCenteredPrimePool A W J) ≤ L ^ (2 : ℕ) := by
    exact hpoollog.trans ((by linarith [Real.log_nonneg hL] : Real.log L / 600 ≤ Real.log L).trans
      (hlog.trans hLsq))
  have hqtrunc : primeHarmonicMass (truncatedPaddingSupply L) ≤ Real.log L :=
    (primeHarmonicMass_mono sdiff_subset).trans hq
  refine ⟨hJ, ?_, hpoolone, hpoollog, hpoolpoly, hqtrunc.trans (hlog.trans hLsq)⟩
  intro j
  refine ⟨hW.trans (hm j).1, (hm j).2, ?_⟩
  exact (primeHarmonicMass_mono (paperCenteredPrimeBand_subset_pool A W J j)).trans hpoolpoly

#print axioms paperCenteredPrimeSupply_masses
#print axioms paperCenteredPrimeBands_prime
#print axioms paperCenteredPrimeBands_disjoint
#print axioms paperCenteredPrimeBand_subset_pool
#print axioms eventually_paperPrimePoolMasses

end LambertDigits.Correlation.Construction
