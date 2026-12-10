import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandDegrees

/-! # The geometric prime-band partition

Lemma partitions a finite prime set at cutoffs `y^(2⁻ʲ)` until the cutoff is
at most four. The exponential definition below avoids repeated square roots and
makes the finite degree budget transparent. No progression parameter occurs.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The cutoff `y^(2⁻ʲ)` in the geometric bands of Lemma.
-/
noncomputable def bandHeight (y : ℝ) (j : ℕ) : ℝ :=
  Real.exp (Real.log y / (2 : ℝ) ^ j)

/-- The initial band cutoff is `y`.
-/
theorem bandHeight_zero {y : ℝ} (hy : 0 < y) : bandHeight y 0 = y := by
  simp [bandHeight, Real.exp_log hy]

/-- Every geometric cutoff is positive.
-/
theorem bandHeight_pos (y : ℝ) (j : ℕ) : 0 < bandHeight y j := Real.exp_pos _

/-- Geometric cutoffs stay at least one when their initial cutoff does.
-/
theorem one_le_bandHeight {y : ℝ} (hy : 1 ≤ y) (j : ℕ) : 1 ≤ bandHeight y j := by
  exact Real.one_le_exp_iff.mpr (div_nonneg (Real.log_nonneg hy) (by positivity))

/-- Geometric cutoffs decrease with the band index.
-/
theorem bandHeight_antitone {y : ℝ} (hy : 1 ≤ y) : Antitone (bandHeight y) := by
  intro i j hij
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_left (Real.log_nonneg hy) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)

/-- Squaring the next cutoff gives the current cutoff.
-/
theorem bandHeight_succ_sq (y : ℝ) (j : ℕ) : (bandHeight y (j + 1)) ^ 2 = bandHeight y j := by
  change (Real.exp (Real.log y / (2 : ℝ) ^ (j + 1))) ^ (2 : ℕ) =
    Real.exp (Real.log y / (2 : ℝ) ^ j)
  rw [pow_two, ← Real.exp_add, pow_succ]
  congr 1
  field_simp
  ring

/-- The geometric cutoffs converge to one, ensuring finitely many bands in Lemma.
-/
theorem tendsto_bandHeight (y : ℝ) : Tendsto (bandHeight y) atTop (𝓝 1) := by
  change Tendsto (fun j : ℕ => Real.exp (Real.log y / (2 : ℝ) ^ j)) atTop (𝓝 1)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul
      (Real.log y)
  simpa only [mul_zero, Real.exp_zero, Function.comp_def, div_eq_mul_inv, inv_pow] using
    Real.continuous_exp.continuousAt.tendsto.comp h

/-- A terminal geometric cutoff at most four always exists.
-/
theorem exists_bandHeight_le_four (y : ℝ) : ∃ j, bandHeight y j ≤ 4 := by
  have h : ∀ᶠ j in atTop, bandHeight y j < 4 :=
    (tendsto_order.mp (tendsto_bandHeight y)).2 4 (by norm_num)
  obtain ⟨j, hj⟩ := h.exists
  exact ⟨j, hj.le⟩

/-- The first index whose geometric cutoff is at most four.
-/
noncomputable def bandStop (y : ℝ) : ℕ := Nat.find (exists_bandHeight_le_four y)

/-- The terminal cutoff is at most four.
-/
theorem bandHeight_stop_le_four (y : ℝ) : bandHeight y (bandStop y) ≤ 4 :=
  Nat.find_spec (exists_bandHeight_le_four y)

/-- Every cutoff before the terminal band is strictly above four.
-/
theorem four_lt_bandHeight {y : ℝ} {j : ℕ} (hj : j < bandStop y) : 4 < bandHeight y j :=
  lt_of_not_ge (Nat.find_min (exists_bandHeight_le_four y) hj)

/-- The lower endpoint of each nonterminal band is at least two, so Mertens' band
bound applies uniformly.
-/
theorem two_le_bandHeight_succ {y : ℝ} {j : ℕ} (hj : j < bandStop y) :
    2 ≤ bandHeight y (j + 1) := by
  have hpos := bandHeight_pos y (j + 1)
  have hsq := bandHeight_succ_sq y j
  have hfour := four_lt_bandHeight hj
  nlinarith

open Classical in
/-- A geometric band on an arbitrary finite coordinate family. The final band
contains all remaining coordinates below its cutoff.
-/
noncomputable def geometricBand {κ : Type*} [Fintype κ]
    (q : κ → ℕ) (y : ℝ) (J j : ℕ) : Finset κ :=
  univ.filter fun p => (q p : ℝ) ≤ bandHeight y j ∧
    (j < J → bandHeight y (j + 1) < q p)

open Classical in
/-- Membership in a geometric band gives its explicit cutoff inequalities.
-/
theorem mem_geometricBand {κ : Type*} [Fintype κ]
    (q : κ → ℕ) (y : ℝ) (J j : ℕ) (p : κ) :
    p ∈ geometricBand q y J j ↔ (q p : ℝ) ≤ bandHeight y j ∧
      (j < J → bandHeight y (j + 1) < q p) := by
  simp [geometricBand]

open Classical in
/-- The geometric bands are pairwise disjoint.
-/
theorem geometricBand_pairwiseDisjoint {κ : Type*} [Fintype κ]
    (q : κ → ℕ) {y : ℝ} (hy : 1 ≤ y) (J : ℕ) :
    Pairwise fun i j : Fin (J + 1) =>
      Disjoint (geometricBand q y J i) (geometricBand q y J j) := by
  suffices h : ∀ i j : Fin (J + 1), i < j →
      Disjoint (geometricBand q y J i) (geometricBand q y J j) from
    fun i j hij => (lt_or_gt_of_ne hij).elim (h i j) (fun hji => (h j i hji).symm)
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := (mem_geometricBand q y J i p).mp hpi
  have hj := (mem_geometricBand q y J j p).mp hpj
  have hiJ : (i : ℕ) < J := by omega
  have hheight := bandHeight_antitone hy (show (i : ℕ) + 1 ≤ j by omega)
  exact (not_lt_of_ge (hj.1.trans hheight)) (hi.2 hiJ)

/-- A coordinate below the initial cutoff belongs to one of the first `J+1`
geometric bands.
-/
theorem exists_mem_geometricBand {κ : Type*} [Fintype κ]
    (q : κ → ℕ) {y : ℝ} (hy : 0 < y) (J : ℕ) (p : κ) (hp : (q p : ℝ) ≤ y) :
    ∃ j ≤ J, p ∈ geometricBand q y J j := by
  classical
  induction J with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    rw [mem_geometricBand, bandHeight_zero hy]
    exact ⟨hp, by omega⟩
  | succ J ih =>
    obtain ⟨j, hj, hjp⟩ := ih
    have hmem := (mem_geometricBand q y J j p).mp hjp
    by_cases hjJ : j < J
    · exact ⟨j, by omega, (mem_geometricBand q y (J + 1) j p).mpr
        ⟨hmem.1, fun _ => hmem.2 hjJ⟩⟩
    · have heq : j = J := by omega
      subst j
      by_cases hnext : (q p : ℝ) ≤ bandHeight y (J + 1)
      · exact ⟨J + 1, le_rfl, (mem_geometricBand q y (J + 1) (J + 1) p).mpr
          ⟨hnext, by omega⟩⟩
      · exact ⟨J, by omega, (mem_geometricBand q y (J + 1) J p).mpr
          ⟨hmem.1, fun _ => lt_of_not_ge hnext⟩⟩

open Classical in
/-- The geometric bands cover every available coordinate below the initial cutoff.
-/
theorem geometricBand_cover {κ : Type*} [Fintype κ]
    (q : κ → ℕ) {y : ℝ} (hy : 0 < y) (J : ℕ) (hq : ∀ p, (q p : ℝ) ≤ y) :
    univ.biUnion (fun j : Fin (J + 1) => geometricBand q y J j) = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨j, hj, hp⟩ := exists_mem_geometricBand q hy J p (hq p)
  exact mem_biUnion.mpr ⟨⟨j, by omega⟩, mem_univ _, hp⟩

end LambertDigits.Averages
