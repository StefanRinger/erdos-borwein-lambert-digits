import LambertDigits.Sieve.SieveHelpersExpansion

/-! # The upper and correcting band polynomials -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Sieve.RelativeSieve
open LambertDigits.Arithmetic.Model.ModelBandExpansion
set_option backward.isDefEq.respectTransparency false

def sign {A : Type*} (S : Finset A) : ℝ := (-1 : ℝ) ^ S.card

def momentCoefficient {A : Type*} (k : ℕ) (S : Finset A) : ℝ :=
  if S.card = k then 1 else 0

@[simp] theorem sign_abs {A : Type*} (S : Finset A) : |sign S| = 1 := by
  simp [sign]

theorem moment_coefficient_abs_le {A : Type*} (k : ℕ) (S : Finset A) :
    |momentCoefficient k S| ≤ 1 := by
  unfold momentCoefficient
  split_ifs <;> norm_num

/-- The same moment on the common truncated support. -/
theorem moment_coefficient_sum {A : Type*} (P : Finset A) (k : ℕ)
    (f : Finset A → ℝ) :
    (∑ S ∈ partialSelection P k, momentCoefficient k S * f S) =
      ∑ S ∈ P.powersetCard k, f S := by
  have hset : (partialSelection P k).filter (fun S => S.card = k) = P.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, mem_partial_selection, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, hcard⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨hsub, hcard.le⟩, hcard⟩
  rw [← hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases h : S.card = k <;> simp [momentCoefficient, h]

theorem band_test_upper {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (hit : A → Prop) :
    bandTest P k (fun _ S => sign S) hit =
      ∏ j, LambertDigits.Arithmetic.Model.ModelBonferroni.U (k j) (hitsCount (P j) hit) := by
  unfold bandTest
  apply Finset.prod_congr rfl
  intro j hj
  exact (U_expansion (P j) hit (k j)).symm

def correctionCoefficient {J A : Type*} [DecidableEq J]
    (k : J → ℕ) (i j : J) (S : Finset A) : ℝ :=
  if j = i then momentCoefficient (k j) S else sign S

theorem correction_coefficient_abs_le {J A : Type*} [DecidableEq J]
    (k : J → ℕ) (i j : J) (S : Finset A) :
    |correctionCoefficient k i j S| ≤ 1 := by
  unfold correctionCoefficient
  split_ifs
  · exact moment_coefficient_abs_le _ _
  · simp

theorem band_test_correction {J A : Type*} [Fintype J] [DecidableEq J]
    (P : J → Finset A) (k : J → ℕ) (i : J) (hit : A → Prop) :
    bandTest P k (correctionCoefficient k i) hit =
      ((hitsCount (P i) hit).choose (k i) : ℝ) *
        ∏ j ∈ Finset.univ.erase i,
          LambertDigits.Arithmetic.Model.ModelBonferroni.U (k j) (hitsCount (P j) hit) := by
  have hterm (j : J) :
      (∑ S ∈ partialSelection (P j) (k j), correctionCoefficient k i j S * allHits S hit) =
        if j = i then ((hitsCount (P j) hit).choose (k j) : ℝ)
          else LambertDigits.Arithmetic.Model.ModelBonferroni.U (k j) (hitsCount (P j) hit) := by
    by_cases h : j = i
    · simp only [correctionCoefficient, if_pos h]
      rw [moment_coefficient_sum, choose_expansion]
    · simp only [correctionCoefficient, if_neg h]
      exact (U_expansion (P j) hit (k j)).symm
  unfold bandTest
  simp_rw [hterm]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => if j = i then ((hitsCount (P j) hit).choose (k j) : ℝ)
      else LambertDigits.Arithmetic.Model.ModelBonferroni.U (k j) (hitsCount (P j) hit)) (Finset.mem_univ i)]
  simp only [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact if_neg (Finset.mem_erase.mp hj).1

def upperBandMean {A : Type*} (P : Finset A) (k : ℕ) (q : A → ℝ) : ℝ :=
  ∑ S ∈ partialSelection P k, sign S * ∏ p ∈ S, q p

def binomialBandMean {A : Type*} (P : Finset A) (k : ℕ) (q : A → ℝ) : ℝ :=
  ∑ S ∈ P.powersetCard k, ∏ p ∈ S, q p

@[simp] theorem band_reference_upper {J A : Type*} [Fintype J]
    (P : J → Finset A) (k : J → ℕ) (q : A → ℝ) :
    bandReference P k (fun _ S => sign S) q =
      ∏ j, upperBandMean (P j) (k j) q := rfl

theorem band_reference_correction {J A : Type*} [Fintype J] [DecidableEq J]
    (P : J → Finset A) (k : J → ℕ) (i : J) (q : A → ℝ) :
    bandReference P k (correctionCoefficient k i) q =
      binomialBandMean (P i) (k i) q *
        ∏ j ∈ Finset.univ.erase i, upperBandMean (P j) (k j) q := by
  have hterm (j : J) :
      (∑ S ∈ partialSelection (P j) (k j), correctionCoefficient k i j S * ∏ p ∈ S, q p) =
        if j = i then binomialBandMean (P j) (k j) q
          else upperBandMean (P j) (k j) q := by
    by_cases h : j = i
    · simp only [correctionCoefficient, if_pos h]
      exact moment_coefficient_sum _ _ _
    · simp only [correctionCoefficient, if_neg h]
      rfl
  unfold bandReference
  simp_rw [hterm]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => if j = i then binomialBandMean (P j) (k j) q
      else upperBandMean (P j) (k j) q) (Finset.mem_univ i)]
  simp only [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact if_neg (Finset.mem_erase.mp hj).1

end LambertDigits.Sieve.RelativeSieve
