import LambertDigits.Sieve.SieveHelpersPolynomials
import LambertDigits.Arithmetic.Model.ModelBandMoments
import LambertDigits.Arithmetic.Model.ModelBandError

/-! # The actual independent means of the band polynomials -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Sieve.RelativeSieve
open LambertDigits.Arithmetic.Model.ModelBandExpansion
open LambertDigits.Arithmetic.Model.ModelBandMoments
set_option backward.isDefEq.respectTransparency false

/-- Passing from a finite set to its subtype does not change its subset
moments. -/
theorem elementary_sum_subtype {A : Type} (P : Finset A) (q : A → ℝ) (k : ℕ) :
    elementaryBandSum (Finset.univ : Finset ↥P) (fun p => q p.val) k =
      elementaryBandSum P q k := by
  unfold elementaryBandSum
  refine Finset.sum_bij (fun S _ => S.image Subtype.val) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hS
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact a.property
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard]
  · intro S hS T hT hST
    exact (Finset.image_injective Subtype.val_injective) hST
  · intro T hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
    let S : Finset ↥P := Finset.univ.filter (fun p => p.val ∈ T)
    have him : S.image Subtype.val = T := by
      ext p
      constructor
      · intro hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp ha).2
      · intro hp
        exact Finset.mem_image.mpr ⟨⟨p, hsub hp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, him⟩
    rw [← Finset.card_image_of_injective S Subtype.val_injective, him, hcard]
  · intro S hS
    exact (Finset.prod_image (fun a _ b _ h => Subtype.ext h)).symm

/-- The upper band mean is the sum of its alternating moments. -/
theorem upper_band_mean_eq_moments {A : Type} (P : Finset A)
    (k : ℕ) (q : A → ℝ) :
    upperBandMean P k q =
      ∑ h ∈ Finset.range (k + 1), (-1 : ℝ) ^ h * elementaryBandSum P q h := by
  symm
  simp only [elementaryBandSum, Finset.mul_sum]
  calc
    _ = ∑ h ∈ Finset.range (k + 1), ∑ S ∈ P.powersetCard h,
        (-1 : ℝ) ^ S.card * ∏ p ∈ S, q p := by
      apply Finset.sum_congr rfl
      intro h hh
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    _ = _ := by
      have h := Finset.sum_fiberwise_eq_sum_filter P.powerset (Finset.range (k + 1))
        Finset.card (fun S => (-1 : ℝ) ^ S.card * ∏ p ∈ S, q p)
      simpa only [← Finset.powersetCard_eq_filter, Finset.mem_range,
        Nat.lt_succ_iff, upperBandMean, sign, partialSelection] using h

/-- Exact identification with the previously constructed Bernoulli product. -/
theorem upper_band_mean_eq_expectation {A : Type} (P : Finset A)
    (k : ℕ) (q : A → ℝ)
    (hq0 : ∀ p ∈ P, 0 ≤ q p) (hq1 : ∀ p ∈ P, q p ≤ 1) :
    upperBandMean P k q =
      expectation (fun p : ↥P => q p.val) (fun p => hq0 p.val p.property)
        (fun p => hq1 p.val p.property)
        (fun z => LambertDigits.Arithmetic.Model.ModelBonferroni.U k (hitsNumber z)) := by
  rw [upper_band_mean_eq_moments]
  unfold expectation LambertDigits.Arithmetic.Model.ModelBonferroni.U
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  calc
    _ = (-1 : ℝ) ^ h * expectation (fun p : ↥P => q p.val)
        (fun p => hq0 p.val p.property) (fun p => hq1 p.val p.property)
        (fun z => ((hitsNumber z).choose h : ℝ)) := by
      rw [binomialMoment_eq]
      congr 1
      exact (elementary_sum_subtype P q h).symm
    _ = _ := by
      unfold expectation
      rw [Finset.mul_sum]
      apply Finset.sum_congr
      · ext z
        simp
      · intro z hz
        ring

/-- Relative Bonferroni bounds for the explicit finite band means. -/
theorem upper_band_mean_relative {A : Type} (P : Finset A)
    (k : ℕ) (hk : Even k) (q : A → ℝ)
    (hq0 : ∀ p ∈ P, 0 ≤ q p) (hqh : ∀ p ∈ P, q p ≤ 1 / 2)
    (M : ℝ) (hM : (∑ p ∈ P, q p) ≤ M) :
    (∏ p ∈ P, (1 - q p)) ≤ upperBandMean P k q ∧
      upperBandMean P k q ≤
        (∏ p ∈ P, (1 - q p)) *
          (1 + Real.exp (2 * M) * M ^ k / (k.factorial : ℝ)) := by
  have hq1 : ∀ p ∈ P, q p ≤ 1 := fun p hp => (hqh p hp).trans (by norm_num)
  have hM' : (∑ p : ↥P, q p.val) ≤ M := by
    rw [Finset.sum_coe_sort]
    exact hM
  have h := expectation_u_relative (fun p : ↥P => q p.val)
    (fun p => hq0 p.val p.property) (fun p => hqh p.val p.property) M hM' k hk
  rw [← upper_band_mean_eq_expectation P k q hq0 hq1] at h
  rw [Finset.prod_coe_sort P (fun p => 1 - q p)] at h
  exact h

/-- A relative binomial moment bound with the same intensity majorant. -/
theorem binomial_band_mean_relative {A : Type} (P : Finset A)
    (k : ℕ) (q : A → ℝ)
    (hq0 : ∀ p ∈ P, 0 ≤ q p) (hqh : ∀ p ∈ P, q p ≤ 1 / 2)
    (M : ℝ) (hM : (∑ p ∈ P, q p) ≤ M) :
    binomialBandMean P k q ≤
      (∏ p ∈ P, (1 - q p)) *
        (Real.exp (2 * M) * M ^ k / (k.factorial : ℝ)) := by
  have hsum0 : 0 ≤ ∑ p ∈ P, q p := Finset.sum_nonneg hq0
  have hM0 : 0 ≤ M := hsum0.trans hM
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hV : Real.exp (-2 * M) ≤ ∏ p ∈ P, (1 - q p) := by
    have h := zero_product_lower (fun p : ↥P => q p.val)
      (fun p => hq0 p.val p.property) (fun p => hqh p.val p.property)
    rw [Finset.sum_coe_sort P q, Finset.prod_coe_sort P (fun p => 1 - q p)] at h
    exact (Real.exp_le_exp.mpr (by linarith)).trans h
  have hVe := mul_le_mul_of_nonneg_right hV (Real.exp_nonneg (2 * M))
  have he : Real.exp (-2 * M) * Real.exp (2 * M) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [he] at hVe
  calc
    _ ≤ (∑ p ∈ P, q p) ^ k / (k.factorial : ℝ) := elementary_sum_le P q hq0 k
    _ ≤ M ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hsum0 hM k) hf.le
    _ ≤ ((∏ p ∈ P, (1 - q p)) * Real.exp (2 * M)) *
        (M ^ k / (k.factorial : ℝ)) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hVe (div_nonneg (pow_nonneg hM0 k) hf.le)
    _ = _ := by ring

end LambertDigits.Sieve.RelativeSieve
