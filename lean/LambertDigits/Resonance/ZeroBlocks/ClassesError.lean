import LambertDigits.Resonance.ZeroBlocks.ClassesBonferroni
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit elementary bounds for the finite residue-class argument

This file simplifies the factorial and relative-error terms of the exact
finite Bonferroni statement. The product bound retains the coefficient
`1 + 2*η`, which tends to one when the individual hit probabilities do.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.Resonant LambertDigits.Arithmetic.Model.ModelBandMoments

/-- The factorial tail is exponentially small already when its mean is
at most one tenth of its order. No asymptotic factorial formula is needed. -/
theorem class_factorial_small_mean {Λ : ℝ} {d : ℕ}
    (hΛ : 0 ≤ Λ) (hd : 0 < d) (hsmall : 10 * Λ ≤ (d : ℝ)) :
    Λ ^ d / (d.factorial : ℝ) ≤ Real.exp (-(d : ℝ)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hratio : Real.exp 1 * Λ / (d : ℝ) ≤ (3 / 10 : ℝ) := by
    apply (div_le_iff₀ hdR).mpr
    have hmul := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hΛ
    nlinarith
  have hinv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
  have hbase : Real.exp 1 * Λ / (d : ℝ) ≤ Real.exp (-1) :=
    hratio.trans ((by norm_num : (3 / 10 : ℝ) ≤ 1 / 3).trans hinv)
  calc
    _ ≤ (Real.exp 1 * Λ / (d : ℝ)) ^ d := power_div_factorial_le_exp_ratio hΛ hd
    _ ≤ (Real.exp (-1)) ^ d := pow_le_pow_left₀ (by positivity) hbase d
    _ = Real.exp (-(d : ℝ)) := by rw [← Real.exp_nat_mul]; simp

/-- The exact product has the first-order exponential rate as the maximum
hit probability tends to zero. -/
theorem class_product_lower_exp
    (J : Finset ℕ) (p : ℕ → ℝ) (η : ℝ)
    (hη : η ≤ 1 / 2) (hp0 : ∀ j ∈ J, 0 ≤ p j)
    (hpη : ∀ j ∈ J, p j ≤ η) :
    Real.exp (-((1 + 2 * η) * (∑ j ∈ J, p j))) ≤
      ∏ j ∈ J, (1 - p j) := by
  have hlocal (j : ℕ) (hj : j ∈ J) :
      -((1 + 2 * η) * p j) ≤ Real.log (1 - p j) := by
    have hpHalf := (hpη j hj).trans hη
    have hpos : 0 < 1 - p j := by linarith
    have hinv : (1 - p j)⁻¹ ≤ 1 + p j + 2 * (p j)^2 := by
      rw [← one_div]
      apply (div_le_iff₀ hpos).mpr
      have hh : 0 ≤ (p j)^2 * (1 - 2 * p j) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    have hquad : -(p j) - 2 * (p j)^2 ≤ Real.log (1 - p j) := by
      linarith [Real.one_sub_inv_le_log_of_pos hpos]
    have hsq := mul_le_mul_of_nonneg_right (hpη j hj) (hp0 j hj)
    nlinarith
  have hlogs : -((1 + 2 * η) * (∑ j ∈ J, p j)) ≤
      ∑ j ∈ J, Real.log (1 - p j) := by
    have hsum := sum_le_sum hlocal
    simpa only [sum_neg_distrib, ← mul_sum] using hsum
  calc
    _ ≤ Real.exp (∑ j ∈ J, Real.log (1 - p j)) := Real.exp_le_exp.mpr hlogs
    _ = _ := by
      rw [Real.exp_sum]
      apply prod_congr rfl
      intro j hj
      exact Real.exp_log (by linarith [hpη j hj])

/-- Summing the relative errors keeps the exponential model mass; the
absolute error is multiplied only by the actual number of subset tests. -/
theorem class_total_moment_error_le
    (J : Finset ℕ) (p : ℕ → ℝ) (d : ℕ) (ε R : ℝ)
    (hε : 0 ≤ ε) (hp0 : ∀ j ∈ J, 0 ≤ p j) :
    (∑ m ∈ range d,
      (ε * elementaryBandSum J p m + (J.card.choose m : ℝ) * R)) ≤
      ε * Real.exp (∑ j ∈ J, p j) +
        (∑ m ∈ range d, (J.card.choose m : ℝ)) * R := by
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (class_model_partial_sum_le_exp J p hp0 d) hε) le_rfl

/-- Lemma `zero:class` with an explicit finite absolute remainder.

The constants in front of the exponential and relative errors are one;
the paper's stated factors two therefore follow by weakening. The additive
remainder is the literal number of unmarked and marked subset tests times
`R`, rather than an unspecified error term. -/
theorem class_good_mass_explicit
    (s J : Finset ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ → Prop) (V : ℕ → ℕ → ℝ)
    (p v : ℕ → ℝ) (k : ℕ) (ε R M Φ : ℝ)
    (hk : 2 ≤ k) (hM : 0 < M) (hε : 0 ≤ ε)
    (hw : ∀ n ∈ s, 0 ≤ w n)
    (hV : ∀ j ∈ J, ∀ n ∈ s, 0 ≤ V j n ∧ V j n ≤ 1)
    (hdisjoint : ∀ j ∈ J, ∀ n ∈ s, 0 < V j n → ¬H n j)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hpquarter : ∀ j ∈ J, p j ≤ 1 / 4)
    (hv : ∀ j ∈ J, 0 ≤ v j)
    (hmean : (∑ j ∈ J, p j) ≤ (k : ℝ) / 10)
    (hΦ : (∑ j ∈ J, v j) ≤ Φ)
    (hraw : ∀ T ⊆ J, T.card ≤ 2 * k →
      |classJointHitMass s w H T - ∏ j ∈ T, p j| ≤
        ε * (∏ j ∈ T, p j) + R)
    (hmarked : ∀ j ∈ J, ∀ T ⊆ J.erase j, T.card + 1 ≤ 2 * k →
      |classJointHitMass s (fun n => w n * V j n) H T - v j * ∏ i ∈ T, p i| ≤
        ε * v j * (∏ i ∈ T, p i) + R) :
    (∏ j ∈ J, (1 - p j)) * (1 - 4 * Φ / (3 * M)) -
      (1 + Φ / M) *
        (Real.exp (-((2 * k - 2 : ℕ) : ℝ)) + ε * Real.exp ((k : ℝ) / 10)) -
      R * ((∑ m ∈ range (2 * k), (J.card.choose m : ℝ)) +
        (∑ j ∈ J, ∑ m ∈ range (2 * k - 2 + 1),
          ((J.erase j).card.choose m : ℝ)) / M) ≤
      classGoodMass s J w H V M := by
  let q : ℕ := 2 * k - 2
  let A : ℝ := Real.exp (-(q : ℝ)) + ε * Real.exp ((k : ℝ) / 10)
  let P₀ : ℝ := ∏ j ∈ J, (1 - p j)
  let C₀ : ℝ := ∑ m ∈ range (2 * k), (J.card.choose m : ℝ)
  let C₁ : ℝ := ∑ j ∈ J, ∑ m ∈ range (q + 1), ((J.erase j).card.choose m : ℝ)
  have hq : k ≤ q := by dsimp [q]; omega
  have hqpos : 0 < q := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hqR : (k : ℝ) ≤ q := by exact_mod_cast hq
  have hΛ0 : 0 ≤ ∑ j ∈ J, p j := sum_nonneg hp0
  have hp1 : ∀ j ∈ J, p j ≤ 1 := fun j hj => by linarith [hpquarter j hj]
  have hP₀0 : 0 ≤ P₀ := prod_nonneg (fun j hj => sub_nonneg.mpr (hp1 j hj))
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hexp : Real.exp (∑ j ∈ J, p j) ≤ Real.exp ((k : ℝ) / 10) :=
    Real.exp_le_exp.mpr hmean
  have htail : (∑ j ∈ J, p j) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤
      Real.exp (-(q : ℝ)) := by
    apply (class_factorial_small_mean hΛ0 (by omega : 0 < 2 * k) (by
      push_cast
      linarith)).trans
    apply Real.exp_le_exp.mpr
    have hqle : q ≤ 2 * k := Nat.sub_le _ _
    have hqleR : (q : ℝ) ≤ (2 * k : ℕ) := by exact_mod_cast hqle
    linarith
  have herrors : (∑ m ∈ range (2 * k),
      (ε * elementaryBandSum J p m + (J.card.choose m : ℝ) * R)) ≤
      ε * Real.exp ((k : ℝ) / 10) + C₀ * R := by
    apply (class_total_moment_error_le J p (2 * k) ε R hε hp0).trans
    exact add_le_add (mul_le_mul_of_nonneg_left hexp hε) le_rfl
  have hsite (j : ℕ) (hj : j ∈ J) :
      v j * ((∏ i ∈ J.erase j, (1 - p i)) +
        (∑ i ∈ J.erase j, p i) ^ q / (q.factorial : ℝ)) +
      (∑ m ∈ range (q + 1),
        (ε * v j * elementaryBandSum (J.erase j) p m +
          ((J.erase j).card.choose m : ℝ) * R)) ≤
      v j * ((4 / 3 : ℝ) * P₀ + A) +
        (∑ m ∈ range (q + 1), ((J.erase j).card.choose m : ℝ)) * R := by
    have hsub0 : ∀ i ∈ J.erase j, 0 ≤ p i :=
      fun i hi => hp0 i (mem_of_mem_erase hi)
    have hsub : (∑ i ∈ J.erase j, p i) ≤ ∑ i ∈ J, p i :=
      sum_le_sum_of_subset_of_nonneg (erase_subset j J) (fun i hi _ => hp0 i hi)
    have hsmall : (∑ i ∈ J.erase j, p i) ^ q / (q.factorial : ℝ) ≤
        Real.exp (-(q : ℝ)) :=
      class_factorial_small_mean (sum_nonneg hsub0) hqpos (by linarith)
    have hprod := class_product_erase_le_four_thirds J p hpquarter j hj
    have hmain := mul_le_mul_of_nonneg_left (add_le_add hprod hsmall) (hv j hj)
    have he := class_total_moment_error_le (J.erase j) p (q + 1) (ε * v j) R
      (mul_nonneg hε (hv j hj)) hsub0
    have hexp' := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hsub.trans hmean)) (mul_nonneg hε (hv j hj))
    dsimp only [P₀, A]
    nlinarith
  have hsum : (∑ j ∈ J,
      (v j * ((∏ i ∈ J.erase j, (1 - p i)) +
        (∑ i ∈ J.erase j, p i) ^ q / (q.factorial : ℝ)) +
      (∑ m ∈ range (q + 1),
        (ε * v j * elementaryBandSum (J.erase j) p m +
          ((J.erase j).card.choose m : ℝ) * R)))) ≤
      Φ * ((4 / 3 : ℝ) * P₀ + A) + C₁ * R := by
    calc
      _ ≤ ∑ j ∈ J, (v j * ((4 / 3 : ℝ) * P₀ + A) +
          (∑ m ∈ range (q + 1), ((J.erase j).card.choose m : ℝ)) * R) :=
        sum_le_sum hsite
      _ = (∑ j ∈ J, v j) * ((4 / 3 : ℝ) * P₀ + A) + C₁ * R := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right hΦ (by positivity)) le_rfl
  have hdiv := div_le_div_of_nonneg_right hsum hM.le
  have hbase := class_good_mass_of_relative_tuples s J w H V p v k ε R M
    (by omega) hM hw hV hdisjoint hp0 hp1 hv hraw hmarked
  change P₀ * (1 - 4 * Φ / (3 * M)) - (1 + Φ / M) * A -
    R * (C₀ + C₁ / M) ≤ _
  have heq : P₀ * (1 - 4 * Φ / (3 * M)) - (1 + Φ / M) * A -
      R * (C₀ + C₁ / M) =
      P₀ - Real.exp (-(q : ℝ)) - ε * Real.exp ((k : ℝ) / 10) - C₀ * R -
        (Φ * ((4 / 3 : ℝ) * P₀ + A) + C₁ * R) / M := by
    dsimp [A]
    ring
  rw [heq]
  change P₀ - _ - _ - _ ≤ _ at hbase
  dsimp only [q] at hdiv htail ⊢
  linarith

#print axioms class_factorial_small_mean
#print axioms class_product_lower_exp
#print axioms class_total_moment_error_le
#print axioms class_good_mass_explicit

end LambertDigits.Resonance.ZeroBlocks
