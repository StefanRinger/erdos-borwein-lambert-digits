import LambertDigits.Sieve.RelativeSieve
import LambertDigits.Sieve.SieveHelpersBandMean

/-! # Finite relative sieve comparison from subset counts -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Sieve.RelativeSieve
open LambertDigits.Arithmetic.Model.ModelBandExpansion
open LambertDigits.Arithmetic.Model.ModelBonferroni
set_option backward.isDefEq.respectTransparency false

/-- The zero-hit condition of a band is exactly the avoidance condition. -/
theorem hits_count_eq_zero_iff {A : Type*} (P : Finset A) (hit : A → Prop) :
    hitsCount P hit = 0 ↔ ∀ p ∈ P, ¬ hit p := by
  simp [hitsCount, Finset.filter_eq_empty_iff]

/-- The complete quantitative assembly for arbitrary disjoint sets of
prime bands. Subset counting is the only arithmetic input; in particular,
X may be the real progression length N/Q. -/
theorem sieve_bands {J Ω : Type} [Fintype J] [DecidableEq J]
    (P : J → Finset ℕ) (k : J → ℕ) (q : ℕ → ℝ)
    (I : Finset Ω) (hit : Ω → ℕ → Prop) (m : ℕ) (x X ε : ℝ)
    (hm : 1 ≤ m) (hx : 1 ≤ x) (hX : 0 ≤ X)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hk : ∀ j, Even (k j))
    (hq0 : ∀ j, ∀ p ∈ P j, 0 ≤ q p)
    (hqh : ∀ j, ∀ p ∈ P j, q p ≤ 1 / 2)
    (hM : ∀ j, (∑ p ∈ P j, q p) ≤ (m : ℝ))
    (hε : (∑ j, Real.exp (2 * (m : ℝ)) * (m : ℝ) ^ k j /
      ((k j).factorial : ℝ)) ≤ ε / 3)
    (hcap : ∀ S ∈ bandSelection P k,
      ((∏ p ∈ bandUnion S, p : ℕ) : ℝ) ≤ x)
    (hcnt : ∀ S ∈ bandSelection P k,
      |(∑ n ∈ I, allHits (bandUnion S) (hit n)) -
        X * ∏ p ∈ bandUnion S, q p| ≤
          (m : ℝ) ^ (bandUnion S).card) :
    |((I.filter (fun n => ∀ j, ∀ p ∈ P j, ¬ hit n p)).card : ℝ) -
      X * (∏ j, ∏ p ∈ P j, (1 - q p))| ≤
        (ε / 2) * X * (∏ j, ∏ p ∈ P j, (1 - q p)) +
          ((Fintype.card J : ℝ) + 1) * x * (1 + Real.log x) ^ (m - 1) := by
  let V : J → ℝ := fun j => ∏ p ∈ P j, (1 - q p)
  let U : J → ℝ := fun j => upperBandMean (P j) (k j) q
  let B : J → ℝ := fun j => binomialBandMean (P j) (k j) q
  let e : J → ℝ := fun j => Real.exp (2 * (m : ℝ)) * (m : ℝ) ^ k j /
    ((k j).factorial : ℝ)
  let D : ℝ := x * (1 + Real.log x) ^ (m - 1)
  let f : ℝ := ∑ n ∈ I, bandTest P k (fun _ S => sign S) (hit n)
  let fi : J → ℝ := fun i => ∑ n ∈ I, bandTest P k (correctionCoefficient k i) (hit n)
  let y : ℝ := ∑ n ∈ I, ∏ j, zeroIndicator (hitsCount (P j) (hit n))
  have hV : ∀ j ∈ (Finset.univ : Finset J), 0 ≤ V j := by
    intro j hj
    exact Finset.prod_nonneg (fun p hp => by linarith [hqh j p hp])
  have he : ∀ j ∈ (Finset.univ : Finset J), 0 ≤ e j := by
    intro j hj
    dsimp [e]
    positivity
  have hU : ∀ j, V j ≤ U j ∧ U j ≤ V j * (1 + e j) := by
    intro j
    exact upper_band_mean_relative (P j) (k j) (hk j) q
      (hq0 j) (hqh j) (m : ℝ) (hM j)
  have hB : ∀ j ∈ (Finset.univ : Finset J), B j ≤ V j * e j := by
    intro j hj
    exact binomial_band_mean_relative (P j) (k j) q
      (hq0 j) (hqh j) (m : ℝ) (hM j)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (zero_le_one.trans hx)
      (pow_nonneg (by linarith [Real.log_nonneg hx]) _)
  have hw : (∑ S ∈ bandSelection P k, (m : ℝ) ^ (bandUnion S).card) ≤ D :=
    band_selection_weight_le P k m x hm hx hdis hprime hcap
  have hf : |f - X * ∏ j, U j| ≤ D := by
    have h := band_test_sum_error P k (fun _ S => sign S) q I hit X D
      (fun S => (m : ℝ) ^ S.card) hdis (by intro j S hS; simp) hcnt hw
    simpa only [band_reference_upper] using h
  have hfi : ∀ i ∈ (Finset.univ : Finset J),
      |fi i - X * (B i * ∏ j ∈ Finset.univ.erase i, U j)| ≤ D := by
    intro i hi
    have h := band_test_sum_error P k (correctionCoefficient k i) q I hit X D
      (fun S => (m : ℝ) ^ S.card) hdis
      (fun j S _ => correction_coefficient_abs_le k i j S) hcnt hw
    simpa only [band_reference_correction] using h
  have hsand : f - ∑ i, fi i ≤ y ∧ y ≤ f := by
    have hlo := Finset.sum_le_sum (s := I) (fun n hn =>
      (hooley_sandwich Finset.univ (fun j => hitsCount (P j) (hit n))
        k (fun j _ => hk j)).1)
    have hhi := Finset.sum_le_sum (s := I) (fun n hn =>
      (hooley_sandwich Finset.univ (fun j => hitsCount (P j) (hit n))
        k (fun j _ => hk j)).2)
    dsimp [f, fi, y]
    simp_rw [band_test_upper, band_test_correction]
    rw [Finset.sum_sub_distrib, Finset.sum_comm] at hlo
    exact ⟨hlo, hhi⟩
  have h := hooley_relative Finset.univ V U B e ε X D y f fi
    hV he (fun j _ => (hU j).1) (fun j _ => (hU j).2) hB
    hε0 hε1 hε hX hD hsand.1 hsand.2 hf hfi
  have hy : y = ((I.filter (fun n => ∀ j, ∀ p ∈ P j, ¬ hit n p)).card : ℝ) := by
    dsimp [y]
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro n hn
    rw [zero_indicator_prod]
    simp only [Finset.mem_univ, forall_const, hits_count_eq_zero_iff]
  rw [hy, Finset.card_univ] at h
  simpa only [D, V, mul_assoc] using h

end LambertDigits.Sieve.RelativeSieve
