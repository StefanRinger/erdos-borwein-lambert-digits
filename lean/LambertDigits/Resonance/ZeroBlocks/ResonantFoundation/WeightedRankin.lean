import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedEuler
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RankinVariance

/-!
# Arithmetic weighted Rankin bounds for the actual prime core

This is a bound on integers m<=X, including their small-prime divisor
weights. The Bernoulli normalizer appears only after an exact finite
divisibility expansion and the weighted floor-count inequality.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem rankinFactor_eq_euler {p : ℕ} (hp : 0 < p) (η : ℝ) :
    rankinFactor η p = 1 + ((p : ℝ) ^ η - 1) / (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold rankinFactor
  rw [Real.rpow_sub_one hp0]
  ring

theorem primeDivisibilityMark_rankin (P : Finset ℕ) (η : ℝ) (m : ℕ) :
    primeDivisibilityMark P (fun p => (p : ℝ) ^ η - 1) m =
      (primeProduct (P.filter (fun p => p ∣ m)) : ℝ) ^ η := by
  rw [primeProduct_rpow, prod_filter]
  unfold primeDivisibilityMark
  apply prod_congr rfl
  intro p hp
  by_cases h : p ∣ m <;> simp [h]

theorem weighted_core_rpow_sum_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hd : ∀ i ∈ I, 0 < d i) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcop : ∀ p ∈ P, ∀ i ∈ I, Nat.Coprime p (d i))
    {η : ℝ} (hη : 0 ≤ η) (X : ℕ) :
    (∑ m ∈ Ioc 0 X, (1 + divisorWeight I d c m) *
      (primeProduct (P.filter (fun p => p ∣ m)) : ℝ) ^ η) ≤
      (X : ℝ) * (1 + divisorWeightMass I d c) * rankinNormalizer P η := by
  have hx (p : ℕ) (hp : p ∈ P) : 0 ≤ (p : ℝ) ^ η - 1 := by
    apply sub_nonneg.mpr
    exact Real.one_le_rpow (by exact_mod_cast (hP p hp).one_le) hη
  have hh := weighted_primeDivisibilityMark_le I d c hc hd P
    (fun p => (p : ℝ) ^ η - 1) hP hx hcop X
  have heq : (∏ p ∈ P, (1 + ((p : ℝ) ^ η - 1) / (p : ℝ))) = rankinNormalizer P η := by
    unfold rankinNormalizer
    exact prod_congr rfl (fun p hp => (rankinFactor_eq_euler (hP p hp).pos η).symm)
  simpa only [primeDivisibilityMark_rankin, heq] using hh

theorem weighted_core_tail_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hd : ∀ i ∈ I, 0 < d i) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcop : ∀ p ∈ P, ∀ i ∈ I, Nat.Coprime p (d i))
    {η D : ℝ} (hη : 0 ≤ η) (hD : 0 < D) (X : ℕ) :
    (∑ m ∈ (Ioc 0 X).filter
      (fun m => D < (primeProduct (P.filter (fun p => p ∣ m)) : ℝ)),
        (1 + divisorWeight I d c m)) ≤
      (X : ℝ) * (1 + divisorWeightMass I d c) * rankinNormalizer P η / D ^ η := by
  let W : ℕ → ℝ := fun m => 1 + divisorWeight I d c m
  let Y : ℕ → ℝ := fun m => (primeProduct (P.filter (fun p => p ∣ m)) : ℝ) ^ η
  have hw (m : ℕ) : 0 ≤ W m := by
    have hh := divisorWeight_nonneg I d c hc m
    dsimp [W]
    linarith
  have hy (m : ℕ) : 0 ≤ Y m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hDη : 0 < D ^ η := Real.rpow_pos_of_pos hD _
  have hsub : (Ioc 0 X).filter
      (fun m => D < (primeProduct (P.filter (fun p => p ∣ m)) : ℝ)) ⊆
        (Ioc 0 X).filter (fun m => D ^ η ≤ Y m) := by
    intro m hm
    have hh := mem_filter.mp hm
    exact mem_filter.mpr ⟨hh.1, Real.rpow_le_rpow hD.le hh.2.le hη⟩
  have hfirst := sum_le_sum_of_subset_of_nonneg (f := W) hsub
    (fun m hm hnot => hw m)
  have hmark := finite_markov_power (Ioc 0 X) W Y 1
    (fun m hm => hw m) (fun m hm => hy m) hDη
  simp only [pow_one] at hmark
  apply (hfirst.trans hmark).trans
  exact div_le_div_of_nonneg_right
    (weighted_core_rpow_sum_le I d c hc hd P hP hcop hη X) hDη.le

theorem weighted_core_tail_fraction_le_exp {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hd : ∀ i ∈ I, 0 < d i) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcop : ∀ p ∈ P, ∀ i ∈ I, Nat.Coprime p (d i))
    {η D : ℝ} (hη : 0 ≤ η) (hD : 0 < D) {X : ℕ} (hX : 0 < X) :
    (∑ m ∈ (Ioc 0 X).filter
      (fun m => D < (primeProduct (P.filter (fun p => p ∣ m)) : ℝ)),
        (1 + divisorWeight I d c m)) / X ≤
      (1 + divisorWeightMass I d c) *
        Real.exp ((∑ p ∈ P, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) - η * Real.log D) := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hDη : 0 < D ^ η := Real.rpow_pos_of_pos hD _
  have hw : 0 ≤ 1 + divisorWeightMass I d c := by
    have hh := divisorWeightMass_nonneg I d c hc
    linarith
  calc
    _ ≤ ((X : ℝ) * (1 + divisorWeightMass I d c) * rankinNormalizer P η / D ^ η) / X :=
      div_le_div_of_nonneg_right (weighted_core_tail_le I d c hc hd P hP hcop hη hD X) hXr.le
    _ = (1 + divisorWeightMass I d c) * rankinNormalizer P η / D ^ η := by field_simp
    _ ≤ (1 + divisorWeightMass I d c) *
        Real.exp (∑ p ∈ P, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) / D ^ η :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rankinNormalizer_le_exp_sum P η (fun p hp => (hP p hp).two_le)) hw) hDη.le
    _ = _ := by
      rw [Real.rpow_def_of_pos hD, Real.exp_sub]
      rw [mul_comm (Real.log D) η]
      ring

end LambertDigits.Digits.Foundation.Resonant
