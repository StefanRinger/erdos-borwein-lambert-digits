import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.LocalAtoms
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Literal Bernoulli Rankin tails and cardinality-preserving exponential tilt

The Euler product is derived from the exact finite Bernoulli law. A second,
normalized Bernoulli law with explicit tilted probabilities preserves the
cardinality atom. Thus a local limit estimate can be applied to that actual
atom without losing its inverse-square-root scale.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset
open scoped Classical

noncomputable section

def bernoulliLawWeight (q : ℕ → ℝ) (P d : Finset ℕ) : ℝ :=
  (∏ p ∈ d, q p) * ∏ p ∈ P \ d, (1 - q p)

def bernoulliLawAtom (q : ℕ → ℝ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ d ∈ P.powerset with d.card = k, bernoulliLawWeight q P d

def rankinFactor (η : ℝ) (p : ℕ) : ℝ :=
  1 - (p : ℝ)⁻¹ + (p : ℝ) ^ (η - 1)

def rankinNormalizer (P : Finset ℕ) (η : ℝ) : ℝ :=
  ∏ p ∈ P, rankinFactor η p

def rankinTiltedProb (η : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) ^ (η - 1) / rankinFactor η p

def rankinTiltedAtom (P : Finset ℕ) (η : ℝ) (k : ℕ) : ℝ :=
  bernoulliLawAtom (rankinTiltedProb η) P k

def bernoulliProductTail (P : Finset ℕ) (D : ℝ) : ℝ :=
  ∑ d ∈ P.powerset with D < (primeProduct d : ℝ), bernoulliWeight P d

theorem sum_bernoulliLawWeight (q : ℕ → ℝ) (P : Finset ℕ) :
    (∑ d ∈ P.powerset, bernoulliLawWeight q P d) = 1 := by
  unfold bernoulliLawWeight
  rw [← prod_add]
  simp

theorem bernoulliLawWeight_nonneg {q : ℕ → ℝ} {P d : Finset ℕ}
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) (hd : d ⊆ P) :
    0 ≤ bernoulliLawWeight q P d := by
  unfold bernoulliLawWeight
  apply mul_nonneg
  · exact prod_nonneg (fun p hp => (hq p (hd hp)).1)
  · exact prod_nonneg (fun p hp => sub_nonneg.mpr (hq p (mem_sdiff.mp hp).1).2)

theorem rankinFactor_pos (η : ℝ) {p : ℕ} (hp : 2 ≤ p) : 0 < rankinFactor η p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hc : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have ha : 0 < (p : ℝ) ^ (η - 1) := Real.rpow_pos_of_pos (by linarith) _
  exact add_pos hc ha

theorem rankinNormalizer_pos (P : Finset ℕ) (η : ℝ) (hP : ∀ p ∈ P, 2 ≤ p) :
    0 < rankinNormalizer P η := prod_pos (fun p hp => rankinFactor_pos η (hP p hp))

theorem rankinTiltedProb_mem_Ioo (η : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    0 < rankinTiltedProb η p ∧ rankinTiltedProb η p < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hc : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have ha : 0 < (p : ℝ) ^ (η - 1) := Real.rpow_pos_of_pos (by linarith) _
  constructor
  · exact div_pos ha (rankinFactor_pos η hp)
  · apply (div_lt_one (rankinFactor_pos η hp)).mpr
    dsimp [rankinFactor]
    linarith

theorem one_sub_rankinTiltedProb (η : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    1 - rankinTiltedProb η p = (1 - (p : ℝ)⁻¹) / rankinFactor η p := by
  have hz := ne_of_gt (rankinFactor_pos η hp)
  unfold rankinTiltedProb
  apply (eq_div_iff hz).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hz]
  unfold rankinFactor
  ring

theorem primeProduct_rpow (d : Finset ℕ) (η : ℝ) :
    (primeProduct d : ℝ) ^ η = ∏ p ∈ d, (p : ℝ) ^ η := by
  unfold primeProduct
  rw [Nat.cast_prod]
  induction d using Finset.induction_on with
  | empty => simp
  | @insert p d hp ih =>
      rw [prod_insert hp, prod_insert hp,
        Real.mul_rpow (Nat.cast_nonneg p) (prod_nonneg fun q hq => Nat.cast_nonneg q), ih]

private theorem bernoulliWeight_mul_rpow_raw {P d : Finset ℕ} (η : ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p) (hd : d ⊆ P) :
    bernoulliWeight P d * (primeProduct d : ℝ) ^ η =
      (∏ p ∈ d, (p : ℝ) ^ (η - 1)) * ∏ p ∈ P \ d, (1 - (p : ℝ)⁻¹) := by
  rw [primeProduct_rpow]
  unfold bernoulliWeight
  calc
    _ = (∏ p ∈ d, ((p : ℝ)⁻¹ * (p : ℝ) ^ η)) *
        ∏ p ∈ P \ d, (1 - (p : ℝ)⁻¹) := by rw [prod_mul_distrib]; ring
    _ = _ := by
      congr 1
      apply prod_congr rfl
      intro p hp
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by have := hP p (hd hp); omega : p ≠ 0)
      rw [Real.rpow_sub_one hp0]
      ring

private theorem tiltedWeight_eq_raw_div {P d : Finset ℕ} (η : ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p) (hd : d ⊆ P) :
    bernoulliLawWeight (rankinTiltedProb η) P d =
      ((∏ p ∈ d, (p : ℝ) ^ (η - 1)) * ∏ p ∈ P \ d, (1 - (p : ℝ)⁻¹)) /
        rankinNormalizer P η := by
  have hc : (∏ p ∈ P \ d, (1 - rankinTiltedProb η p)) =
      ∏ p ∈ P \ d, ((1 - (p : ℝ)⁻¹) / rankinFactor η p) := by
    apply prod_congr rfl
    intro p hp
    exact one_sub_rankinTiltedProb η (hP p (mem_sdiff.mp hp).1)
  unfold bernoulliLawWeight
  rw [hc]
  simp only [rankinTiltedProb, prod_div_distrib]
  rw [div_mul_div_comm]
  congr 1
  unfold rankinNormalizer
  rw [mul_comm]
  exact prod_sdiff hd

theorem bernoulliWeight_mul_rpow_eq_tilted {P d : Finset ℕ} (η : ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p) (hd : d ⊆ P) :
    bernoulliWeight P d * (primeProduct d : ℝ) ^ η =
      rankinNormalizer P η * bernoulliLawWeight (rankinTiltedProb η) P d := by
  rw [bernoulliWeight_mul_rpow_raw η hP hd, tiltedWeight_eq_raw_div η hP hd]
  have hz := ne_of_gt (rankinNormalizer_pos P η hP)
  field_simp

theorem bernoulli_product_rpow_moment (P : Finset ℕ) (η : ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ d ∈ P.powerset, bernoulliWeight P d * (primeProduct d : ℝ) ^ η) =
      rankinNormalizer P η := by
  calc
    _ = ∑ d ∈ P.powerset, rankinNormalizer P η *
        bernoulliLawWeight (rankinTiltedProb η) P d := by
      apply sum_congr rfl
      intro d hd
      exact bernoulliWeight_mul_rpow_eq_tilted η hP (mem_powerset.mp hd)
    _ = _ := by rw [← mul_sum, sum_bernoulliLawWeight, mul_one]

theorem bernoulli_card_product_rpow_moment (P : Finset ℕ) (η : ℝ) (k : ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ d ∈ P.powerset with d.card = k,
      bernoulliWeight P d * (primeProduct d : ℝ) ^ η) =
      rankinNormalizer P η * rankinTiltedAtom P η k := by
  unfold rankinTiltedAtom bernoulliLawAtom
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  exact bernoulliWeight_mul_rpow_eq_tilted η hP (mem_powerset.mp (mem_filter.mp hd).1)

theorem rankinTiltedAtom_nonneg (P : Finset ℕ) (η : ℝ) (k : ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p) : 0 ≤ rankinTiltedAtom P η k := by
  apply sum_nonneg
  intro d hd
  apply bernoulliLawWeight_nonneg _ (mem_powerset.mp (mem_filter.mp hd).1)
  intro p hp
  have hh := rankinTiltedProb_mem_Ioo η (hP p hp)
  exact ⟨hh.1.le, hh.2.le⟩

theorem bernoulli_rankin_point {P d : Finset ℕ} {D η : ℝ}
    (hP : ∀ p ∈ P, 2 ≤ p) (hD : 0 < D) (hη : 0 ≤ η)
    (hcut : D < (primeProduct d : ℝ)) :
    bernoulliWeight P d ≤ D ^ (-η) * (bernoulliWeight P d * (primeProduct d : ℝ) ^ η) := by
  have hb := bernoulliWeight_nonneg (fun p hp => (hP p hp).trans' (by decide : 1 ≤ 2)) (d := d)
  have hpow := Real.rpow_le_rpow hD.le hcut.le hη
  have h1 : (1 : ℝ) ≤ D ^ (-η) * (primeProduct d : ℝ) ^ η := by
    calc
      1 = D ^ (-η) * D ^ η := by
        rw [Real.rpow_neg hD.le]
        exact (inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hD η))).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hD.le _)
  calc
    bernoulliWeight P d = bernoulliWeight P d * 1 := by ring
    _ ≤ bernoulliWeight P d * (D ^ (-η) * (primeProduct d : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left h1 hb
    _ = _ := by ring

theorem bernoulliProductTail_le_rankin (P : Finset ℕ) {D η : ℝ}
    (hP : ∀ p ∈ P, 2 ≤ p) (hD : 0 < D) (hη : 0 ≤ η) :
    bernoulliProductTail P D ≤ D ^ (-η) * rankinNormalizer P η := by
  unfold bernoulliProductTail
  calc
    _ ≤ ∑ d ∈ P.powerset with D < (primeProduct d : ℝ),
        D ^ (-η) * (bernoulliWeight P d * (primeProduct d : ℝ) ^ η) := by
      apply sum_le_sum
      intro d hd
      exact bernoulli_rankin_point hP hD hη (mem_filter.mp hd).2
    _ = D ^ (-η) * ∑ d ∈ P.powerset with D < (primeProduct d : ℝ),
        bernoulliWeight P d * (primeProduct d : ℝ) ^ η := by rw [mul_sum]
    _ ≤ D ^ (-η) * ∑ d ∈ P.powerset,
        bernoulliWeight P d * (primeProduct d : ℝ) ^ η := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hD.le _)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro d hd hnot
      exact mul_nonneg (bernoulliWeight_nonneg (fun p hp => by have := hP p hp; omega))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by rw [bernoulli_product_rpow_moment P η hP]

theorem cardProductTail_le_rankin_tilted (P : Finset ℕ) (k : ℕ) {D η : ℝ}
    (hP : ∀ p ∈ P, 2 ≤ p) (hD : 0 < D) (hη : 0 ≤ η) :
    cardProductTail P k D ≤ D ^ (-η) * rankinNormalizer P η * rankinTiltedAtom P η k := by
  unfold cardProductTail
  calc
    _ ≤ ∑ d ∈ P.powerset with d.card = k ∧ D < (primeProduct d : ℝ),
        D ^ (-η) * (bernoulliWeight P d * (primeProduct d : ℝ) ^ η) := by
      apply sum_le_sum
      intro d hd
      exact bernoulli_rankin_point hP hD hη (mem_filter.mp hd).2.2
    _ = D ^ (-η) * ∑ d ∈ P.powerset with d.card = k ∧ D < (primeProduct d : ℝ),
        bernoulliWeight P d * (primeProduct d : ℝ) ^ η := by rw [mul_sum]
    _ ≤ D ^ (-η) * ∑ d ∈ P.powerset with d.card = k,
        bernoulliWeight P d * (primeProduct d : ℝ) ^ η := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hD.le _)
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
      · intro d hd hnot
        exact mul_nonneg (bernoulliWeight_nonneg (fun p hp => by have := hP p hp; omega))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by rw [bernoulli_card_product_rpow_moment P η k hP]; ring

end
end LambertDigits.Digits.Foundation.Resonant
