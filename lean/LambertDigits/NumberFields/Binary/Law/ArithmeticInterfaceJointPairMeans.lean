import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceExcessMeans
import LambertDigits.NumberFields.Binary.Law.PairLimits

/-! # The original Ex_R for all cells of a shared U-field

Impossible noncoprime residue classes contribute exactly zero.
The excess hypothesis is not strengthened to finer classes.
-/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem unitMark_coprime (n : ℕ) (hn : d.unitMark n ≠ 0) :
    Nat.Coprime (d.unitMark n).natAbs c := by
  have hh := LambertDigits.Binary.typePureUnit_coprime d.fullyActiveData d.two_le_c
    (LambertDigits.Binary.sourceType d.fullyActiveFactors 1 n)
    (fun p hp => LambertDigits.Binary.sourceType_support_prime d.fullyActiveFactors 1 n hp)
    (by simpa only [LambertDigits.Binary.typePureUnit_source_eq, d.fully_active_unit_mark] using hn)
  simpa only [LambertDigits.Binary.typePureUnit_source_eq, d.fully_active_unit_mark] using hh

theorem unitResidue_coprime {r R γ n : ℕ} (hr : 0 < r) (hR : 0 < R)
    (hn : d.unitMark n ≠ 0) (hres : d.unitMark n % ((c ^ r) ^ R : ℕ) = γ) :
    Nat.Coprime γ c := by
  have hU := ((d.unitMark_coprime n hn).pow_right r).pow_right R
  have hg : (d.unitMark n % (((c ^ r) ^ R : ℕ) : ℤ)).gcd
      (((c ^ r) ^ R : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_emod]
    simpa [Int.gcd] using hU.gcd_eq_one
  rw [hres] at hg
  have hγ : Nat.Coprime γ ((c ^ r) ^ R) := by simpa [Nat.Coprime, Int.gcd] using hg
  exact Nat.Coprime.of_dvd_right
    ((dvd_pow_self c hr.ne').trans (dvd_pow_self (c ^ r) hR.ne')) hγ

theorem collision_eq_zero_of_not_coprime (r R γ : ℕ) (hr : 0 < r) (hR : 0 < R)
    (hγ : ¬ Nat.Coprime γ c) (Y : ℝ) : d.collision r R γ Y = 0 := by
  have hpair (n m : ℕ) : ¬ d.IsClassPair r R γ n m := by
    intro h
    exact hγ (d.unitResidue_coprime hr hR h.2.1 h.2.2.2.1)
  simp only [collision, collisionCount, hpair, filter_false, card_empty,
    Nat.cast_zero, zero_div]

theorem collisionMean_eq_zero_of_not_coprime (r R γ : ℕ) (hr : 0 < r) (hR : 0 < R)
    (hγ : ¬ Nat.Coprime γ c) (η Y : ℝ) : d.collisionMean r R γ η Y = 0 := by
  simp only [collisionMean, d.collision_eq_zero_of_not_coprime r R γ hr hR hγ,
    sum_const_zero, zero_div]

theorem collisionConstant_eq_zero_of_not_coprime (r R γ : ℕ) (hr : 0 < r) (hR : 0 < R)
    (hγ : ¬ Nat.Coprime γ c) : d.collisionConstant r R γ = 0 := by
  apply le_antisymm _ (d.collisionConstant_nonneg r R γ)
  by_contra h
  have hp : 0 < d.collisionConstant r R γ := lt_of_not_ge h
  obtain ⟨Y, hY⟩ := (d.collisionMean_lower r R γ hr (1 / 2) (by norm_num) le_rfl
    (d.collisionConstant r R γ / 2) (by positivity)).exists
  rw [d.collisionMean_eq_zero_of_not_coprime r R γ hr hR hγ] at hY
  linarith

theorem all_collisionMean_tendsto_of_paperExcess (r R : ℕ) (hr : 0 < r) (hR : 0 < R)
    {l : Filter ℝ} (hl : l ≤ atTop) (hex : Tendsto (d.paperExcess r R) l (𝓝 0))
    (γ : Fin ((c ^ r) ^ R)) :
    Tendsto (d.collisionMean r R γ.val (1 / 2)) l
      (𝓝 (d.collisionConstant r R γ.val)) := by
  by_cases hγ : Nat.Coprime γ.val c
  · exact d.collisionMean_tendsto_of_paperExcess r R γ.val hr
      (mem_filter.mpr ⟨mem_range.mpr γ.isLt, hγ⟩) hl hex
  · rw [d.collisionConstant_eq_zero_of_not_coprime r R γ.val hr hR hγ]
    have heq : d.collisionMean r R γ.val (1 / 2) = fun _ => (0 : ℝ) := by
      funext Y
      exact d.collisionMean_eq_zero_of_not_coprime r R γ.val hr hR hγ (1 / 2) Y
    rw [heq]
    exact tendsto_const_nhds

theorem all_sum_collisionMean_tendsto_of_paperExcess (r R : ℕ) (hr : 0 < r) (hR : 0 < R)
    {l : Filter ℝ} (hl : l ≤ atTop) (hex : Tendsto (d.paperExcess r R) l (𝓝 0)) :
    Tendsto (fun Y => ∑ γ : Fin ((c ^ r) ^ R), d.collisionMean r R γ.val (1 / 2) Y) l
      (𝓝 (∑ γ : Fin ((c ^ r) ^ R), d.collisionConstant r R γ.val)) :=
  tendsto_finset_sum univ (fun γ _ =>
    d.all_collisionMean_tendsto_of_paperExcess r R hr hR hl hex γ)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
