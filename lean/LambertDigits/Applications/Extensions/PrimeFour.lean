

import LambertDigits.Applications.Extensions.QuadraticInterfaces
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Prime reciprocals in the residue class three modulo four

The proof uses the lower L-series bound and summable nonprime part from
Mathlib PrimesInAP. Assuming summability of the prime reciprocals, Tannery
gives limit zero for the L-series multiplied by x - 1. The lower bound
gives a positive lower limit. This contradiction yields unbounded finite
reciprocal-prime sums. The zero index is handled before every division.

Source basis: Mathlib, PrimesInAP.lean and Tannery.lean.
-/

set_option autoImplicit false

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace LambertDigits.Additive.Assembly

private def primeRecipModFour (n : ℕ) : ℝ :=
  if n.Prime ∧ n % 4 = 3 then (n : ℝ)⁻¹ else 0

private def nonprimeMangoldtModFour (n : ℕ) : ℝ :=
  (if n.Prime then 0 else
    ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n) / (n : ℝ)

private def scaledResidueModFour (x : ℝ) (n : ℕ) : ℝ :=
  (x - 1) * ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n /
    (n : ℝ) ^ x

private theorem primeRecipModFour_nonneg (n : ℕ) :
    0 ≤ primeRecipModFour n := by
  unfold primeRecipModFour
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg n)
  · exact le_rfl

private theorem nonprimeMangoldtModFour_nonneg (n : ℕ) :
    0 ≤ nonprimeMangoldtModFour n := by
  unfold nonprimeMangoldtModFour
  split_ifs
  · simp
  · exact div_nonneg
      (ArithmeticFunction.vonMangoldt.residueClass_nonneg (3 : ZMod 4) n)
      (Nat.cast_nonneg n)

private theorem residueClass_mod_four (n : ℕ) :
    ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n =
      if n % 4 = 3 then ArithmeticFunction.vonMangoldt n else 0 := by
  classical
  have hcast : ((n : ZMod 4) = (3 : ZMod 4)) ↔ n % 4 = 3 := by
    simpa using ZMod.natCast_eq_natCast_iff' n 3 4
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
    Set.mem_ofPred_eq, hcast]

private theorem scaled_log_le_inv {x : ℝ} (hx : 1 < x)
    {n : ℕ} (hn : 0 < n) :
    (x - 1) * Real.log (n : ℝ) / (n : ℝ) ^ x ≤ (n : ℝ)⁻¹ := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδ : 0 < x - 1 := sub_pos.mpr hx
  have hlog : (x - 1) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (x - 1) := by
    have h := (le_div_iff₀ hδ).mp (Real.log_natCast_le_rpow_div n hδ)
    simpa only [mul_comm] using h
  calc
    (x - 1) * Real.log (n : ℝ) / (n : ℝ) ^ x
        ≤ (n : ℝ) ^ (x - 1) / (n : ℝ) ^ x :=
      div_le_div_of_nonneg_right hlog (Real.rpow_nonneg hnR.le x)
    _ = (n : ℝ) ^ ((x - 1) - x) :=
      (Real.rpow_sub hnR (x - 1) x).symm
    _ = (n : ℝ)⁻¹ := by
      rw [show (x - 1) - x = (-1 : ℝ) by ring, Real.rpow_neg_one]

private theorem scaledResidueModFour_bound {x : ℝ}
    (hx : x ∈ Set.Ioo 1 2) (n : ℕ) :
    ‖scaledResidueModFour x n‖ ≤
      primeRecipModFour n + nonprimeMangoldtModFour n := by
  have hnonneg : 0 ≤ scaledResidueModFour x n :=
    div_nonneg
      (mul_nonneg (sub_pos.mpr hx.1).le
        (ArithmeticFunction.vonMangoldt.residueClass_nonneg (3 : ZMod 4) n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) x)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [scaledResidueModFour, primeRecipModFour, nonprimeMangoldtModFour]
  · by_cases hp : n.Prime
    · by_cases hmod : n % 4 = 3
      · simpa [scaledResidueModFour, primeRecipModFour,
          nonprimeMangoldtModFour, residueClass_mod_four, hp, hmod,
          ArithmeticFunction.vonMangoldt_apply_prime hp] using
          scaled_log_le_inv hx.1 hn
      · simp [scaledResidueModFour, primeRecipModFour,
          nonprimeMangoldtModFour, residueClass_mod_four, hp, hmod]
    · have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hn
      have hpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
        calc
          (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le hn1 hx.1.le
      have hδ : x - 1 ≤ 1 := by linarith [hx.2]
      have hr : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n :=
        ArithmeticFunction.vonMangoldt.residueClass_nonneg (3 : ZMod 4) n
      have hmajor : scaledResidueModFour x n ≤ nonprimeMangoldtModFour n := by
        unfold scaledResidueModFour nonprimeMangoldtModFour
        rw [if_neg hp]
        calc
          (x - 1) * ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n /
              (n : ℝ) ^ x
              ≤ ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n /
                (n : ℝ) ^ x := by
            apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hnR.le x)
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ hr
          _ ≤ ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n /
              (n : ℝ) := div_le_div_of_nonneg_left hr hnR hpow
      simpa [primeRecipModFour, hp] using hmajor

private theorem scaledResidueModFour_tendsto (n : ℕ) :
    Tendsto (fun x : ℝ => scaledResidueModFour x n)
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa only [scaledResidueModFour,
      ArithmeticFunction.vonMangoldt.residueClass_apply_zero,
      mul_zero, zero_div] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)))
  · have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hnum : ContinuousAt
        (fun x : ℝ =>
          (x - 1) * ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)
        (1 : ℝ) :=
      (continuousAt_id.sub continuousAt_const).mul continuousAt_const
    have hden : ContinuousAt (fun x : ℝ => (n : ℝ) ^ x) (1 : ℝ) :=
      Real.continuousAt_const_rpow hnR.ne'
    have hquot : ContinuousAt (fun x : ℝ => scaledResidueModFour x n) (1 : ℝ) :=
      hnum.div hden (by simpa only [Real.rpow_one] using hnR.ne')
    have hlimit : Tendsto (fun x : ℝ => scaledResidueModFour x n)
        (𝓝[>] (1 : ℝ)) (𝓝 (scaledResidueModFour 1 n)) :=
      hquot.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [scaledResidueModFour, sub_self, zero_mul, zero_div] using hlimit

private theorem not_summable_primeRecipModFour :
    ¬ Summable primeRecipModFour := by
  intro hR
  have hQ : Summable nonprimeMangoldtModFour :=
    ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (3 : ZMod 4)
  have hbound : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), ∀ n : ℕ,
      ‖scaledResidueModFour x n‖ ≤
        primeRecipModFour n + nonprimeMangoldtModFour n := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx n
    exact scaledResidueModFour_bound hx n
  have hF : Tendsto (fun x : ℝ => ∑' n : ℕ, scaledResidueModFour x n)
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence
        (𝓕 := 𝓝[>] (1 : ℝ))
        (f := fun x : ℝ => fun n : ℕ => scaledResidueModFour x n)
        (g := fun _ : ℕ => (0 : ℝ))
        (bound := fun n : ℕ => primeRecipModFour n + nonprimeMangoldtModFour n)
        (hR.add hQ) scaledResidueModFour_tendsto hbound)
  have hunit : IsUnit (3 : ZMod 4) :=
    (ZMod.isUnit_iff_coprime 3 4).mpr (by norm_num)
  obtain ⟨C, hC⟩ :=
    ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound
      (q := 4) (a := (3 : ZMod 4)) hunit
  have hxlim : Tendsto (fun x : ℝ => x)
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hδlim : Tendsto (fun x : ℝ => x - 1)
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using hxlim.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ))
        (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)))
  have hlimit : Tendsto
      (fun x : ℝ => (∑' n : ℕ, scaledResidueModFour x n) + C * (x - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, zero_add] using hF.add (hδlim.const_mul C)
  have hlower : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      ((4 : ℕ).totient : ℝ)⁻¹ ≤
        (∑' n : ℕ, scaledResidueModFour x n) + C * (x - 1) := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
    have hδ : 0 < x - 1 := sub_pos.mpr hx.1
    have hraw := hC (x := x) ⟨hx.1, hx.2.le⟩
    have hm : ((4 : ℕ).totient : ℝ)⁻¹ ≤
        ((∑' n : ℕ,
          ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n /
            (n : ℝ) ^ x) + C) * (x - 1) :=
      (div_le_iff₀ hδ).mp (sub_le_iff_le_add.mp hraw)
    have hscale : (∑' n : ℕ, scaledResidueModFour x n) =
        (x - 1) * (∑' n : ℕ,
          ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n /
            (n : ℝ) ^ x) := by
      simp only [scaledResidueModFour, mul_div_assoc, tsum_mul_left]
    calc
      ((4 : ℕ).totient : ℝ)⁻¹ ≤
          ((∑' n : ℕ,
            ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n /
              (n : ℝ) ^ x) + C) * (x - 1) := hm
      _ = (∑' n : ℕ, scaledResidueModFour x n) + C * (x - 1) := by
        rw [hscale]
        ring
  have hle : ((4 : ℕ).totient : ℝ)⁻¹ ≤ 0 := ge_of_tendsto hlimit hlower
  have hpos : 0 < ((4 : ℕ).totient : ℝ)⁻¹ := by
    apply inv_pos.mpr
    exact_mod_cast (Nat.totient_pos.mpr (by norm_num : 0 < (4 : ℕ)))
  exact (not_le_of_gt hpos) hle

/-- The finite reciprocal-prime sums over primes congruent
to three modulo four are unbounded. This gives the divergence
used below, a weaker conclusion than the full asymptotic
formula for this residue class. No literature assumption
occurs in the theorem statement.
-/
theorem standard_prime_reciprocals_mod_four_divergence :
    LambertDigits.NumberFields.Quadratic.standardPrimeReciprocalsModFourDivergence := by
  classical
  intro C
  by_contra hC
  apply not_summable_primeRecipModFour
  refine summable_of_sum_le (c := C) primeRecipModFour_nonneg ?_
  intro u
  let P : Finset ℕ := u.filter (fun p => p.Prime ∧ p % 4 = 3)
  have hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3 := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hsum : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ C := by
    by_contra h
    exact hC ⟨P, hP, lt_of_not_ge h⟩
  simpa only [P, Finset.sum_filter, primeRecipModFour] using hsum

end LambertDigits.Additive.Assembly

#print axioms LambertDigits.Additive.Assembly.standard_prime_reciprocals_mod_four_divergence
