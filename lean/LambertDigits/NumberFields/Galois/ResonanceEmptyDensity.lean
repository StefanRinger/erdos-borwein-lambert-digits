import LambertDigits.NumberFields.Galois.ResonanceMarksMoments

/-! # The actual support intensity in the whole-height void field -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- All exceptional zero-valuations are retained in the exact coefficient. -/
theorem coeff_eq_power_mul_unitMark (n : ℕ) :
    d.factors.coeff n = (c : ℤ) ^ d.exponent n * d.unitMark n := by
  have hS : (∏ p ∈ d.factors.S₀, d.factors.H p (n.factorization p)) =
      (c : ℤ) ^ (∑ p ∈ d.factors.S₀, d.e p (n.factorization p)) *
        ∏ p ∈ d.factors.S₀, d.u p (n.factorization p) := by
    calc
      _ = ∏ p ∈ d.factors.S₀,
          (c : ℤ) ^ d.e p (n.factorization p) * d.u p (n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        simpa only [PartiallyActiveFactors.localFactor, if_pos hp] using
          d.factor p (d.factors.S₀_prime p hp) (n.factorization p)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hG : (∏ p ∈ n.factorization.support \ d.factors.S₀,
      d.factors.G p (n.factorization p)) =
      (c : ℤ) ^ (∑ p ∈ n.factorization.support \ d.factors.S₀, d.e p (n.factorization p)) *
        ∏ p ∈ n.factorization.support \ d.factors.S₀, d.u p (n.factorization p) := by
    calc
      _ = ∏ p ∈ n.factorization.support \ d.factors.S₀,
          (c : ℤ) ^ d.e p (n.factorization p) * d.u p (n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors
          (by simpa only [Nat.support_factorization] using (Finset.mem_sdiff.mp hp).1)
        simpa only [PartiallyActiveFactors.localFactor, if_neg (Finset.mem_sdiff.mp hp).2] using
          d.factor p hprime (n.factorization p)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  unfold PartiallyActiveFactors.coeff exponent unitMark
  rw [hS, hG, pow_add]
  ring

theorem coeff_ne_zero_iff_unitMark (n : ℕ) :
    d.factors.coeff n ≠ 0 ↔ d.unitMark n ≠ 0 := by
  have hc : (c : ℤ) ≠ 0 := by exact_mod_cast (by have := d.two_le_c; omega : c ≠ 0)
  rw [d.coeff_eq_power_mul_unitMark, mul_ne_zero_iff]
  constructor
  · exact And.right
  · intro h
    exact ⟨pow_ne_zero _ hc, h⟩

theorem supportIndicator_eq_phaseSum (r : ℕ) (v : ℤ × ℤ)
    (hred : v.2 % t = v.2) :
    (if v.1 ≠ 0 then (1 : ℝ) else 0) =
      ∑ φ ∈ Finset.range t,
        if d.residueMarkPredicate r 0 0 φ v then 1 else 0 := by
  have hcast : (d.phaseIndex v.2 : ℤ) = v.2 := (d.phaseIndex_cast v.2).trans hred
  have hiff (φ : ℕ) : d.residueMarkPredicate r 0 0 φ v ↔
      v.1 ≠ 0 ∧ d.phaseIndex v.2 = φ := by
    simp only [residueMarkPredicate, pow_zero, Nat.cast_one, Int.emod_one,
      Nat.cast_zero, true_and]
    constructor
    · rintro ⟨hU, hφ⟩
      exact ⟨hU, by exact_mod_cast hcast.trans hφ⟩
    · rintro ⟨hU, hφ⟩
      exact ⟨hU, hcast.symm.trans (by exact_mod_cast hφ)⟩
  simp_rw [hiff]
  by_cases hU : v.1 ≠ 0 <;> simp [hU, d.phaseIndex_lt]

theorem supportProportion_eq_phaseSum (r N : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.supportProportion d.factors.coeff N =
      ∑ φ ∈ Finset.range t,
        LambertDigits.Resonance.ZeroBlocks.predicateProportion
          (fun n => d.residueMarkPredicate r 0 0 φ (d.literalMarkLabel r n)) N := by
  unfold LambertDigits.Resonance.ZeroBlocks.supportProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  simp_rw [Finset.natCast_card_filter, d.coeff_ne_zero_iff_unitMark]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  exact d.supportIndicator_eq_phaseSum r (d.literalMarkLabel r n) (Int.emod_emod _ _)

theorem supportProportion_tendsto_phaseSum (r : ℕ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.supportProportion d.factors.coeff) atTop
      (𝓝 (∑ φ ∈ Finset.range t, d.classDensity r 0 0 φ)) := by
  have hh := tendsto_finsetSum (Finset.range t)
    (fun φ hφ => d.classProportion_tendsto r 0 0 φ)
  exact hh.congr' (Eventually.of_forall (fun N => (d.supportProportion_eq_phaseSum r N).symm))

theorem supportDensity_eq_phaseSum (r : ℕ) :
    d.supportDensity = ∑ φ ∈ Finset.range t, d.classDensity r 0 0 φ :=
  (d.supportProportion_tendsto_phaseSum r).liminf_eq

/-- The actual gcd support label, averaged with the original initial weights. -/
def initialClippedSupportMean (Y : ℝ) (a j : ℕ) : ℝ :=
  ∑ s : Fin (LambertDigits.Arithmetic.Model.PaperParameter.Q Y), LambertDigits.Arithmetic.Model.PaperParameter.initialWeight Y s *
    (if d.unitMark (Nat.gcd (LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a)
      (LambertDigits.Arithmetic.Model.coverIndex a s.val + j)) ≠ 0 then 1 else 0)

theorem initialClippedSupportMean_eq_phaseSum (Y : ℝ) (r a j : ℕ) :
    d.initialClippedSupportMean Y a j =
      ∑ φ ∈ Finset.range t, d.initialClippedClassMean Y r 0 0 φ a j := by
  unfold initialClippedSupportMean initialClippedClassMean
    LambertDigits.Binary.FiniteEncoding.initialLabelMean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.mul_sum]
  congr 1
  exact d.supportIndicator_eq_phaseSum r
    (d.clippedMarkLabel (LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a) r
      (LambertDigits.Arithmetic.Model.coverIndex a s.val + j)) (Int.emod_emod _ _)

/-- Uniformly in a≤D and every source location j, the support mean tends
to the genuine density δ of g, not to the intensity of an unfiltered field. -/
theorem initialClippedSupportMean_uniform (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, ∀ a : ℕ,
      0 < a → a ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y → ∀ j : ℕ,
        |d.initialClippedSupportMean Y a j - d.supportDensity| < ε := by
  intro ε hε
  have he : 0 < ε / ((t : ℝ) + 1) := div_pos hε (by positivity)
  have hall : ∀ᶠ Y : ℝ in atTop, ∀ φ ∈ Finset.range t, ∀ a : ℕ,
      0 < a → a ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y → ∀ j : ℕ,
      |d.initialClippedClassMean Y r 0 0 φ a j - d.classDensity r 0 0 φ| <
        ε / ((t : ℝ) + 1) :=
    (Finset.eventually_all _).mpr (fun φ hφ =>
      d.initialClippedClassMean_uniform r 0 0 φ _ he)
  filter_upwards [hall] with Y hY
  intro a ha haD j
  rw [d.initialClippedSupportMean_eq_phaseSum Y r a j, d.supportDensity_eq_phaseSum r,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ φ ∈ Finset.range t,
        |d.initialClippedClassMean Y r 0 0 φ a j - d.classDensity r 0 0 φ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _φ ∈ Finset.range t, ε / ((t : ℝ) + 1) :=
      Finset.sum_le_sum (fun φ hφ => (hY φ hφ a ha haD j).le)
    _ = (t : ℝ) * (ε / ((t : ℝ) + 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ < ε := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < (t : ℝ) + 1)).mpr
      nlinarith

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.coeff_eq_power_mul_unitMark
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.supportDensity_eq_phaseSum
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.initialClippedSupportMean_uniform
