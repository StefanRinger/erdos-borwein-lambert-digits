import LambertDigits.Resonance.ZeroBlocks.Closure
import LambertDigits.Resonance.ZeroBlocks.RealScales
import LambertDigits.Resonance.ZeroBlocks.IndependentLaws.NonNormal
import LambertDigits.Resonance.ZeroBlocks.LambertCollection
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.DensityClosure
import Mathlib.Data.Nat.Factorization.Basic
import LambertDigits.Resonance.ZeroBlocks.FilterCoefficients
import LambertDigits.Resonance.ZeroBlocks.SupportFilter
import LambertDigits.Resonance.ZeroBlocks.SupportDensityLimit
import Mathlib.Data.Nat.Totient
import LambertDigits.Resonance.ZeroBlocks.CoefficientsDecomposition
import LambertDigits.Resonance.ZeroBlocks.FilterSquares
import LambertDigits.Resonance.ZeroBlocks.MStarTail
import LambertDigits.Resonance.ZeroBlocks.AtomTests
import LambertDigits.Resonance.ZeroBlocks.Deterministic
import LambertDigits.Resonance.ZeroBlocks.CoefficientsFoundations
import LambertDigits.Resonance.ZeroBlocks.Growth
import LambertDigits.Resonance.ZeroBlocks.SupportEuler
import LambertDigits.Resonance.ZeroBlocks.MStarFirstException
import LambertDigits.Resonance.ZeroBlocks.SieveParameter
import LambertDigits.Resonance.ZeroBlocks.SieveVariable
import LambertDigits.Resonance.ZeroBlocks.ClassesError
import LambertDigits.Resonance.ZeroBlocks.ResidueClassesProbability

/-! The original proof bodies are grouped to reduce the number of separate imports.
-/

section MainTheorems

/-! # Section endpoints

The general coefficient theorem retains the explicit arithmetic
hypothesis `resonanceBound`. Standard frequency and exponential
comparisons are proved locally. The Lambert conclusion has no remaining
input: the base-four sieve adapter and the t≥3 argument are proved.
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Resonance.ZeroBlocks

/-- Integer-scale form of the full signed lower-frequency assertion. -/
theorem thm_zero_nat (hres : resonanceBound)
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : IsMStar (c ^ r) g) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
        lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L)) :=
  zero_block_input_of_bound hres c r t hc hr ht g hg ε hε

/-- Theorem with all real dyadic scales and the actual series α.
The same length threshold works for the signed and nonnegative versions.
-/
theorem thm_zero (hres : resonanceBound)
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : IsMStar (c ^ r) g) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
        realLowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          realLowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L)) := by
  simpa only [realLowerFrequency_eq] using thm_zero_nat hres hc hr ht hg hε

/-- Nonnormality from the actual two-sided zero-block frequency. -/
theorem non_normal (hres : resonanceBound)
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : IsMStar (c ^ r) g)
    (hδ : supportDensity g < Real.log (c ^ t : ℕ)) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (seriesValue (c ^ t) g) := by
  have hB : 2 ≤ c ^ t := le_trans hc (Nat.le_pow (by omega))
  obtain ⟨ε, hε, hlarge⟩ := exponential_comparison hB hδ
  obtain ⟨Lε, hLε⟩ := thm_zero_nat hres hc hr ht hg hε
  obtain ⟨L, hL, hL1, hgap⟩ :=
    ((eventually_ge_atTop Lε).and ((eventually_ge_atTop 1).and hlarge)).exists
  intro hnormal
  exact (not_lt_of_ge ((hLε L hL).1.trans
    (normal_lowerFrequency_zeroEvent_le hB hL1 hnormal))) hgap

/-- In particular, every resonant base at least three is covered. -/
theorem non_normal_from_three (hres : resonanceBound)
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hB : 3 ≤ c ^ t) {g : ℕ → ℤ} (hg : IsMStar (c ^ r) g) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (seriesValue (c ^ t) g) :=
  non_normal hres hc hr ht hg ((supportDensity_le_one g).trans_lt (one_lt_log_of_three_le hB))

/-- Resonance direction of Corollary, in common-power form.
-/
theorem corollary83_resonance (hres : resonanceBound)
    {a B c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ha : a = c ^ r) (hBpow : B = c ^ t) (hB : 3 ≤ B)
    {g : ℕ → ℤ} (hg : IsMStar a g) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) := by
  subst a
  subst B
  exact non_normal_from_three hres hc hr ht hB hg

/-- General support-filter consequence in base two. -/
theorem binary_filtered (hres : resonanceBound)
    {g : ℕ → ℤ} (hg : IsMStar 2 g) (hδ : supportDensity g ≤ 2 / 3) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 g) := by
  have h := non_normal hres (c := 2) (r := 1) (t := 1)
    (by decide) (by decide) (by decide)
    (by simpa using hg) (by simpa using hδ.trans_lt two_thirds_lt_log_two)
  simpa using h

/-- The full Lambert target, including base four, without an open input. -/
theorem lambert_resonant
    {t : ℕ} (ht : 2 ≤ t) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (2 ^ t) (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (2 ^ t)) :=
  lambert_resonant_without_assumptions ht

/-- The base-four contract. -/
theorem lambert_four_input : lambertFourInput := lambert_four_not_normal

/-- The all-resonant-Lambert contract. -/
theorem lambert_resonance_input : lambertResonanceInput :=
  fun _ ht => lambert_resonant ht

#print axioms thm_zero
#print axioms non_normal
#print axioms non_normal_from_three
#print axioms corollary83_resonance
#print axioms binary_filtered
#print axioms lambert_resonant
#print axioms lambert_four_input
#print axioms lambert_resonance_input

end LambertDigits.Resonance.ZeroBlocks

end 

end MainTheorems

section EulerEndpoint

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Resonance.ZeroBlocks

/-- Explicit Euler-product formulation, using the proved natural-density
identification rather than an additional density input. -/
theorem thm_zero_euler (hres : resonanceBound)
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarData (c ^ r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(eulerSupportDensity d + ε) * (L : ℝ)) ≤
        realLowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ d.coeff n) →
        Real.exp (-(eulerSupportDensity d + ε) * (L : ℝ)) ≤
          realLowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L)) := by
  have hg : IsMStar (c ^ r) d.coeff := ⟨d, fun _ _ => rfl⟩
  have heq := supportDensity_eq_euler d (fun _ _ => rfl)
  simpa only [heq] using thm_zero hres hc hr ht hg hε

#print axioms thm_zero_euler
end LambertDigits.Resonance.ZeroBlocks

end 

end EulerEndpoint

section ResonanceBasis

/-!
# Multiplicative dependence and the resonance corollary

The factorization argument reducing dependent positive integers to powers
of a common integer is already in Mathlib. This file exposes the positive
base and exponent conditions needed by the resonance endpoint.
-/

namespace LambertDigits.Resonance.ZeroBlocks

/-- Equality of nontrivial powers gives the common-power form used in the relevant section.
-/
theorem common_power_of_equal_powers {a B u v : ℕ}
    (ha : 2 ≤ a) (hB : 2 ≤ B) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hpow : a ^ u = B ^ v) :
    ∃ c r t : ℕ, 2 ≤ c ∧ 1 ≤ r ∧ 1 ≤ t ∧ a = c ^ r ∧ B = c ^ t := by
  obtain ⟨c, hca, hcB⟩ := Nat.exists_eq_pow_of_pow_eq_pow
    (Or.inl (by omega : u ≠ 0)) hpow
  let r := v / Nat.gcd u v
  let t := u / Nat.gcd u v
  change a = c ^ r at hca
  change B = c ^ t at hcB
  have hr : 1 ≤ r := by
    by_contra hn
    have hz : r = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, pow_zero] at hca
    omega
  have ht : 1 ≤ t := by
    by_contra hn
    have hz : t = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, pow_zero] at hcB
    omega
  have hc : 2 ≤ c := by
    by_contra hn
    have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with hc0 | hc1
    · rw [hc0, zero_pow (Nat.ne_of_gt hr)] at hca
      omega
    · rw [hc1, one_pow] at hca
      omega
  exact ⟨c, r, t, hc, hr, ht, hca, hcB⟩

/-- Corollary, resonance direction without a supplied common base.
-/
theorem corollary83_multiplicative_dependent (hres : resonanceBound)
    {a B : ℕ} (ha : 2 ≤ a) (hB : 3 ≤ B) {g : ℕ → ℤ} (hg : IsMStar a g)
    (hdep : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ a ^ u = B ^ v) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) := by
  obtain ⟨u, v, hu, hv, hpow⟩ := hdep
  obtain ⟨c, r, t, hc, hr, ht, hca, hcB⟩ :=
    common_power_of_equal_powers ha (by omega) hu hv hpow
  exact corollary83_resonance hres hc hr ht hca hcB hB hg

#print axioms common_power_of_equal_powers
#print axioms corollary83_multiplicative_dependent

end LambertDigits.Resonance.ZeroBlocks

end ResonanceBasis

section Corollaries

/-! # The literal support filters in Corollary

All nonnormality conclusions here retain the general resonance input.
The coefficient membership proofs and finite support-density computations
are separate from that input. In particular μ²τ is not confused with the
Lambert series having squarefree summation indices.
-/

noncomputable section
open Filter Finset
open scoped Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

/-- The two prime-square exclusions give the required density upper bound. -/
theorem squarefreeTau_supportDensity_le_two_thirds :
    supportDensity squarefreeTauCoefficients ≤ 2 / 3 := by
  apply supportDensity_le_two_thirds_of_square_filter
  intro n _ hn
  exact squarefreeTau_support_four_nine n hn

theorem coprimeTau_ne_zero_iff {q n : ℕ} (hn : 0 < n) :
    coprimeTauCoefficients q n ≠ 0 ↔ Nat.Coprime n q := by
  unfold coprimeTauCoefficients
  split_ifs with hc
  · exact ⟨fun _ => hc, fun _ => tauCoefficients_ne_zero hn⟩
  · exact ⟨fun h => (h rfl).elim, fun h => (hc h).elim⟩

/-- Natural density of the literal coprimality support, for every positive
modulus, computed from one period rather than an assumed Euler identity. -/
theorem coprimeTau_supportProportion_tendsto {q : ℕ} (hq : 0 < q) :
    Tendsto (supportProportion (coprimeTauCoefficients q)) atTop
      (𝓝 ((Nat.totient q : ℝ) / q)) := by
  have hper : ∀ n : ℕ, Nat.Coprime q (n + q) ↔ Nat.Coprime q n :=
    fun _ => Nat.coprime_add_self_right
  have h := predicateProportion_tendsto_of_periodic
    (fun n => Nat.Coprime q n) hq hper
  have hfun : supportProportion (coprimeTauCoefficients q) =
      predicateProportion (fun n => Nat.Coprime q n) := by
    funext N
    have hset : (Ioc 0 N).filter (fun n => coprimeTauCoefficients q n ≠ 0) =
        (Ioc 0 N).filter (fun n => Nat.Coprime q n) := by
      apply filter_congr
      intro n hn
      exact (coprimeTau_ne_zero_iff (mem_Ioc.mp hn).1).trans Nat.coprime_comm
    unfold supportProportion predicateProportion
    convert congrArg (fun s : Finset ℕ => (s.card : ℝ) / (N : ℝ)) hset using 1 <;> congr
  have hmean : predicateResidueDensity (fun n => Nat.Coprime q n) q =
      (Nat.totient q : ℝ) / q := by
    unfold predicateResidueDensity
    rw [Nat.totient_eq_card_coprime]
    congr
  rw [hfun]
  rw [hmean] at h
  exact h

theorem coprimeTau_supportDensity {q : ℕ} (hq : 0 < q) :
    supportDensity (coprimeTauCoefficients q) = (Nat.totient q : ℝ) / q :=
  supportDensity_eq_of_tendsto (coprimeTau_supportProportion_tendsto hq)

/-- First series of Corollary: the actual Möbius-square coefficient filter.
-/
theorem corollary104_mobius_square (hres : resonanceBound) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 squarefreeTauCoefficients) :=
  binary_filtered hres squarefreeTauCoefficients_isMStar
    squarefreeTau_supportDensity_le_two_thirds

/-- General coprimality-filter form of Corollary.
-/
theorem corollary104_coprime (hres : resonanceBound)
    {q : ℕ} (hq : 0 < q) (hdensity : (Nat.totient q : ℝ) / q < Real.log 2) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 (coprimeTauCoefficients q)) := by
  have hg := coprimeTauCoefficients_isMStar hq
  have hδ : supportDensity (coprimeTauCoefficients q) < Real.log 2 := by
    rw [coprimeTau_supportDensity hq]
    exact hdensity
  simpa only [pow_one] using non_normal hres (c := 2) (r := 1) (t := 1)
    (by decide) (by decide) (by decide) (by simpa using hg) (by simpa using hδ)

/-- Odd-index divisor series, retaining the exact actual real-number series. -/
theorem corollary104_odd (hres : resonanceBound) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 (coprimeTauCoefficients 2)) := by
  apply corollary104_coprime hres (by decide : 0 < 2)
  have hlog := two_thirds_lt_log_two
  norm_num [Nat.totient_two]
  linarith

/-- Divisor series restricted to indices not divisible by three. -/
theorem corollary104_three_dvd_non (hres : resonanceBound) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 (coprimeTauCoefficients 3)) := by
  apply corollary104_coprime hres (by decide : 0 < 3)
  simpa only [Nat.totient_prime (by decide : Nat.Prime 3), Nat.reduceSub,
    Nat.cast_ofNat] using two_thirds_lt_log_two

/-- The general filtered conclusion written as the literal restricted sum. -/
theorem corollary104_series (hres : resonanceBound)
    {q : ℕ} (hq : 0 < q) (hdensity : (Nat.totient q : ℝ) / q < Real.log 2) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2
      (∑' n : {n : ℕ+ // Nat.Coprime (n : ℕ) q},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ)) := by
  simpa only [seriesValue_coprimeTau_eq, Nat.cast_ofNat] using
    corollary104_coprime hres hq hdensity

#print axioms squarefreeTau_supportDensity_le_two_thirds
#print axioms coprimeTau_supportDensity
#print axioms corollary104_mobius_square
#print axioms corollary104_coprime
#print axioms corollary104_series

end LambertDigits.Resonance.ZeroBlocks

end 

end Corollaries

section Endpoints

/-! The general quantitative conclusion keeps the unfinished new arithmetic
input explicit. Support density, coefficient membership, the literal
signed-series/tail bridges and frequency comparisons are proved.
The Lambert input has been discharged, including the base-four case.
-/

#print axioms LambertDigits.Resonance.ZeroBlocks.thm_zero
#print axioms LambertDigits.Resonance.ZeroBlocks.thm_zero_euler
#print axioms LambertDigits.Resonance.ZeroBlocks.non_normal
#print axioms LambertDigits.Resonance.ZeroBlocks.lambert_resonant
#print axioms LambertDigits.Resonance.ZeroBlocks.support_density_formula
#print axioms LambertDigits.Resonance.ZeroBlocks.supportDensity_eq_euler
#print axioms LambertDigits.Resonance.ZeroBlocks.supportDensity_truncated_error
#print axioms LambertDigits.Resonance.ZeroBlocks.corollary83_multiplicative_dependent
#print axioms LambertDigits.Resonance.ZeroBlocks.corollary104_mobius_square
#print axioms LambertDigits.Resonance.ZeroBlocks.corollary104_series
#print axioms LambertDigits.Resonance.ZeroBlocks.exists_absoluteTail_exponent

end Endpoints

section BasisAudit

#check @LambertDigits.Resonance.ZeroBlocks.thm_zero
#check @LambertDigits.Resonance.ZeroBlocks.non_normal
#check @LambertDigits.Resonance.ZeroBlocks.non_normal_from_three
#check @LambertDigits.Resonance.ZeroBlocks.lambert_resonant
#check @LambertDigits.Resonance.ZeroBlocks.normal_dyadic_boundary_words
#check @LambertDigits.Resonance.ZeroBlocks.normal_lowerFrequency_zeroEvent_le
#check @LambertDigits.Resonance.ZeroBlocks.realLowerFrequency_eq
#check @LambertDigits.Resonance.ZeroBlocks.rare_core_test_comparison
#check @LambertDigits.Resonance.ZeroBlocks.exponential_comparison
#print axioms LambertDigits.Resonance.ZeroBlocks.thm_zero
#print axioms LambertDigits.Resonance.ZeroBlocks.non_normal
#print axioms LambertDigits.Resonance.ZeroBlocks.lambert_resonant
#print axioms LambertDigits.Resonance.ZeroBlocks.normal_dyadic_boundary_words
#print axioms LambertDigits.Resonance.ZeroBlocks.realLowerFrequency_eq
#print axioms LambertDigits.Resonance.ZeroBlocks.rare_core_test_comparison
#print axioms LambertDigits.Resonance.ZeroBlocks.exponential_comparison

#check @LambertDigits.Resonance.ZeroBlocks.scaled_seriesValue_eq_integer_add_tail
#check @LambertDigits.Resonance.ZeroBlocks.zero_event_of_finite_partition
#check @LambertDigits.Resonance.ZeroBlocks.nearestIntDist_exists_integer
#print axioms LambertDigits.Resonance.ZeroBlocks.scaled_seriesValue_eq_integer_add_tail
#print axioms LambertDigits.Resonance.ZeroBlocks.zero_event_of_finite_partition
#print axioms LambertDigits.Resonance.ZeroBlocks.nearestIntDist_exists_integer

#check @LambertDigits.Resonance.ZeroBlocks.summable_seriesTerms
#check @LambertDigits.Resonance.ZeroBlocks.eulerSupportDensity_pos
#print axioms LambertDigits.Resonance.ZeroBlocks.summable_seriesTerms
#print axioms LambertDigits.Resonance.ZeroBlocks.eulerSupportDensity_pos

#check @LambertDigits.Resonance.ZeroBlocks.thm_zero_euler
#check @LambertDigits.Resonance.ZeroBlocks.support_density_formula
#check @LambertDigits.Resonance.ZeroBlocks.supportDensity_eq_euler
#check @LambertDigits.Resonance.ZeroBlocks.supportDensity_truncated_error
#check @LambertDigits.Resonance.ZeroBlocks.corollary83_multiplicative_dependent
#check @LambertDigits.Resonance.ZeroBlocks.corollary104_mobius_square
#check @LambertDigits.Resonance.ZeroBlocks.corollary104_series
#check @LambertDigits.Resonance.ZeroBlocks.exists_absoluteTail_exponent

end BasisAudit

section SupplementaryAudit

/-! Exact public output for the already separately verified proof steps. -/

#check @LambertDigits.Resonance.ZeroBlocks.exists_x1_exponent
#check @LambertDigits.Resonance.ZeroBlocks.squared_sieve_level
#check @LambertDigits.Resonance.ZeroBlocks.resonance_sieve_epsilon
#check @LambertDigits.Resonance.ZeroBlocks.offsets_incongruent
#check @LambertDigits.Resonance.ZeroBlocks.sieve_window_variable_density
#check @LambertDigits.Resonance.ZeroBlocks.class_good_mass_explicit
#check @LambertDigits.Resonance.ZeroBlocks.mean_supportedFiniteHitKernel_le_of_height_mean
#check @LambertDigits.Resonance.ZeroBlocks.mean_supportedFiniteTailKernel_le_one

#print axioms LambertDigits.Resonance.ZeroBlocks.exists_x1_exponent
#print axioms LambertDigits.Resonance.ZeroBlocks.squared_sieve_level
#print axioms LambertDigits.Resonance.ZeroBlocks.resonance_sieve_epsilon
#print axioms LambertDigits.Resonance.ZeroBlocks.offsets_incongruent
#print axioms LambertDigits.Resonance.ZeroBlocks.sieve_window_variable_density
#print axioms LambertDigits.Resonance.ZeroBlocks.class_good_mass_explicit
#print axioms LambertDigits.Resonance.ZeroBlocks.mean_supportedFiniteHitKernel_le_of_height_mean
#print axioms LambertDigits.Resonance.ZeroBlocks.mean_supportedFiniteTailKernel_le_one

end SupplementaryAudit
