import LambertDigits.Partial.OriginalPairs
import LambertDigits.NumberFields.Galois.ResonanceArithmetic
import LambertDigits.Additive.Model.TameSourceWidth
import LambertDigits.Binary.ProxyDistantPairs

/-!
# Uniform large-gap error for the original partially active exponent

The exceptional initial exponent is absorbed into a fixed natural
Omega-majorant only at sources n >= 2.  This condition follows from the
literal dyadic source when its real scale is at least one.  The original
unmarked exponential Omega tail and its vanishing rate are reused.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open LambertDigits.Binary.ProxyDistantPairs
open scoped BigOperators Topology Classical

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
a fixed natural majorant that includes all exceptional valuation-zero factors.
-/
def originalExponentFactor : ℕ := d.initialExponent + ⌈d.C⌉₊

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem).
-/
theorem originalExponentFactorPositive : 0 < originalExponentFactor d := by
  have hC : (1 : ℝ) ≤ (⌈d.C⌉₊ : ℝ) := d.one_le_C.trans (Nat.le_ceil d.C)
  have hCnat : 1 ≤ ⌈d.C⌉₊ := by exact_mod_cast hC
  unfold originalExponentFactor
  omega

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the actual original exponent is bounded by the full Omega at every source n >= 2.
-/
theorem originalExponentLeFactorOmega {n : ℕ} (hn : 2 ≤ n) :
    d.exponent n ≤ originalExponentFactor d * OmegaIn Set.univ n := by
  have hΩ : 1 ≤ ArithmeticFunction.cardFactors n :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
  have hΩR : (1 : ℝ) ≤ ArithmeticFunction.cardFactors n := by exact_mod_cast hΩ
  have hE := d.exponent_le_initial_add_Omega n
  have hC := Nat.le_ceil d.C
  have hA := Nat.cast_nonneg (α := ℝ) d.initialExponent
  have hΩ0 := Nat.cast_nonneg (α := ℝ) (ArithmeticFunction.cardFactors n)
  rw [OmegaIn_univ_eq_cardFactors]
  have hh : (d.exponent n : ℝ) ≤
      (d.initialExponent + (⌈d.C⌉₊ : ℝ)) * ArithmeticFunction.cardFactors n := by
    nlinarith
  change d.exponent n ≤ (d.initialExponent + ⌈d.C⌉₊) * ArithmeticFunction.cardFactors n
  exact_mod_cast hh

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
a true collision forces its positive gap below the later source exponent.
-/
theorem originalCollisionGapLe {r p q : ℕ} (hr : 0 < r) (hpq : p < q)
    (heq : (d.exponent q : ℤ) - d.exponent p =
      (r : ℤ) * ((q : ℤ) - p)) : q - p ≤ d.exponent q := by
  have hrI : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hgapI : (0 : ℤ) ≤ (q : ℤ) - p := by omega
  have hmul := le_mul_of_one_le_left hgapI hrI
  have hE : (0 : ℤ) ≤ d.exponent p := by positivity
  have hh : (q : ℤ) ≤ (p : ℤ) + d.exponent q := by nlinarith
  have hhN : q ≤ p + d.exponent q := by exact_mod_cast hh
  omega

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
only logarithmically many earlier sources can collide with a fixed source.
-/
theorem originalEarlierPartnersCardLe {r : ℕ} (hr : 0 < r)
    (S : Finset ℕ) (N q : ℕ) (hq : 2 ≤ q) (hqN : q ≤ N) :
    (S.filter fun p => p < q ∧ (d.exponent q : ℤ) - d.exponent p =
      (r : ℤ) * ((q : ℤ) - p)).card ≤ originalExponentFactor d * Nat.log 2 N := by
  have hE : d.exponent q ≤ originalExponentFactor d * Nat.log 2 N :=
    (originalExponentLeFactorOmega d hq).trans (Nat.mul_le_mul_left _ (by
      rw [OmegaIn_univ_eq_cardFactors]
      exact (LambertDigits.Additive.Model.cardFactors_le_natLog (by omega : q ≠ 0)).trans
        (Nat.log_mono_right hqN)))
  have hsub : (S.filter fun p => p < q ∧ (d.exponent q : ℤ) - d.exponent p =
      (r : ℤ) * ((q : ℤ) - p)) ⊆ Ico (q - originalExponentFactor d * Nat.log 2 N) q := by
    intro p hp
    obtain ⟨_, hpq, heq⟩ := mem_filter.mp hp
    have hd := originalCollisionGapLe d hr hpq heq
    exact mem_Ico.mpr ⟨by omega, hpq⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
large original gaps are supported on the actual full-Omega tail.
-/
theorem originalFarPairsCardLe {r : ℕ} (hr : 0 < r)
    (S : Finset ℕ) (N K : ℕ) (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ N) :
    (originalFarPairs d r S K).card ≤
      ((S.filter fun n => K / originalExponentFactor d < OmegaIn Set.univ n).card) *
        (originalExponentFactor d * Nat.log 2 N) := by
  have he : (originalFarPairs d r S K).card = ∑ q ∈ S,
      (S.filter fun p => p < q ∧ (d.exponent q : ℤ) - d.exponent p =
        (r : ℤ) * ((q : ℤ) - p) ∧ K < q - p).card := by
    simp only [originalFarPairs, card_filter, sum_product]
    rw [sum_comm]
  rw [he]
  calc
    _ ≤ ∑ q ∈ S, if K / originalExponentFactor d < OmegaIn Set.univ q then
        originalExponentFactor d * Nat.log 2 N else 0 := by
      apply sum_le_sum
      intro q hq
      by_cases hbad : K / originalExponentFactor d < OmegaIn Set.univ q
      · rw [if_pos hbad]
        refine (card_le_card ?_).trans
          (originalEarlierPartnersCardLe d hr S N q (hS q hq).1 (hS q hq).2)
        intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
          (mem_filter.mp hp).2.2.1⟩
      · rw [if_neg hbad]
        apply Nat.le_zero.mpr
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro p hp
        have hh := (mem_filter.mp hp).2
        have hgap := originalCollisionGapLe d hr hh.1 hh.2.1
        have hΩ := originalExponentLeFactorOmega d (hS q hq).1
        have hsmall := Nat.mul_le_mul_left (originalExponentFactor d) (Nat.le_of_not_gt hbad)
        have hdiv := Nat.mul_div_le K (originalExponentFactor d)
        omega
    _ = _ := by simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul]

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the existing Omega moment controls the original unbounded pair tail.
-/
theorem originalFarPairsMomentLe {r : ℕ} (hr : 0 < r)
    (S : Finset ℕ) (N K : ℕ) (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ N)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((originalFarPairs d r S K).card : ℝ) ≤
      (originalExponentFactor d : ℝ) * (Nat.log 2 N : ℝ) *
        z ^ (-((K / originalExponentFactor d : ℕ) : ℝ)) * (N : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hcard : ((originalFarPairs d r S K).card : ℝ) ≤
      ((S.filter fun n => K / originalExponentFactor d < OmegaIn Set.univ n).card : ℝ) *
        ((originalExponentFactor d : ℝ) * (Nat.log 2 N : ℝ)) := by
    exact_mod_cast originalFarPairsCardLe d hr S N K hS
  have htail := mul_le_mul_of_nonneg_right
    (omega_exception_card_le S N (K / originalExponentFactor d)
      (fun n hn => ⟨by have := (hS n hn).1; omega, (hS n hn).2⟩) hz1 hz2)
    (mul_nonneg (Nat.cast_nonneg (originalExponentFactor d)) (Nat.cast_nonneg (Nat.log 2 N)))
  exact hcard.trans (by convert htail using 1 <;> ring)

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
normalization remains at the original real source scale.
-/
def originalFarMean (r : ℕ) (X u : ℝ) : ℝ :=
  ((originalFarPairs d r (LambertDigits.Arithmetic.Model.sample u) (H X)).card : ℝ) / u

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the already established exponential rate bounds the original far-pair count.
-/
theorem originalFarMeanLe {r : ℕ} (hr : 0 < r) {X u : ℝ} (hu : 1 ≤ u) (huX : u ≤ X) :
    originalFarMean d r X u ≤ farError (originalExponentFactor d) X := by
  have hu0 : 0 < u := by linarith
  let S : Finset ℕ := LambertDigits.Arithmetic.Model.sample u
  let N : ℕ := ⌊2 * u⌋₊
  have hfloor : 1 ≤ ⌊u⌋₊ := by exact (Nat.one_le_floor_iff u).mpr hu
  have hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ N := by
    intro n hn
    have hh := mem_Ioc.mp hn
    exact ⟨by omega, hh.2⟩
  have hN : 1 ≤ N := by
    have hh := Nat.floor_mono (show (1 : ℝ) ≤ 2 * u by linarith)
    simpa only [Nat.floor_one] using hh
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNle : (N : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (2 * X) :=
    (Real.natLog_le_logb N 2).trans
      (Real.logb_le_logb_of_le (by norm_num) hNpos (by linarith))
  have hlog0 : 0 ≤ Real.logb 2 (2 * X) := Real.logb_nonneg (by norm_num) (by linarith)
  have hpsum : (∑ p ∈ N.primesLE, (p : ℝ)⁻¹) ≤ primeReciprocal (3 * X) := by
    change primeReciprocal (2 * u) ≤ primeReciprocal (3 * X)
    exact prime_reciprocal_mono_far (by linarith)
  have hexp : Real.exp (((3 / 2 : ℝ) - 1) *
      ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError (3 / 2)) ≤
      Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz0 : 0 ≤ (3 / 2 : ℝ) ^ (-((H X / originalExponentFactor d : ℕ) : ℝ)) :=
    Real.rpow_nonneg (by norm_num) _
  have hfirst := mul_le_mul_of_nonneg_left hlog
    (Nat.cast_nonneg (originalExponentFactor d) : (0 : ℝ) ≤ originalExponentFactor d)
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hfirst hz0) hNle
    (Nat.cast_nonneg N) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog0) hz0)
  have hnum := mul_le_mul hmul hexp (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog0) hz0)
      (by positivity : 0 ≤ 2 * u))
  have hpairs := originalFarPairsMomentLe d hr S N (H X) hS
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  calc
    originalFarMean d r X u ≤
        ((originalExponentFactor d : ℝ) * (Nat.log 2 N : ℝ) *
          (3 / 2 : ℝ) ^ (-((H X / originalExponentFactor d : ℕ) : ℝ)) *
          (N : ℝ) * Real.exp (((3 / 2 : ℝ) - 1) *
            ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hpairs hu0.le
    _ ≤ ((originalExponentFactor d : ℝ) * Real.logb 2 (2 * X) *
          (3 / 2 : ℝ) ^ (-((H X / originalExponentFactor d : ℕ) : ℝ)) *
          (2 * u) * Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hnum hu0.le
    _ = farError (originalExponentFactor d) X := by unfold farError; field_simp

/-- Paper: eq:res-pair-fourier (Equation C.5; Theorem),
the original pair tail vanishes uniformly at every inner real source scale.
-/
theorem originalFarMeanUniform {r : ℕ} (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X, originalFarMean d r X u ≤ ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (farError_tendsto (originalExponentFactorPositive d)).eventually (ge_mem_nhds hε)] with X hX hb
  intro u hu
  exact (originalFarMeanLe d hr ((Real.one_le_sqrt.mpr hX).trans hu.1) hu.2).trans hb

end LambertDigits.Partial
