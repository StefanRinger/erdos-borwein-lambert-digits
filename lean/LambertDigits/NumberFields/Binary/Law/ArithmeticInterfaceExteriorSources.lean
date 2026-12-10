import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ResonanceEmptyRecovery
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairWindows
import LambertDigits.Additive.Model.TFirstMoment
import LambertDigits.Additive.Model.TameOutsideSourcesHalf
import LambertDigits.Arithmetic.Model.MinusOutsideSources

/-! # Right exterior sources from the actual Ω-majorant

The full exponential data function need not be additive, nor is its
natural-number division treated as additive. Only the existing
majorant for E and the existing Ω-moment are used.
-/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem exponent_le_omega_multiple {C n : ℕ}
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hn : 2 ≤ n) :
    d.exponent n ≤ C * ArithmeticFunction.cardFactors n := by
  have hΩ : (1 : ℝ) ≤ ArithmeticFunction.cardFactors n := by
    exact_mod_cast (ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega : 1 < n))
  have hh := d.exponent_le_initial_add_Omega n
  have hA := mul_le_mul_of_nonneg_left hΩ (Nat.cast_nonneg d.initialExponent)
  have hmult := mul_le_mul_of_nonneg_right hC
    (Nat.cast_nonneg (ArithmeticFunction.cardFactors n))
  exact_mod_cast (show (d.exponent n : ℝ) ≤ (C : ℝ) * ArithmeticFunction.cardFactors n by nlinarith)

theorem eventually_twice_exponent_le (C : ℕ) (hC : d.C ≤ C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 2 * d.exponent n ≤ n := by
  have hlim : Tendsto (fun n : ℕ => (C + 1 : ℝ) *
      ((Nat.log 2 n + d.initialExponent : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      (LambertDigits.Additive.Model.natLog_add_div_tendsto_zero d.initialExponent).const_mul (C + 1 : ℝ)
  have he : ∀ᶠ n : ℕ in atTop, 2 * d.exponent n ≤ n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hratio
    have hE := d.exponent_le_natLog hC (by omega : n ≠ 0)
    have hE' : d.exponent n ≤ (C + 1) * (Nat.log 2 n + d.initialExponent) := by
      nlinarith
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hh := (div_le_iff₀ hnR).mp hratio
    have hER : (d.exponent n : ℝ) ≤ (C + 1 : ℝ) * (Nat.log 2 n + d.initialExponent : ℕ) := by
      exact_mod_cast hE'
    exact_mod_cast (show (2 : ℝ) * d.exponent n ≤ n by linarith)
  exact eventually_atTop.mp he

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def omegaMajorant (C n : ℕ) : ℕ := C * ArithmeticFunction.cardFactors n

theorem omegaMajorant_additive (C : ℕ) : LambertDigits.Additive.Model.additive (omegaMajorant C) := by
  intro m n hm hn hc
  simp only [omegaMajorant, ArithmeticFunction.cardFactors_mul hm hn, Nat.mul_add]

theorem omegaMajorant_prime_power (C p v : ℕ) (hp : p.Prime) :
    omegaMajorant C (p ^ v) = C * v := by
  simp only [omegaMajorant, ArithmeticFunction.cardFactors_apply_prime_pow hp]

theorem outerHit_source (r C n₀ m L x₀ ell x U : ℕ)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C)
    (hhalf : ∀ q : ℕ, n₀ ≤ q → 2 * d.exponent q ≤ q)
    (hm0 : n₀ ≤ m) (hL0 : 1 ≤ L) (hx : x ∈ Ioc x₀ ell)
    (hL : ell + x₀ ≤ L) (hU : 2 * (m + ell) ≤ U)
    (h : outerHit d r m L x) :
    ∃ q ∈ outsideSources (omegaMajorant C) U x₀,
      (d.height r q).toNat = m + x := by
  obtain ⟨q, hq, hnot, hu, hland⟩ := h
  have hh : d.height r q ≤ (q : ℤ) := sub_le_self _ (Int.natCast_nonneg _)
  have hqm : m + x ≤ q := by rw [hland] at hh; exact_mod_cast hh
  have hright : m + L < q := by
    by_contra hh
    apply hnot
    exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hx).1; omega, by omega⟩
  have hq0 : n₀ ≤ q := by omega
  have hhalfq := hhalf q hq0
  have hdiv : d.exponent q / r ≤ d.exponent q := Nat.div_le_self _ _
  have hqU : q ≤ U := by
    have hqHeight : q ≤ 2 * (m + x) := by
      unfold PartiallyActiveData.height at hland
      push_cast at hland
      omega
    have hxell := (mem_Ioc.mp hx).2
    omega
  have hE : x₀ < d.exponent q := by
    have hxell := (mem_Ioc.mp hx).2
    unfold PartiallyActiveData.height at hland
    push_cast at hland
    omega
  have hmajor := d.exponent_le_omega_multiple hC (by omega : 2 ≤ q)
  refine ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hqU⟩, hE.trans_le hmajor⟩, ?_⟩
  rw [hland]
  simp only [Int.toNat_natCast]

theorem probe_start_lower {Y η : ℝ} (hY : 0 ≤ Y) {a n : ℕ}
    (ha : a ∈ words Y η) (hn : n ∈ probe Y) : Y < (coverIndex a n : ℝ) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast dilations_pos ha
  have haD : (a : ℝ) ≤ D Y := by exact_mod_cast dilations_le ha
  have hn' : N Y < (n : ℝ) := (Nat.floor_lt (by unfold N; positivity)).mp (mem_Ioc.mp hn).1
  have hYdiv : Y < (n : ℝ) / a := by
    apply (lt_div_iff₀ ha0).mpr
    unfold N at hn'
    nlinarith
  exact hYdiv.trans_le (Nat.le_ceil _)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
