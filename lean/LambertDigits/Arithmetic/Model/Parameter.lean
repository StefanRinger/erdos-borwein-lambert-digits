import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# The concrete paper parameters in the unmarked plus case

Paper: `eq:arith-parameters` (B.26).
Here r=t=C=1 and A₀=0, hence K=16. The definitions are total;
positivity and size conditions are explicitly assumed in later theorems
or established beyond a threshold.

The dilation set is fixed separately in `Array.lean`, before the lists
are formed. This module introduces no second dilation definition.
-/

namespace LambertDigits.Arithmetic.Model.PaperParameter

open Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- λ = log log Y. -/
def lambda (Y : ℝ) : ℝ := Real.log (Real.log Y)

/-- ν = log λ. -/
def nu (Y : ℝ) : ℝ := Real.log (lambda Y)

/-- The integer upper bound for dilations. -/
def D (Y : ℝ) : ℕ := ⌊Real.exp (Real.sqrt (nu Y))⌋₊

/-- The sample scale N=DY. -/
def N (Y : ℝ) : ℝ := (D Y : ℝ) * Y

/-- The word length before boundary losses. -/
def ell (Y : ℝ) : ℕ := ⌊lambda Y ^ 2⌋₊

/-- The fixed boundary factor is ceil(8C/r)+8=16. -/
def K : ℕ := 16

/-- The symmetric boundary margin. -/
def x0 (Y : ℝ) : ℕ := ⌈(K : ℝ) * lambda Y⌉₊

/-- The number of source positions read per word. -/
def LPrime (Y : ℝ) : ℕ := ell Y + x0 Y

/-- The upper endpoint of the middle prime window. -/
def meanUpperBound (Y : ℝ) : ℝ := (N Y) ^ ((lambda Y ^ 4)⁻¹)

/-- The rounded lower endpoint of the middle prime window. -/
def P (Y : ℝ) : ℕ := ⌈lambda Y ^ 12⌉₊

/-- The p-adic exponent bound in the initial modulus. -/
def exponentQ (Y : ℝ) (p : ℕ) : ℕ := ⌈30 * nu Y / Real.log p⌉₊

/-- The enlarged initial modulus. -/
def Q (Y : ℝ) : ℕ := ∏ p ∈ (P Y).primesLE, p ^ exponentQ Y p

/-- The fixed small-prime part is gcd(Q,s+t). This also realizes the capped
valuations correctly when s+t=0: gcd(Q,0)=Q. -/
def smallPartial (Y : ℝ) (s : Fin (Q Y)) (t : ℕ) : ℕ :=
  Nat.gcd (Q Y) (s.val + t)

/-- The common cap for the remainder field and the small-prime part. -/
def w (Y : ℝ) : ℕ := ⌈nu Y ^ 2⌉₊

/-- The real deletion threshold for word multiplicity. -/
def m1 (Y : ℝ) : ℝ := (nu Y) ^ (3 / 4 : ℝ)

/-- The real deletion threshold for small prime factors counted with multiplicity. -/
def B1 (Y : ℝ) : ℝ := (Real.log (2 + nu Y)) ^ 2

/-- All candidate offsets, including the right endpoint. -/
def candidates (Y : ℝ) : Finset ℕ := range (D Y * (LPrime Y + 1) + 1)

/-- The full arithmetic sample interval. -/
def probe (Y : ℝ) : Finset ℕ := Ioc ⌊N Y⌋₊ ⌊2 * N Y⌋₊

/-- The sample in a previously selected residue class modulo Q. -/
def classSample (Y : ℝ) (s : Fin (Q Y)) : Finset ℕ :=
  (probe Y).filter fun n => n % Q Y = s.val

/-- The original uniform class weights are retained under deletions. -/
def initialWeight (Y : ℝ) (_s : Fin (Q Y)) : ℝ := (Q Y : ℝ)⁻¹

/-- The conditional uniform sample; for an empty class this is only the zero function.
Nonemptiness is required before it is used as a probability law. -/
def sampleWeight (Y : ℝ) (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  if n ∈ classSample Y s then ((classSample Y s).card : ℝ)⁻¹ else 0

/-- The two-stage arithmetic sample on natural sources. -/
def totalWeight (Y : ℝ) (n : ℕ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s * sampleWeight Y s n

@[simp] theorem K_eq : K = 16 := rfl

@[simp] theorem LPrime_eq (Y : ℝ) : LPrime Y = ell Y + x0 Y := rfl

theorem D_pos (Y : ℝ) : 0 < D Y := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)

theorem Q_pos (Y : ℝ) : 0 < Q Y := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.mem_primesLE.mp hp).2.pos _

theorem dvd_small_partial (Y : ℝ) (s : Fin (Q Y)) (d t : ℕ)
    (hdQ : d ∣ Q Y) (hdt : d ∣ s.val + t) :
    d ∣ smallPartial Y s t := by
  exact Nat.dvd_gcd hdQ hdt

theorem small_partial_pos (Y : ℝ) (s : Fin (Q Y)) (t : ℕ) :
    0 < smallPartial Y s t :=
  Nat.gcd_pos_of_pos_left _ (Q_pos Y)

/-- The small-prime part depends only on the initial class, including saturated cases. -/
theorem small_partial_eq_sample (Y : ℝ) (s : Fin (Q Y)) (n t : ℕ)
    (hn : n % Q Y = s.val) :
    Nat.gcd (Q Y) (n + t) = smallPartial Y s t := by
  unfold smallPartial
  rw [Nat.gcd_rec (Q Y) (n + t), Nat.gcd_rec (Q Y) (s.val + t)]
  congr 1
  calc
    (n + t) % Q Y = (n % Q Y + t % Q Y) % Q Y := Nat.add_mod _ _ _
    _ = (s.val % Q Y + t % Q Y) % Q Y := by
      rw [hn, Nat.mod_eq_of_lt s.isLt]
    _ = (s.val + t) % Q Y := (Nat.add_mod _ _ _).symm

@[simp] theorem small_partial_zero (Y : ℝ) (s : Fin (Q Y)) (t : ℕ)
    (hst : s.val + t = 0) : smallPartial Y s t = Q Y := by
  simp [smallPartial, hst]

theorem N_pos {Y : ℝ} (hY : 0 < Y) : 0 < N Y := by
  exact mul_pos (by exact_mod_cast D_pos Y) hY

theorem initial_weight_nonneg (Y : ℝ) (s : Fin (Q Y)) :
    0 ≤ initialWeight Y s := by
  unfold initialWeight
  positivity

theorem initial_weight_sum (Y : ℝ) :
    ∑ s : Fin (Q Y), initialWeight Y s = 1 := by
  simp only [initialWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt (Q_pos Y)))

theorem sample_weight_nonneg (Y : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    0 ≤ sampleWeight Y s n := by
  unfold sampleWeight
  split_ifs <;> positivity

theorem sample_weight_sum (Y : ℝ) (s : Fin (Q Y))
    (hs : (classSample Y s).Nonempty) :
    ∑ n ∈ classSample Y s, sampleWeight Y s n = 1 := by
  have hc : (classSample Y s).card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr hs)
  calc
    (∑ n ∈ classSample Y s, sampleWeight Y s n) =
        ∑ _n ∈ classSample Y s, ((classSample Y s).card : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [sampleWeight, if_pos hn]
    _ = 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by exact_mod_cast hc)

theorem card_candidates (Y : ℝ) :
    (candidates Y).card = D Y * (LPrime Y + 1) + 1 := by
  simp [candidates]

/-- Both iterated logarithmic parameters grow through all real scales. -/
theorem lambda_tendsto : Tendsto lambda atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem nu_tendsto : Tendsto nu atTop atTop :=
  Real.tendsto_log_atTop.comp lambda_tendsto

theorem D_tendsto : Tendsto D atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp nu_tendsto))

theorem N_tendsto : Tendsto N atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp D_tendsto).atTop_mul_atTop₀ tendsto_id

theorem ell_tendsto : Tendsto ell atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp lambda_tendsto)

theorem P_tendsto : Tendsto P atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp lambda_tendsto)

theorem w_tendsto : Tendsto w atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp nu_tendsto)

/-- ν=o(λ), without an additional analytic assumption. -/
theorem nu_div_lambda_tendsto :
    Tendsto (fun Y => nu Y / lambda Y) atTop (𝓝 0) := by
  simpa only [one_mul, add_zero, pow_one, nu, Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp lambda_tendsto

/-- Rounding the quadratic word length has vanishing relative error. -/
theorem ell_div_lambda_sq_tendsto :
    Tendsto (fun Y => (ell Y : ℝ) / lambda Y ^ 2) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp lambda_tendsto)

/-- The boundary margin is asymptotic to 16λ. -/
theorem x0_div_lambda_tendsto :
    Tendsto (fun Y => (x0 Y : ℝ) / lambda Y) atTop (𝓝 16) := by
  simpa only [x0, K, Nat.cast_ofNat, Function.comp_def] using
    (tendsto_nat_ceil_mul_div_atTop (by positivity : (0 : ℝ) ≤ 16)).comp lambda_tendsto

end
end LambertDigits.Arithmetic.Model.PaperParameter
