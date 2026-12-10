import LambertDigits.Pairs.FixedGap.ModelParameters
import LambertDigits.Collision.GlobalMertens

/-!
# The full Ω count outside the model window

Condition (iii) uses multiplicities, not just distinct primes. The
existing exact exponential moment is applied to that actual Ω count.
-/

noncomputable section
open Filter Finset Real
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the full outside
prime count with multiplicities in condition (iii). -/
def outsideOmega (u : ℝ) (n : ℕ) : ℕ :=
  OmegaIn (LambertDigits.Collision.outsidePrimes u u) n

/-- Paper: app:proof-single-gap (Appendix C.2), the actual outside
Ω exception at one site inside the given progression. -/
def outsideOmegaException (u : ℝ) (W s h : ℕ) : Finset ℕ :=
  (initialClass u W s).filter (fun n => tailBudget u < outsideOmega u (n + h))

/-- Paper: lem:sg-progressions (Lemma C.2), the exact full-Ω
moment estimate before the Mertens bound is substituted. -/
theorem outsideOmegaExceptionCard {u : ℝ} (hu : 1 ≤ u)
    (W s h : ℕ) (hh : (h : ℝ) ≤ u) :
    ((outsideOmegaException u W s h).card : ℝ) ≤
      (3 / 2 : ℝ) ^ (-(tailBudget u : ℝ)) * (⌊3 * u⌋₊ : ℝ) *
        exp ((1 / 2 : ℝ) * LambertDigits.Collision.outsidePrimeSum u u + momentError (3 / 2)) := by
  have hs : ∀ n ∈ initialClass u W s, ∀ t ∈ ({h} : Finset ℕ),
      1 ≤ n + t ∧ n + t ≤ ⌊3 * u⌋₊ := by
    intro n hn t ht
    have ht' : t = h := mem_singleton.mp ht
    subst t
    have hnIoc := mem_Ioc.mp (mem_filter.mp hn).1
    refine ⟨by omega, ?_⟩
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 3 * u)).mpr
    have hnR : (n : ℝ) ≤ 2 * u :=
      (by exact_mod_cast hnIoc.2 : (n : ℝ) ≤ ⌊2 * u⌋₊).trans
        (Nat.floor_le (by positivity))
    push_cast
    linarith
  have hbound := weighted_shifted_Omega_tail_le (LambertDigits.Collision.outsidePrimes u u)
    (initialClass u W s) {h} (fun _ => (1 : ℝ)) ⌊3 * u⌋₊
    (β := 1) (z := 3 / 2) (B := (tailBudget u : ℝ))
    (by norm_num) (by intro n hn; constructor <;> norm_num) hs
    (by norm_num) (by norm_num)
  rw [outsideOmegaException, Finset.card_filter]
  push_cast
  simpa only [outsideOmega, one_mul, mem_singleton,
    exists_eq_left, Nat.cast_lt, card_singleton, Nat.cast_one, LambertDigits.Collision.outsidePrimeSum,
    show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using hbound

/-- Paper: lem:sg-progressions (Lemma C.2), the full-interval
exception loses only W when normalized in the progression. -/
theorem outsideOmegaExceptionMass {u : ℝ} (hu : 1 ≤ u)
    (W s h : ℕ) (hh : (h : ℝ) ≤ u) :
    (W : ℝ) / u * ((outsideOmegaException u W s h).card : ℝ) ≤
      3 * (W : ℝ) * (3 / 2 : ℝ) ^ (-(tailBudget u : ℝ)) *
        exp ((1 / 2 : ℝ) * LambertDigits.Collision.outsidePrimeSum u u + momentError (3 / 2)) := by
  have hu0 : 0 < u := by linarith
  calc
    _ ≤ (W : ℝ) / u *
        ((3 / 2 : ℝ) ^ (-(tailBudget u : ℝ)) * (⌊3 * u⌋₊ : ℝ) *
          exp ((1 / 2 : ℝ) * LambertDigits.Collision.outsidePrimeSum u u + momentError (3 / 2))) :=
      mul_le_mul_of_nonneg_left (outsideOmegaExceptionCard hu W s h hh) (by positivity)
    _ ≤ (W : ℝ) / u *
        ((3 / 2 : ℝ) ^ (-(tailBudget u : ℝ)) * (3 * u) *
          exp ((1 / 2 : ℝ) * LambertDigits.Collision.outsidePrimeSum u u + momentError (3 / 2))) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = _ := by field_simp

/-- Paper: lem:sg-progressions (Lemma C.2), condition (iii) has
mass at most λ⁻⁵ uniformly over every W≤λ²⁵ and every residue. -/
theorem outsideOmegaExceptionMassEventually (h : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ W s : ℕ, (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 →
      (W : ℝ) / u * ((outsideOmegaException u W s h).card : ℝ) ≤
        (LambertDigits.Correlation.Interface.lam u ^ 5)⁻¹ := by
  have hrate : Tendsto (fun u =>
      3 * exp (momentError (3 / 2)) *
        (LambertDigits.Correlation.Interface.lam u ^ (30 : ℕ) * (3 / 2 : ℝ) ^ (-(tailBudget u : ℝ)) *
          exp (10 * log (LambertDigits.Correlation.Interface.lam u)))) atTop (𝓝 0) := by
    have ht := (LambertDigits.Arithmetic.Model.PaperParameter.cap_rate_tendsto
      (z := (3 / 2 : ℝ)) (by norm_num) 27 10).const_mul
        (3 * exp (momentError (3 / 2)))
    simpa only [show (27 : ℝ) + 3 = 30 by norm_num, rpow_ofNat, mul_zero,
      tailBudget, LambertDigits.Arithmetic.Model.PaperParameter.w, LambertDigits.Arithmetic.Model.PaperParameter.nu,
      LambertDigits.Arithmetic.Model.PaperParameter.lambda, LambertDigits.Correlation.Interface.lam] using ht
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (h : ℝ),
    lambdaTendstoAtTop.eventually_gt_atTop 0, LambertDigits.Collision.outside_prime_sum_uniform,
    hrate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with u hu hh hlam hsum hrate
  intro W s hW
  have hsqrt : sqrt u ≤ u := sqrt_le_self_iff.mpr (Or.inr hu)
  have hrecip := hsum u hsqrt
  change LambertDigits.Collision.outsidePrimeSum u u ≤ 20 * log (LambertDigits.Correlation.Interface.lam u) at hrecip
  have hbound : (W : ℝ) / u * ((outsideOmegaException u W s h).card : ℝ) ≤
      3 * LambertDigits.Correlation.Interface.lam u ^ 25 * (3 / 2 : ℝ) ^ (-(tailBudget u : ℝ)) *
        exp (10 * log (LambertDigits.Correlation.Interface.lam u) + momentError (3 / 2)) := by
    apply (outsideOmegaExceptionMass hu W s h hh).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW (by norm_num)) (by positivity)
    · exact exp_le_exp.mpr (by linarith)
    · exact (exp_pos _).le
    · positivity
  have he :
      (3 * LambertDigits.Correlation.Interface.lam u ^ 25 * (3 / 2 : ℝ) ^ (-(tailBudget u : ℝ)) *
        exp (10 * log (LambertDigits.Correlation.Interface.lam u) + momentError (3 / 2))) *
          LambertDigits.Correlation.Interface.lam u ^ 5 =
      3 * exp (momentError (3 / 2)) *
        (LambertDigits.Correlation.Interface.lam u ^ (30 : ℕ) * (3 / 2 : ℝ) ^ (-(tailBudget u : ℝ)) *
          exp (10 * log (LambertDigits.Correlation.Interface.lam u))) := by
    rw [exp_add]
    ring
  apply hbound.trans
  rw [← one_div]
  apply (le_div_iff₀ (pow_pos hlam 5)).mpr
  rw [he]
  exact hrate.le

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.outsideOmegaExceptionMassEventually
