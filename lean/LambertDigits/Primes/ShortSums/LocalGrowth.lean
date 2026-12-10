import LambertDigits.Primes.ShortSums.Assumptions
import LambertDigits.Primes.ShortSums.Parameter
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From uniform L-growth to the local Landau budget

All number theory remains in the explicit parameter `lFunctionGrowth`.
The modulus, height, and radius losses are accounted for quantitatively here.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Primes.ShortSums

theorem landauRadius_pos {X : ℝ} (hX : 1 < X) : 0 < landauRadius X := by
  exact Real.rpow_pos_of_pos (Real.log_pos hX) _

theorem landauRadius_le_one {X : ℝ} (hL : 1 ≤ Real.log X) : landauRadius X ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)

theorem landauRadius_pow {X : ℝ} (hX : 1 < X) :
    (landauRadius X) ^ (3 / 2 : ℝ) = 1 / Real.log X := by
  rw [landauRadius, ← Real.rpow_mul (Real.log_pos hX).le]
  norm_num [Real.rpow_neg_one, one_div]

/-- The local growth factors are eventually absorbed by L³.
The fixed radius suffices because R^(3/2) log(10X²)≤3. -/
theorem growth_majorant_le_exp
    {C B X σ t : ℝ} {q : ℕ}
    (hC : 0 < C) (hB : 0 < B) (hX : 10 ≤ X) (hL : 1 ≤ Real.log X)
    (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ))
    (hs : 1 - landauRadius X ≤ σ)
    (htlo : 3 ≤ |t|) (hthi : |t| ≤ 10 * X ^ (2 : ℕ))
    (hconst : 5 * C * Real.exp (3 * B) ≤ Real.log X) :
    C * (q : ℝ) ^ (max 0 (1 - σ)) *
      Real.exp (B * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|) *
        (1 + Real.log (q : ℝ) + Real.log |t|) ≤
      Real.exp (3 * Real.log (Real.log X)) := by
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL0 := Real.log_pos hX1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hy0 : 0 ≤ max 0 (1 - σ) := le_max_left _ _
  have hyR : max 0 (1 - σ) ≤ landauRadius X :=
    max_le (landauRadius_pos hX1).le (by linarith)
  have hy1 : max 0 (1 - σ) ≤ 1 := hyR.trans (landauRadius_le_one hL)
  have hqL : (q : ℝ) ≤ Real.log X :=
    hqQ.trans (Real.rpow_le_self_of_one_le hL (by norm_num))
  have hqpow : (q : ℝ) ^ (max 0 (1 - σ)) ≤ Real.log X :=
    (Real.rpow_le_self_of_one_le hq1 hy1).trans hqL
  have ht0 : 0 < |t| := by linarith
  have hlt1 : 1 ≤ Real.log |t| := by
    apply (Real.le_log_iff_exp_le ht0).mpr
    exact Real.exp_one_lt_three.le.trans htlo
  have hlogten : Real.log 10 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlogt : Real.log |t| ≤ 3 * Real.log X := by
    have hb := Real.log_le_log ht0 hthi
    rw [Real.log_mul (by norm_num : (10 : ℝ) ≠ 0) (pow_ne_zero 2 hX0.ne'),
      Real.log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    linarith
  have hypow : (max 0 (1 - σ)) ^ (3 / 2 : ℝ) ≤ 1 / Real.log X := by
    calc
      _ ≤ (landauRadius X) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hy0 hyR (by norm_num)
      _ = _ := landauRadius_pow hX1
  have hproduct : (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t| ≤ 3 := by
    calc
      _ ≤ (1 / Real.log X) * (3 * Real.log X) :=
        mul_le_mul hypow hlogt (by linarith) (by positivity)
      _ = _ := by field_simp
  have hexp : Real.exp (B * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|) ≤
      Real.exp (3 * B) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hproduct hB.le]
  have hlogq := Real.log_le_sub_one_of_pos hq0
  have hlast : 1 + Real.log (q : ℝ) + Real.log |t| ≤
      5 * Real.log X := by
    linarith
  have hlast0 : 0 ≤ 1 + Real.log (q : ℝ) + Real.log |t| := by
    have hlq := Real.log_nonneg hq1
    positivity
  calc
    _ ≤ C * Real.log X * Real.exp (3 * B) * (5 * Real.log X) := by
      gcongr
    _ = (5 * C * Real.exp (3 * B)) * (Real.log X) ^ (2 : ℕ) := by ring
    _ ≤ (Real.log X) ^ (3 : ℕ) := by nlinarith [sq_nonneg (Real.log X)]
    _ = Real.exp (3 * Real.log (Real.log X)) := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hL0]

/-- Universal exponent 3; only the absolute X-threshold depends
on the two growth constants. Height 10X² also includes the 341 auxiliary points. -/
theorem eventually_LFunction_growth_local (hW : lFunctionGrowth) :
    ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q], 1 ≤ q →
        (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
        ∀ (χ : DirichletCharacter ℂ q) (σ t : ℝ),
          (1 / 2 : ℝ) ≤ σ → σ ≤ 2 → 1 - landauRadius X ≤ σ →
          3 ≤ |t| → |t| ≤ 10 * X ^ (2 : ℕ) →
          ‖χ.LFunction ⟨σ, t⟩‖ ≤ Real.exp (3 * Real.log (Real.log X)) := by
  obtain ⟨C, B, hC, hB, hbound⟩ := hW
  filter_upwards [eventually_ge_atTop (10 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (5 * C * Real.exp (3 * B))]
    with X hX hL hconst
  intro q _ hq hqQ χ σ t hσlo hσhi hs htlo hthi
  exact (hbound q hq χ σ t hσlo hσhi htlo).trans
    (growth_majorant_le_exp hC hB hX hL hq hqQ hs htlo hthi hconst)

/-- The norm-product form 341 gives a lower norm bound sufficient
for Landau; no derivative inequality is deduced from it. -/
theorem norm_lower_of_product_341 {a b c ell : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hell : 0 ≤ ell)
    (hprod : 1 ≤ a ^ (3 : ℕ) * b ^ (4 : ℕ) * c)
    (ha : a ≤ Real.exp (2 * ell)) (hc : c ≤ Real.exp (3 * ell)) :
    Real.exp (-3 * ell) ≤ b := by
  have hmajor : 1 ≤ Real.exp (9 * ell) * b ^ (4 : ℕ) := by
    apply hprod.trans
    calc
      _ ≤ (Real.exp (2 * ell)) ^ (3 : ℕ) * b ^ (4 : ℕ) * Real.exp (3 * ell) := by
        gcongr
      _ = Real.exp (9 * ell) * b ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul, mul_right_comm, ← Real.exp_add]
        congr 2
        ring
  by_contra hb
  have hblt : b < Real.exp (-3 * ell) := lt_of_not_ge hb
  have hb4 : b ^ (4 : ℕ) < (Real.exp (-3 * ell)) ^ (4 : ℕ) :=
    (pow_lt_pow_iff_left₀ hb0 (Real.exp_pos _).le (by norm_num)).mpr hblt
  have hlt : Real.exp (9 * ell) * b ^ (4 : ℕ) < 1 := by
    calc
      _ < Real.exp (9 * ell) * (Real.exp (-3 * ell)) ^ (4 : ℕ) :=
        mul_lt_mul_of_pos_left hb4 (Real.exp_pos _)
      _ = Real.exp (-3 * ell) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (not_lt_of_ge hmajor) hlt

#print axioms eventually_LFunction_growth_local
#print axioms norm_lower_of_product_341

#print axioms landauRadius_pow
#print axioms growth_majorant_le_exp

end LambertDigits.Primes.ShortSums
