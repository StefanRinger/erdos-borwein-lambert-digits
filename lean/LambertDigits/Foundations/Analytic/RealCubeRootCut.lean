import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! real-scale cutoff. Only the finite prime cutoff is an integer.
The sample size N and every scale variable remain real. The proof of the
boundary exponent follows the general algebra in the existing
LambertDigits.Normality.Divergence.Exponential.VarianceScales, with no Nat sample substitution.
-/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the exact finite prime cutoff
at the real cube root of the unchanged real sample size. -/
def realVarianceCut (N : ℝ) : ℕ := ⌊N ^ (1 / 3 : ℝ)⌋₊

/-- Paper: lem:rest, lem:var (Lemma F.2), the finite prime index is
exactly the literal real cube-root condition, without rounding N. -/
theorem realVarianceCutMembership {N : ℝ} (hN : 0 ≤ N) (p : ℕ) :
    p ≤ realVarianceCut N ↔ (p : ℝ) ≤ N ^ (1 / 3 : ℝ) :=
  Nat.le_floor_iff (rpow_nonneg hN _)

/-- Paper: lem:rest, lem:var (Lemma F.2), the cube-root cutoff tends
to infinity over the real source parameter itself. -/
theorem realVarianceCutTendsto : Tendsto realVarianceCut atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3))

/-- Paper: lem:rest, lem:var (Lemma F.2), the integer prime cutoff
is at most the original real sample size once N is at least one. -/
theorem realVarianceCutLe {N : ℝ} (hN : 1 ≤ N) : (realVarianceCut N : ℝ) ≤ N := by
  have hN0 : 0 ≤ N := by linarith
  calc
    _ ≤ N ^ (1 / 3 : ℝ) := Nat.floor_le (rpow_nonneg hN0 _)
    _ ≤ N ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ = N := rpow_one _

/-- Paper: lem:rest, lem:var (Lemma F.2), the exact ceiling inequality
supplies the four-prime truncation for the same real N. -/
theorem realVarianceCutSizeEventually :
    ∀ᶠ N : ℝ in atTop, 3 * N < ((realVarianceCut N + 1 : ℕ) : ℝ) ^ 4 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    realVarianceCutTendsto.eventually_ge_atTop 3] with N hN hC
  have hr : (N ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = N := by
    rw [← rpow_natCast, ← rpow_mul hN]
    norm_num
  have hf : N ^ (1 / 3 : ℝ) < (realVarianceCut N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcub := pow_lt_pow_left₀ hf (rpow_nonneg hN _)
    (by decide : (3 : ℕ) ≠ 0)
  rw [hr] at hcub
  have hCr : (3 : ℝ) ≤ realVarianceCut N := by exact_mod_cast hC
  norm_num only [Nat.cast_add, Nat.cast_one]
  calc
    3 * N < 3 * ((realVarianceCut N : ℝ) + 1) ^ 3 :=
      mul_lt_mul_of_pos_left hcub (by norm_num)
    _ ≤ ((realVarianceCut N : ℝ) + 1) * ((realVarianceCut N : ℝ) + 1) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual finite pair
boundary vanishes for real N and the literal eighth-power modulus bound.
The displayed hypotheses are elementary asymptotic data of this helper,
proved for the actual frame in RealActiveCutoff. -/
theorem realVarianceCutBoundaryTendsto {α : Type*} {l : Filter α}
    (N : α → ℝ) (Q : α → ℕ) (hN : Tendsto N l atTop)
    (hQ : ∀ᶠ x in l, (Q x : ℝ) ≤ N x ^ (1 / 8 : ℝ)) :
    Tendsto (fun x => 24 * (Q x : ℝ) * (realVarianceCut (N x) : ℝ) ^ 2 / N x)
      l (𝓝 0) := by
  have hlim := ((tendsto_rpow_neg_atTop
    (by norm_num : (0 : ℝ) < 5 / 24)).comp hN).const_mul 24
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hN.eventually_ge_atTop 0] with x hx
    exact div_nonneg (by positivity) hx
  · filter_upwards [hQ, hN.eventually_gt_atTop 0] with x hQx hNx
    have hC : (realVarianceCut (N x) : ℝ) ≤ N x ^ (1 / 3 : ℝ) :=
      Nat.floor_le (rpow_nonneg hNx.le _)
    calc
      _ ≤ 24 * N x ^ (1 / 8 : ℝ) *
          (N x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) / N x := by gcongr
      _ = 24 * N x ^ (-(5 / 24 : ℝ)) := by
        rw [← rpow_natCast, ← rpow_mul hNx.le]
        have he : N x ^ (1 / 8 : ℝ) * N x ^ ((1 / 3 : ℝ) * 2) / N x =
            N x ^ (-(5 / 24 : ℝ)) := by
          calc
            _ = N x ^ ((1 / 8 : ℝ) + (1 / 3 : ℝ) * 2) / N x ^ (1 : ℝ) := by
              rw [rpow_add hNx, rpow_one]
            _ = N x ^ ((1 / 8 : ℝ) + (1 / 3 : ℝ) * 2 - 1) :=
              (rpow_sub hNx _ _).symm
            _ = _ := by congr 1; norm_num
        calc
          _ = 24 * (N x ^ (1 / 8 : ℝ) * N x ^ ((1 / 3 : ℝ) * 2) / N x) := by ring
          _ = _ := by rw [he]

end LambertDigits.Foundations.Analytic
