import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential comparisons in the last step of Theorem
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Resonance.ZeroBlocks

/-- The exact exponential expression for a reciprocal radix power. -/
theorem inv_pow_eq_exp {B : ℕ} (hB : 0 < B) (L : ℕ) :
    ((B : ℝ) ^ L)⁻¹ = Real.exp (-Real.log B * (L : ℝ)) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [show -Real.log B * (L : ℝ) = -((L : ℝ) * Real.log B) by ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hB']

/-- An exponent below `log B` beats the normal two-interval frequency,
including its factor two, for all sufficiently large word lengths. -/
theorem exponential_comparison {B : ℕ} (hB : 2 ≤ B) {d : ℝ}
    (hd : d < Real.log B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop,
      2 * ((B : ℝ) ^ L)⁻¹ < Real.exp (-(d + ε) * (L : ℝ)) := by
  let ε : ℝ := (Real.log B - d) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hgap : 0 < Real.log B - (d + ε) := by dsimp [ε]; linarith
  refine ⟨ε, hε, ?_⟩
  have hL : ∀ᶠ L : ℕ in atTop,
      Real.log 2 / (Real.log B - (d + ε)) < (L : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop _)
  filter_upwards [hL] with L hL
  have hm : Real.log 2 < (Real.log B - (d + ε)) * (L : ℝ) := by
    have := (div_lt_iff₀ hgap).mp hL
    nlinarith
  rw [inv_pow_eq_exp (by omega : 0 < B)]
  calc
    2 * Real.exp (-Real.log B * (L : ℝ)) =
        Real.exp (Real.log 2 - Real.log B * (L : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    _ < Real.exp (-(d + ε) * (L : ℝ)) := Real.exp_lt_exp.mpr (by nlinarith)

/-- The support bound δ≤1 is enough in every base at least three. -/
theorem one_lt_log_of_three_le {B : ℕ} (hB : 3 ≤ B) :
    1 < Real.log B := by
  have hB' : (3 : ℝ) ≤ B := by exact_mod_cast hB
  exact (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < B)).2
    (Real.exp_one_lt_three.trans_le hB')

/-- The numerical support-filter threshold in Corollary.
-/
theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- A fixed positive main term survives an error that is negligible relative
 to it, and yields the paper's unit-prefactor lower bound with any exponent gap. -/
theorem eventual_exp_lower_of_relative_error {d ε A : ℝ} (hε : 0 < ε)
    (hA : 0 < A) (err f : ℕ → ℝ)
    (herr : Tendsto (fun L => err L * Real.exp ((d + ε / 2) * (L : ℝ)))
      atTop (𝓝 0))
    (hlower : ∀ᶠ L : ℕ in atTop,
      A * Real.exp (-(d + ε / 2) * (L : ℝ)) - err L ≤ f L) :
    ∀ᶠ L : ℕ in atTop, Real.exp (-(d + ε) * (L : ℝ)) ≤ f L := by
  have hsmall : Tendsto (fun L : ℕ => Real.exp (-(ε / 2) * (L : ℝ)))
      atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith)
  have hhalf : (0 : ℝ) < A / 2 := by linarith
  filter_upwards [hlower, herr.eventually (gt_mem_nhds hhalf),
    hsmall.eventually (gt_mem_nhds hhalf)] with L hl he hs
  have hinv : Real.exp ((d + ε / 2) * (L : ℝ)) *
      Real.exp (-(d + ε / 2) * (L : ℝ)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have he' := mul_lt_mul_of_pos_right he (Real.exp_pos (-(d + ε / 2) * (L : ℝ)))
  have he'' : err L < (A / 2) * Real.exp (-(d + ε / 2) * (L : ℝ)) := by
    simpa only [mul_assoc, hinv, mul_one] using he'
  have hsplit : Real.exp (-(d + ε) * (L : ℝ)) =
      Real.exp (-(d + ε / 2) * (L : ℝ)) * Real.exp (-(ε / 2) * (L : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  have hs' := mul_lt_mul_of_pos_left hs (Real.exp_pos (-(d + ε / 2) * (L : ℝ)))
  nlinarith

end LambertDigits.Resonance.ZeroBlocks
