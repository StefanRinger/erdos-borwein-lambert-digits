import LambertDigits.Pairs.Logarithmic.BoundaryBounds
import LambertDigits.Foundations.Canonical.Probability_Coupling.Endpoints
import LambertDigits.Sieve.Endpoints
import LambertDigits.Pairs.EqualValues.Endpoints

/-! # A strictly improved lower density of colliding sources

The finite height partition connects N1 to the existing counts V and Mtwo.
The logarithmic singleton boundary is then paid for. Theorem
supplies fraction exp(-1), and Theorem a fixed positive increment.

The increment uses the existing EPS-III proof through
`LambertDigits.Probability.Coupling.theorem_3_1_c`. This theorem is therefore deliberately separate
from the EPS-free cumulative pair lower bound. No correlation parameter
is assumed or needed in the exports used below.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Pairs.Logarithmic

/-- Each positive height has zero, exactly one, or at least two hits.
The decomposition holds with the natural floor for every x. -/
theorem heights_partition (x : ℝ) :
    LambertDigits.Arithmetic.Model.V x + Sk 1 x + LambertDigits.Arithmetic.Model.Mtwo x = ⌊x⌋₊ := by
  unfold LambertDigits.Arithmetic.Model.V Sk LambertDigits.Arithmetic.Model.Mtwo LambertDigits.Arithmetic.Model.prefixCount
  simp only [card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _m ∈ Icc 1 ⌊x⌋₊, (1 : ℕ) := by
      apply sum_congr rfl
      intro m _hm
      by_cases hzero : LambertDigits.Arithmetic.Model.Hplus m = 0
      · simp [hzero]
      · by_cases hone : LambertDigits.Arithmetic.Model.Hplus m = 1
        · simp [hone]
        · have htwo : 2 ≤ LambertDigits.Arithmetic.Model.Hplus m := by omega
          simp [hzero, hone, htwo]
    _ = ⌊x⌋₊ := by simp

/-- The natural-number form without truncated subtraction. N1 counts
sources, while V and Mtwo count heights; D is exactly the singleton boundary. -/
theorem N1_add_D_eq_V_add_Mtwo {x : ℝ} (hx : 0 ≤ x) :
    N1 x + D x = LambertDigits.Arithmetic.Model.V x + LambertDigits.Arithmetic.Model.Mtwo x := by
  have hsource := N1_add_S1_add_D hx
  have hheight := heights_partition x
  omega

/-- The real balance for the lower source density, with a negative boundary term. -/
theorem N1_eq_V_add_Mtwo_sub_D {x : ℝ} (hx : 0 ≤ x) :
    (N1 x : ℝ) = (LambertDigits.Arithmetic.Model.V x : ℝ) + (LambertDigits.Arithmetic.Model.Mtwo x : ℝ) - (D x : ℝ) := by
  have h : (N1 x : ℝ) + (D x : ℝ) =
      (LambertDigits.Arithmetic.Model.V x : ℝ) + (LambertDigits.Arithmetic.Model.Mtwo x : ℝ) := by
    exact_mod_cast N1_add_D_eq_V_add_Mtwo hx
  linarith

/-- General addition of the two height lower bounds. The boundary is
paid for solely by the existing all-scale limit. -/
theorem n1_lower_bound_from_v_mtwo (a c : ℝ)
    (hV : ∀ δ : ℝ, 0 < δ → ∃ xV : ℝ, 1 ≤ xV ∧
      ∀ x : ℝ, xV ≤ x → (a - δ) * x ≤ (LambertDigits.Arithmetic.Model.V x : ℝ))
    (hM : ∃ xM : ℝ, 1 ≤ xM ∧
      ∀ x : ℝ, xM ≤ x → c * x ≤ (LambertDigits.Arithmetic.Model.Mtwo x : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (a + c - ε) * x ≤ (N1 x : ℝ) := by
  intro ε hε
  obtain ⟨xV, hxV, hVbound⟩ := hV (ε / 2) (by positivity)
  obtain ⟨xM, _hxM, hMbound⟩ := hM
  have hDsmall : ∀ᶠ x : ℝ in atTop, (D x : ℝ) / x < ε / 2 :=
    (tendsto_order.mp D_div_tendsto).2 (ε / 2) (by positivity)
  obtain ⟨xD, hxD⟩ := eventually_atTop.mp hDsmall
  refine ⟨max xV (max xM xD), hxV.trans (le_max_left _ _), ?_⟩
  intro x hx
  have hxV' : xV ≤ x := (le_max_left _ _).trans hx
  have hxM' : xM ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxD' : xD ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one (hxV.trans hxV')
  have hD : (D x : ℝ) ≤ (ε / 2) * x :=
    ((div_lt_iff₀ hxpos).mp (hxD x hxD')).le
  have hVl := hVbound x hxV'
  have hMl := hMbound x hxM'
  rw [N1_eq_V_add_Mtwo_sub_D hxpos.le]
  nlinarith

/-- The optional supplement from item 6: a fixed positive increment to
lower source density exp(-1), at all sufficiently large scales.

The increment c is chosen before epsilon. The threshold may depend on
epsilon and the existing arithmetic constants. EPS III is an explicit
proof input through Theorem; there is no correlation import or
further residual assumption.
-/
theorem sources_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (Real.exp (-1) + c - ε) * x ≤ (N1 x : ℝ) := by
  obtain ⟨c, hc, xM, hxM, hM⟩ :=
    LambertDigits.Probability.Coupling.theorem_3_1_c LambertDigits.Sieve.model_lemma26 LambertDigits.Pairs.EqualValues.epsLinear
  exact ⟨c, hc, n1_lower_bound_from_v_mtwo (Real.exp (-1)) c
    (LambertDigits.Probability.Coupling.theorem_3_1_b LambertDigits.Sieve.model_lemma26) ⟨xM, hxM, hM⟩⟩

#print axioms heights_partition
#print axioms N1_add_D_eq_V_add_Mtwo
#print axioms N1_eq_V_add_Mtwo_sub_D
#print axioms n1_lower_bound_from_v_mtwo
#print axioms sources_lower_bound

end LambertDigits.Pairs.Logarithmic
