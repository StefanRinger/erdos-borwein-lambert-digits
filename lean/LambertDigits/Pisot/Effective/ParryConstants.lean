import LambertDigits.Pisot.Effective.TransitionPowers
import LambertDigits.Pisot.Effective.MatrixBounds
import LambertDigits.Pisot.Effective.ParryProgram
import LambertDigits.Pisot.Effective.Partition
import LambertDigits.Pisot.Rates.FiniteMixing

/-! # Rational Gibbs and mixing constants from the minimal polynomial -/

noncomputable section
open Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry
  LambertDigits.Rates.Pisot LambertDigits.Rates.Parry
open scoped Classical
namespace LambertDigits.Pisot.Rates.Effective

variable {β : ℝ} (hβ : IsPisot β)

private def Comparison (q : ℚ × ℚ × ℚ) : Prop :=
  (q.1 : ℝ) ≤ gibbsConstant hβ ∧ searchedMixingConstant hβ ≤ (q.2.1 : ℝ) ∧
    searchedMixingRate hβ ≤ (q.2.2 : ℝ)

private theorem valid_from_bounds {l d v : ℝ} {q : ℚ × ℚ × ℚ}
    (hl : 0 < l) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (hlen : ∀ i, 1 / l ≤ cellLength hβ i)
    (hm : (positiveTransitionPower hβ : ℝ) ≤ d)
    (hentry : ∀ i j, 1 / v ≤ (transitionMatrix hβ ^ positiveTransitionPower hβ) i j)
    (hdecode : (q.1 : ℝ) = 1 / (v * l) ∧ (q.2.1 : ℝ) = 2 * v ∧
      (q.2.2 : ℝ) = 1 - 1 / (2 * d * v)) :
    Comparison hβ q ∧ RationalParryConstantsValid β q := by
  have hv0 := zero_lt_one.trans_le hv
  have hπ := stationaryMass_pos hβ
  have hs := sum_stationaryMass hβ
  have hp := state_mass_ge hπ hs (transitionMatrix_stationary hβ) hentry
  have hC : searchedMixingConstant hβ ≤ 2 * v :=
    mixing_constant_le (transitionMatrix_stochastic hβ) hv0 hπ hs hp _
  have hθ : searchedMixingRate hβ ≤ 1 - 1 / (2 * d * v) :=
    mixing_rate_le (transitionMatrix_stochastic hβ) hv hπ hs
      (positiveTransitionPower_spec hβ).1 hm hentry
  have hc : 1 / (v * l) ≤ gibbsConstant hβ :=
    gibbs_ge hv0 hl hp hlen (cell_upper hβ)
  constructor
  · unfold Comparison
    rw [hdecode.1, hdecode.2.1, hdecode.2.2]
    exact ⟨hc, hC, hθ⟩
  unfold RationalParryConstantsValid
  dsimp only
  rw [hdecode.1, hdecode.2.1, hdecode.2.2]
  refine ⟨by positivity, (searchedMixingConstant_ge_one hβ).trans hC,
    (rate_range hd hv).1, (rate_range hd hv).2, ?_, ?_, ?_⟩
  · intro r w hw
    refine ⟨?_, parry_gibbs_upper hβ.1 r w⟩
    exact (div_le_div_of_nonneg_right hc (pow_nonneg (zero_lt_one.trans hβ.1).le r)).trans
      (parry_gibbs_lower hβ w ((parry_cylinder_positive_iff hβ r w).mp hw))
  · intro r w g F hF
    apply (searched_greedyCylinder_future_upper hβ w g hF).trans
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    have hθ0 := (searchedMixingRate_bounds hβ).1.le
    exact add_le_add le_rfl (mul_le_mul hC (pow_le_pow_left₀ hθ0 hθ g)
      (pow_nonneg hθ0 g) (by positivity))
  · intro x hx r n
    exact occurring_greedy_word_mass_pos hβ hx r n

private theorem valid_for_integers {r l m v : ℕ} {q : ℚ × ℚ × ℚ}
    (hr : 0 < r) (hl : 0 < l) (hm : 0 < m) (hv : 0 < v)
    (hmdef : m = 2 ^ (l ^ 2)) (hvdef : v = (r * l) ^ m)
    (hlen : ∀ i, 1 / (l : ℝ) ≤ cellLength hβ i)
    (hcard : Fintype.card (pisotPartition hβ).Cell ≤ l)
    (hedge : ∀ i j, 0 < transitionMatrix hβ i j → 1 / ((r : ℝ) * l) ≤ transitionMatrix hβ i j)
    (hdecode : (q.1 : ℝ) = 1 / ((v : ℝ) * l) ∧ (q.2.1 : ℝ) = 2 * (v : ℝ) ∧
      (q.2.2 : ℝ) = 1 - 1 / (2 * (m : ℝ) * v)) :
    Comparison hβ q ∧ RationalParryConstantsValid β q := by
  have hB : 1 ≤ (r : ℝ) * l := by exact_mod_cast (Nat.mul_pos hr hl : 1 ≤ r * l)
  have H := first_power_bounds (transitionMatrix_stochastic hβ) (positiveTransitionPower_spec hβ).2
    (fun _ he => positiveTransitionPower_minimal hβ he) hcard hB hedge
  refine valid_from_bounds hβ (by exact_mod_cast hl) (by exact_mod_cast (hm : 1 ≤ m))
    (by exact_mod_cast (hv : 1 ≤ v)) hlen ?_ ?_ hdecode
  · exact_mod_cast (H.1.trans_eq hmdef.symm)
  · rw [hvdef, hmdef, Nat.cast_pow, Nat.cast_mul]
    exact H.2

private theorem computed_spec :
    let q := parryProgramConstants (parryProgram L M V) (minimalPolynomialCode β)
    Comparison hβ q ∧ RationalParryConstantsValid β q := by
  let n := minimalPolynomialCode β
  exact valid_for_integers hβ (R_pos n) (L_pos n) (M_pos n) (V_pos n) rfl rfl
    (cell_lower hβ) (card_cells hβ) (transition_lower hβ)
    (parryProgram_output (l := L) (m := M) (v := V) (n := n)
      (L_pos n) (M_pos n) (V_pos n))

/-- The program gives a lower Gibbs constant and upper mixing bounds
relative to the first positive transition power. -/
theorem computed_bounds :
    let q := parryProgramConstants (parryProgram L M V) (minimalPolynomialCode β)
    (q.1 : ℝ) ≤ gibbsConstant hβ ∧ searchedMixingConstant hβ ≤ (q.2.1 : ℝ) ∧
      searchedMixingRate hβ ≤ (q.2.2 : ℝ) :=
  (computed_spec hβ).1

include hβ in
/-- The three decoded rational numbers satisfy the Parry estimates. -/
theorem computed_valid :
    RationalParryConstantsValid β
      (parryProgramConstants (parryProgram L M V) (minimalPolynomialCode β)) :=
  (computed_spec hβ).2

/-- A single program supplies all rational constants for every Pisot base. -/
theorem computable_parry_constants : HasComputableParryConstants :=
  ⟨parryProgram L M V, parry_computable, fun _ h => computed_valid h⟩

end LambertDigits.Pisot.Rates.Effective
#print axioms LambertDigits.Pisot.Rates.Effective.computed_bounds
#print axioms LambertDigits.Pisot.Rates.Effective.computed_valid
#print axioms LambertDigits.Pisot.Rates.Effective.computable_parry_constants
