module

public import LambertDigits.Primes.SiegelWalfisz.LambertKernel
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The elementary Lambert kernel and finite Abel bound

A separate public import process checked all nine exported auxiliary
results: only propext, Classical.choice and Quot.sound.

Only elementary real inequalities
and a finite summation formula are treated here. No conditionally
convergent boundary series is used as an unconditional topological sum.
-/

public section

set_option autoImplicit false

noncomputable section
open Filter Finset Set
open scoped BigOperators Topology

namespace LambertDigits.Primes.SiegelWalfisz

private theorem exp_sub_one_pos_of_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp t - 1 := by
  linarith [Real.add_one_le_exp t]

/-- The Lambert kernel is nonnegative on the positive half-line. -/
theorem lambertKernel_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ lambertKernel t := by
  have hd : 0 < Real.exp t - 1 := exp_sub_one_pos_of_pos ht
  have htd : t ≤ Real.exp t - 1 := by
    linarith [Real.add_one_le_exp t]
  unfold lambertKernel
  apply sub_nonneg.mpr
  exact (div_le_div_iff₀ hd ht).2 (by simpa only [one_mul] using htd)

/-- The simpler upper bound is used for the limit. -/
theorem lambertKernel_le_inv {t : ℝ} (ht : 0 < t) :
    lambertKernel t ≤ 1 / t := by
  have hd : 0 < Real.exp t - 1 := exp_sub_one_pos_of_pos ht
  unfold lambertKernel
  exact sub_le_self _ (div_nonneg zero_le_one hd.le)

/-- Constant one suffices for the uniform error bound. -/
theorem lambertKernel_le_one {t : ℝ} (ht : 0 < t) :
    lambertKernel t ≤ 1 := by
  have hd : 0 < Real.exp t - 1 := exp_sub_one_pos_of_pos ht
  have he : 0 < Real.exp t := Real.exp_pos t
  have hneg : -t + 1 ≤ (Real.exp t)⁻¹ := by
    simpa only [Real.exp_neg] using Real.add_one_le_exp (-t)
  have hmul : Real.exp t * (-t + 1) ≤ 1 := by
    calc
      _ ≤ Real.exp t * (Real.exp t)⁻¹ :=
        mul_le_mul_of_nonneg_left hneg he.le
      _ = 1 := mul_inv_cancel₀ he.ne'
  have he_bound : Real.exp t - 1 ≤ t * Real.exp t := by
    nlinarith
  have hform : lambertKernel t =
      ((Real.exp t - 1) - t) / (t * (Real.exp t - 1)) := by
    unfold lambertKernel
    field_simp [ht.ne', hd.ne']
  rw [hform]
  apply (div_le_iff₀ (mul_pos ht hd)).2
  nlinarith

theorem abs_lambertKernel_le_one {t : ℝ} (ht : 0 < t) :
    |lambertKernel t| ≤ 1 := by
  rw [abs_of_nonneg (lambertKernel_nonneg ht)]
  exact lambertKernel_le_one ht

private theorem two_mul_le_exp_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  let F : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x) - 2 * x
  have hderiv (x : ℝ) :
      HasDerivAt F (Real.exp x + Real.exp (-x) - 2) x := by
    have hh := ((Real.hasDerivAt_exp x).fun_sub
      ((hasDerivAt_id x).fun_neg.exp)).fun_sub ((hasDerivAt_id x).const_mul 2)
    simpa only [F, id_eq, mul_neg, mul_one, sub_neg_eq_add] using hh
  have hmono : Monotone F := by
    apply monotone_of_hasDerivAt_nonneg hderiv
    intro x
    change (0 : ℝ) ≤ Real.exp x + Real.exp (-x) - 2
    have hprod : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    apply (mul_le_mul_iff_right₀ (Real.exp_pos x)).mp
    nlinarith [sq_nonneg (Real.exp x - 1)]
  have hh := hmono hu
  dsimp [F] at hh
  simp only [neg_zero, Real.exp_zero, mul_zero, sub_self] at hh
  linarith

private theorem sq_mul_exp_le_sq_exp_sub_one {t : ℝ} (ht : 0 < t) :
    t ^ 2 * Real.exp t ≤ (Real.exp t - 1) ^ 2 := by
  let r : ℝ := Real.exp (t / 2)
  have hr : 0 < r := Real.exp_pos _
  have hd : 0 < Real.exp t - 1 := exp_sub_one_pos_of_pos ht
  have hprod : r * Real.exp (-(t / 2)) = 1 := by
    dsimp [r]
    rw [← Real.exp_add]
    simp
  have hr2 : r ^ 2 = Real.exp t := by
    dsimp [r]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hh : 2 * (t / 2) ≤ r - Real.exp (-(t / 2)) :=
    two_mul_le_exp_sub_exp_neg (by positivity)
  have hm := mul_le_mul_of_nonneg_left hh hr.le
  have hgap : t * r ≤ Real.exp t - 1 := by
    nlinarith
  have hsum : 0 ≤ (Real.exp t - 1) + t * r :=
    add_nonneg hd.le (mul_nonneg ht.le hr.le)
  have hmul : 0 ≤ ((Real.exp t - 1) - t * r) *
      ((Real.exp t - 1) + t * r) :=
    mul_nonneg (sub_nonneg.mpr hgap) hsum
  have hsq : (t * r) ^ 2 ≤ (Real.exp t - 1) ^ 2 := by
    nlinarith
  rw [mul_pow, hr2] at hsq
  exact hsq

/-- The kernel derivative; all denominators are nonzero in the positive region. -/
theorem hasDerivAt_lambertKernel {t : ℝ} (ht : 0 < t) :
    HasDerivAt lambertKernel
      (Real.exp t / (Real.exp t - 1) ^ 2 - 1 / t ^ 2) t := by
  have hd : 0 < Real.exp t - 1 := exp_sub_one_pos_of_pos ht
  have hl := (hasDerivAt_id t).inv ht.ne'
  have hr := ((Real.hasDerivAt_exp t).sub_const 1).inv hd.ne'
  have hh : HasDerivAt (fun x : ℝ => x⁻¹ - (Real.exp x - 1)⁻¹)
      (Real.exp t / (Real.exp t - 1) ^ 2 - 1 / t ^ 2) t := by
    exact (hl.sub hr).congr_deriv (by simp only [id_eq]; ring)
  change HasDerivAt (fun x : ℝ => 1 / x - 1 / (Real.exp x - 1))
    (Real.exp t / (Real.exp t - 1) ^ 2 - 1 / t ^ 2) t
  simpa only [one_div] using hh

theorem deriv_lambertKernel_nonpos {t : ℝ} (ht : 0 < t) :
    deriv lambertKernel t ≤ 0 := by
  rw [(hasDerivAt_lambertKernel ht).deriv]
  have hd : 0 < Real.exp t - 1 := exp_sub_one_pos_of_pos ht
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hd2 : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_pos hd
  apply sub_nonpos.mpr
  apply (div_le_div_iff₀ hd2 ht2).2
  simpa only [one_mul, mul_comm] using sq_mul_exp_le_sq_exp_sub_one ht

/-- The positive Lambert kernel decreases monotonically. -/
theorem antitoneOn_lambertKernel : AntitoneOn lambertKernel (Ioi (0 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
  · intro t ht
    exact (hasDerivAt_lambertKernel ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_lambertKernel (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    exact deriv_lambertKernel_nonpos (interior_subset ht)

theorem tendsto_lambertKernel_atTop : Tendsto lambertKernel atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact lambertKernel_nonneg ht
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact lambertKernel_le_inv ht

/-- The finite Abel bound for ordered sums starting at index one.

Only weights at positive indices are constrained. In particular, the
chosen value of an analytic weight at index zero need not fit.
-/
theorem norm_sum_range_smul_le_first_weight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (w : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n)
    (hanti : AntitoneOn w (Ici (1 : ℕ)))
    (hA : ∀ N : ℕ, ‖∑ i ∈ range N, a (i + 1)‖ ≤ M) (N : ℕ) :
    ‖∑ i ∈ range N, w (i + 1) • a (i + 1)‖ ≤ M * w 1 := by
  let A : ℕ → E := fun k => ∑ i ∈ range k, a (i + 1)
  have htel (k : ℕ) :
      w (k + 1) + ∑ i ∈ range k, (w (i + 1) - w (i + 2)) = w 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [sum_range_succ]
      have hk : k + 1 + 1 = k + 2 := by omega
      rw [hk]
      linarith
  cases N with
  | zero =>
    simp only [sum_range_zero, norm_zero]
    exact mul_nonneg hM (hw 1 le_rfl)
  | succ k =>
    have hab :
        (∑ i ∈ range (k + 1), w (i + 1) • a (i + 1)) =
          w (k + 1) • A (k + 1) -
            ∑ i ∈ range k, (w (i + 2) - w (i + 1)) • A (i + 1) := by
      simpa only [A, Nat.add_sub_cancel, Nat.add_assoc] using
        (Finset.sum_range_by_parts (fun i : ℕ => w (i + 1))
          (fun i : ℕ => a (i + 1)) (k + 1))
    change ‖∑ i ∈ range (k + 1), w (i + 1) • a (i + 1)‖ ≤ M * w 1
    rw [hab]
    calc
      _ ≤ ‖w (k + 1) • A (k + 1)‖ +
          ‖∑ i ∈ range k, (w (i + 2) - w (i + 1)) • A (i + 1)‖ :=
        norm_sub_le _ _
      _ ≤ w (k + 1) * M +
          ∑ i ∈ range k, (w (i + 1) - w (i + 2)) * M := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw (k + 1) (by omega))]
          exact mul_le_mul_of_nonneg_left (hA (k + 1)) (hw (k + 1) (by omega))
        · calc
            _ ≤ ∑ i ∈ range k, ‖(w (i + 2) - w (i + 1)) • A (i + 1)‖ :=
              norm_sum_le _ _
            _ ≤ _ := by
              apply sum_le_sum
              intro i _hi
              have hwi : w (i + 2) ≤ w (i + 1) :=
                hanti (show 1 ≤ i + 1 by omega) (show 1 ≤ i + 2 by omega) (by omega)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hwi)]
              have hneg : -(w (i + 2) - w (i + 1)) = w (i + 1) - w (i + 2) := by ring
              rw [hneg]
              exact mul_le_mul_of_nonneg_left (hA (i + 1)) (sub_nonneg.mpr hwi)
      _ = (w (k + 1) + ∑ i ∈ range k, (w (i + 1) - w (i + 2))) * M := by
        rw [add_mul, Finset.sum_mul]
      _ = M * w 1 := by rw [htel]; ring

#print axioms lambertKernel_nonneg
#print axioms lambertKernel_le_one
#print axioms antitoneOn_lambertKernel
#print axioms tendsto_lambertKernel_atTop
#print axioms norm_sum_range_smul_le_first_weight

end LambertDigits.Primes.SiegelWalfisz
