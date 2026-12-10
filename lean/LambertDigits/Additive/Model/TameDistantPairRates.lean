import LambertDigits.Additive.Model.TameDistantPairs

/-!
# Uniform far-pair rate for fixed C

H(X)=ceil(lambda(X)^2) always stays at the outer parameter X.
For every fixed C, the existing general limit of a negative quadratic
exponential absorbs the partner count and the Mertens factor.
There is no correlation import in this step.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

def farF (f : ℕ → ℕ) (X u : ℝ) : ℝ :=
  ((farPairsF f (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (LambertDigits.Collision.H X)).card : ℝ) / u

def farErrorF (C : ℕ) (X : ℝ) : ℝ :=
  2 * (C : ℝ) * Real.logb 2 (2 * X) *
    (3 / 2 : ℝ) ^ (-((LambertDigits.Collision.H X / C : ℕ) : ℝ)) *
      Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2))

theorem far_f_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ} (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {X u : ℝ} (hu : 1 ≤ u) (huX : u ≤ X) :
    farF f X u ≤ farErrorF C X := by
  have hu0 : 0 < u := by linarith
  let S : Finset ℕ := Ioc ⌊u⌋₊ ⌊2 * u⌋₊
  let N : ℕ := ⌊2 * u⌋₊
  have hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N := by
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
  have hlog0 : 0 ≤ Real.logb 2 (2 * X) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlogC : ((C * Nat.log 2 N : ℕ) : ℝ) ≤ (C : ℝ) * Real.logb 2 (2 * X) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg C)
  have hpsum : (∑ p ∈ N.primesLE, (p : ℝ)⁻¹) ≤ primeReciprocal (3 * X) := by
    change primeReciprocal (2 * u) ≤ primeReciprocal (3 * X)
    exact prime_reciprocal_mono_far (by linarith)
  have hexp :
      Real.exp (((3 / 2 : ℝ) - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ +
        momentError (3 / 2)) ≤
      Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz0 : 0 ≤ (3 / 2 : ℝ) ^ (-((LambertDigits.Collision.H X / C : ℕ) : ℝ)) :=
    Real.rpow_nonneg (by norm_num) _
  have hmul := mul_le_mul
    (mul_le_mul_of_nonneg_right hlogC hz0) hNle (Nat.cast_nonneg N)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg C) hlog0) hz0)
  have hnum := mul_le_mul hmul hexp (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg C) hlog0) hz0)
      (by positivity : 0 ≤ 2 * u))
  have hpairs := far_pairs_f_moment_le hf hCpos hC S N (LambertDigits.Collision.H X) hS
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  calc
    farF f X u ≤
        (((C * Nat.log 2 N : ℕ) : ℝ) *
          (3 / 2 : ℝ) ^ (-((LambertDigits.Collision.H X / C : ℕ) : ℝ)) * (N : ℝ) *
          Real.exp (((3 / 2 : ℝ) - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ +
            momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hpairs hu0.le
    _ ≤ ((C : ℝ) * Real.logb 2 (2 * X) *
        (3 / 2 : ℝ) ^ (-((LambertDigits.Collision.H X / C : ℕ) : ℝ)) * (2 * u) *
          Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hnum hu0.le
    _ = farErrorF C X := by
      unfold farErrorF
      field_simp

theorem far_f_nonneg (f : ℕ → ℕ) (X : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ farF f X u := by
  unfold farF
  positivity

theorem far_error_f_nonneg (C : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    0 ≤ farErrorF C X := by
  have hh : 0 ≤ Real.logb 2 (2 * X) := Real.logb_nonneg (by norm_num) (by linarith)
  unfold farErrorF
  positivity

/-- The only analytic limit is the existing general quadratic-exponential limit. -/
theorem far_error_f_tendsto (C : ℕ) (hCpos : 1 ≤ C) :
    Tendsto (farErrorF C) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := LambertDigits.Arithmetic.Model.PaperArray.primeReciprocal_threeY_upper
  let a : ℝ := Real.log (3 / 2) / C
  let A : ℝ := B / 2 + momentError (3 / 2) + Real.log (3 / 2)
  have hCr : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hlogz : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have ha : 0 < a := div_pos hlogz hCr
  have hlim : Tendsto (fun X => ((4 * (C : ℝ) / Real.log 2) * Real.exp A) *
      Real.exp ((3 / 2 : ℝ) * lambda X - a * lambda X ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((LambertDigits.Arithmetic.Model.exp_negative_quadratic_tendsto ha (3 / 2)).comp lambda_tendsto).const_mul
        ((4 * (C : ℝ) / Real.log 2) * Real.exp A)
  apply squeeze_zero'
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
        exact far_error_f_nonneg C hX) ?_ hlim
  filter_upwards [hB, eventually_ge_atTop (2 : ℝ)] with X hBX hX
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogup : Real.logb 2 (2 * X) ≤ (2 / Real.log 2) * Real.exp (lambda X) := by
    have hh : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    calc
      Real.logb 2 (2 * X) = (Real.log 2 + Real.log X) / Real.log 2 := by
        rw [Real.logb, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne']
      _ ≤ (2 * Real.log X) / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith) hlog2.le
      _ = (2 / Real.log 2) * Real.exp (lambda X) := by
        rw [lambda, Real.exp_log hlogX]
        ring
  have hH : lambda X ^ (2 : ℕ) ≤ (LambertDigits.Collision.H X : ℝ) := Nat.le_ceil _
  have hquot : LambertDigits.Collision.H X < (LambertDigits.Collision.H X / C + 1) * C :=
    (Nat.div_lt_iff_lt_mul (show 0 < C by omega)).mp
      (Nat.lt_succ_self (LambertDigits.Collision.H X / C))
  have hquotR : (LambertDigits.Collision.H X : ℝ) <
      (((LambertDigits.Collision.H X / C : ℕ) : ℝ) + 1) * C := by exact_mod_cast hquot
  have hquad : a * lambda X ^ 2 ≤
      Real.log (3 / 2) * (((LambertDigits.Collision.H X / C : ℕ) : ℝ) + 1) := by
    calc
      _ ≤ a * ((((LambertDigits.Collision.H X / C : ℕ) : ℝ) + 1) * C) :=
        mul_le_mul_of_nonneg_left (hH.trans hquotR.le) ha.le
      _ = _ := by dsimp [a]; field_simp
  have hB' : primeReciprocal (3 * X) ≤ lambda X + B := hBX
  have hexp : lambda X + Real.log (3 / 2) * (-((LambertDigits.Collision.H X / C : ℕ) : ℝ)) +
      (1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2) ≤
        A + ((3 / 2 : ℝ) * lambda X - a * lambda X ^ 2) := by
    dsimp [A]
    nlinarith
  calc
    farErrorF C X ≤
        2 * (C : ℝ) * ((2 / Real.log 2) * Real.exp (lambda X)) *
          (3 / 2 : ℝ) ^ (-((LambertDigits.Collision.H X / C : ℕ) : ℝ)) *
            Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
      unfold farErrorF
      gcongr
    _ = (4 * (C : ℝ) / Real.log 2) * Real.exp
        (lambda X + Real.log (3 / 2) * (-((LambertDigits.Collision.H X / C : ℕ) : ℝ)) +
          (1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      simp_rw [Real.exp_add]
      ring
    _ ≤ (4 * (C : ℝ) / Real.log 2) *
        Real.exp (A + ((3 / 2 : ℝ) * lambda X - a * lambda X ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = ((4 * (C : ℝ) / Real.log 2) * Real.exp A) *
        Real.exp ((3 / 2 : ℝ) * lambda X - a * lambda X ^ 2) := by
      rw [Real.exp_add]
      ring

/-- Uniformity only on the inner scale band, for fixed f and fixed C. -/
theorem far_f_uniform {f : ℕ → ℕ} (hf : additive f) {C : ℕ} (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X → farF f X u ≤ ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (far_error_f_tendsto C hCpos).eventually (ge_mem_nhds hε)] with X hX hbound
  intro u hu huX
  have hsqrt : (1 : ℝ) ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX
  exact (far_f_le hf hCpos hC (hsqrt.trans hu) huX).trans hbound

#print axioms far_f_le
#print axioms far_error_f_tendsto
#check @far_f_uniform
#print axioms far_f_uniform

end LambertDigits.Additive.Model
