import LambertDigits.Probability.WindowPoisson

/-!
# The finite window interface S-W

The explicit constant and modulus depend only on r, L, b_w, κ, ε.
In the interface theorem, quantifiers over the reading field, J, k
and all geometry parameters independent of arithmetic appear only
after the choice of δ.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- F6 specialized to one supported window, uniform in every Fourier parameter. -/
theorem window_char_poisson_le {r : ℕ} {kappa bw L : ℝ}
    (W : WindowScheme F r kappa bw) (s : S) (w : Fin r → Fin J)
    (hw : w ∈ W.window s) (theta : Fin r → ℝ) (lam : S → Fin J → ℝ)
    (hL : 0 ≤ L) (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) :
    ‖F.windowChar s w theta - F.poissonKernel s w lam theta‖ ≤
      windowConstant r L *
        (expectation (F.P s) (F.windowDeviation s w lam) +
          expectation (F.P s) (F.windowSquares s w)) := by
  let U := expectation (F.P s) (F.windowDeviation s w lam)
  let V := expectation (F.P s) (F.windowSquares s w)
  let a := F.windowAlpha s w theta
  let b := F.windowExponent s w lam theta
  let K := windowK0 r L
  have hU : 0 ≤ U := expectation_nonneg (F.P_nonneg s) (F.window_deviation_nonneg s w lam)
  have hV : 0 ≤ V := expectation_nonneg (F.P_nonneg s) (F.window_squares_nonneg s w)
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hE := expectation_mono (F.P_nonneg s) (F.window_endpoint_epsilon_le s w theta lam)
  rw [expectation_add, expectation_const_mul, expectation_const_mul] at hE
  change expectation (F.P s) (fun x => min 1 (endpointEpsilon a b x)) ≤
    2 * U + 4 * (r : ℝ) * V at hE
  have hB := expectation_mono (F.P_nonneg s) (F.window_endpoint_bad_le s w theta lam hlamL)
  rw [expectation_add, expectation_const_mul] at hB
  change expectation (F.P s) (fun x => if endpointGood K a x then 0 else 1) ≤
    U + 16 * (r : ℝ) * V at hB
  have hEb : 0 ≤ expectation (F.P s) (fun x => min 1 (endpointEpsilon a b x)) :=
    expectation_nonneg (F.P_nonneg s) (fun x => le_min zero_le_one (endpoint_epsilon_nonneg a b x))
  have hBb : 0 ≤ expectation (F.P s) (fun x => if endpointGood K a x then (0 : ℝ) else 1) :=
    expectation_nonneg (F.P_nonneg s) (fun x => by split_ifs <;> norm_num)
  have hb : ‖b‖ ≤ 2 * (r : ℝ) * L := F.window_exponent_norm_le s w theta lam hlam0 hlamL
  have hC1 : 2 * Real.exp (3 * K + ‖b‖) ≤ 2 * Real.exp (3 * K + 2 * (r : ℝ) * L) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.exp_le_exp.mpr (by linarith)
  have hC2 : 1 + Real.exp (2 * K + ‖b‖) ≤ 1 + Real.exp (2 * K + 2 * (r : ℝ) * L) := by
    apply add_le_add le_rfl
    exact Real.exp_le_exp.mpr (by linarith)
  have hend := endpoint_product (F.P_nonneg s) (F.P_sum s) K (window_k0_ge_one r hL)
    (F.windowGamma w theta) a
    (F.window_gamma_adapted w theta)
    (F.window_alpha_predictable s w theta)
    (F.window_alpha_conditional s w theta)
    (F.window_gamma_norm_one W s w hw theta) b
  rw [← F.window_char_eq_expectation_c_product W s w hw theta] at hend
  change ‖F.windowChar s w theta - F.poissonKernel s w lam theta‖ ≤ _ at hend
  have h1 : 2 * U + 4 * (r : ℝ) * V ≤ (2 + 4 * (r : ℝ)) * (U + V) := by
    nlinarith [mul_nonneg hr hU]
  have h2 : U + 16 * (r : ℝ) * V ≤ (1 + 16 * (r : ℝ)) * (U + V) := by
    nlinarith [mul_nonneg hr hU]
  calc
    _ ≤ 2 * Real.exp (3 * K + ‖b‖) * expectation (F.P s) (fun x => min 1 (endpointEpsilon a b x)) +
        (1 + Real.exp (2 * K + ‖b‖)) *
          expectation (F.P s) (fun x => if endpointGood K a x then 0 else 1) := hend
    _ ≤ 2 * Real.exp (3 * K + 2 * (r : ℝ) * L) * (2 * U + 4 * (r : ℝ) * V) +
        (1 + Real.exp (2 * K + 2 * (r : ℝ) * L)) * (U + 16 * (r : ℝ) * V) :=
      add_le_add (mul_le_mul hC1 hE hEb (by positivity))
        (mul_le_mul hC2 hB hBb (by positivity))
    _ ≤ 2 * Real.exp (3 * K + 2 * (r : ℝ) * L) * ((2 + 4 * (r : ℝ)) * (U + V)) +
        (1 + Real.exp (2 * K + 2 * (r : ℝ) * L)) * ((1 + 16 * (r : ℝ)) * (U + V)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by dsimp only [windowConstant, K, U, V]; ring

/-- Initial averaging and averaging inside each fixed window family preserve the
absolute characteristic error. No cancellation between windows is used. -/
theorem window_error_le_uv {r : ℕ} {kappa bw L : ℝ}
    (W : WindowScheme F r kappa bw) (theta : Fin r → ℝ) (lam : S → Fin J → ℝ)
    (hL : 0 ≤ L) (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) :
    F.windowError W lam theta ≤
      windowConstant r L * (F.windowU W lam + F.windowV W) := by
  have hu (s : S) (w : Fin r → Fin J) :
      expectation (F.P s) (F.windowDeviation s w lam) =
        ∑ j, expectation (F.P s) (fun x => min 1 |F.Lambda s x (w j) - lam s (w j)|) :=
    expectation_sum (F.P s) (fun j x => min 1 |F.Lambda s x (w j) - lam s (w j)|)
  have hv (s : S) (w : Fin r → Fin J) :
      expectation (F.P s) (F.windowSquares s w) =
        ∑ j, expectation (F.P s) (fun x => ∑ i, (F.p s i x (w j)) ^ 2) :=
    expectation_sum (F.P s) (fun j x => ∑ i, (F.p s i x (w j)) ^ 2)
  have hpt (s : S) :
      (∑ w ∈ W.window s, ‖F.windowChar s w theta - F.poissonKernel s w lam theta‖) ≤
        windowConstant r L *
          ((∑ w ∈ W.window s, ∑ j, expectation (F.P s)
              (fun x => min 1 |F.Lambda s x (w j) - lam s (w j)|)) +
            ∑ w ∈ W.window s, ∑ j, expectation (F.P s)
              (fun x => ∑ i, (F.p s i x (w j)) ^ 2)) := by
    calc
      _ ≤ ∑ w ∈ W.window s, windowConstant r L *
          (expectation (F.P s) (F.windowDeviation s w lam) +
            expectation (F.P s) (F.windowSquares s w)) :=
        Finset.sum_le_sum fun w hw => F.window_char_poisson_le W s w hw theta lam hL hlam0 hlamL
      _ = _ := by
        simp only [hu, hv, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  unfold windowError windowU windowV windowCellMean
  calc
    _ ≤ ∑ s, F.π s * (windowConstant r L *
        ((∑ w ∈ W.window s, ∑ j, expectation (F.P s)
            (fun x => min 1 |F.Lambda s x (w j) - lam s (w j)|)) +
          ∑ w ∈ W.window s, ∑ j, expectation (F.P s)
            (fun x => ∑ i, (F.p s i x (w j)) ^ 2)) / (W.window s).card) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hpt s) (Nat.cast_nonneg _)) (F.π_nonneg s)
    _ = _ := by
      let u : S → ℝ := fun s => ∑ w ∈ W.window s, ∑ j,
        expectation (F.P s) (fun x => min 1 |F.Lambda s x (w j) - lam s (w j)|)
      let v : S → ℝ := fun s => ∑ w ∈ W.window s, ∑ j,
        expectation (F.P s) (fun x => ∑ i, (F.p s i x (w j)) ^ 2)
      change (∑ s, F.π s * (windowConstant r L * (u s + v s) / (W.window s).card)) =
        windowConstant r L * ((∑ s, F.π s * (u s / (W.window s).card)) +
          ∑ s, F.π s * (v s / (W.window s).card))
      calc
        _ = ∑ s, (windowConstant r L * (F.π s * (u s / (W.window s).card)) +
            windowConstant r L * (F.π s * (v s / (W.window s).card))) := by
          apply Finset.sum_congr rfl
          intro s _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring

/-- The explicit finite estimate before choosing a modulus. The two inputs
remain separate: the stopped quadratic rest and the conditional square sum. -/
theorem window_error_le_remainder {r : ℕ} {kappa bw L S2Bound : ℝ}
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J)
    (W : WindowScheme F r kappa bw) (hkappa : 0 < kappa) (hbw : 0 ≤ bw)
    (theta : Fin r → ℝ) (lam : S → Fin J → ℝ)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hS2 : F.S2 ≤ S2Bound) :
    F.windowError W lam theta ≤ windowConstant r L * (bw / kappa) *
      (F.restA I c (L + 2) S2Bound lam / (J : ℝ) +
        Real.sqrt (F.restA I c (L + 2) S2Bound lam / (J : ℝ)) + S2Bound / (J : ℝ)) := by
  have hL := F.target_bound_nonneg hJ lam hlam0 hlamL
  have hU := (F.window_u_le W hJ hkappa hbw lam).trans
    (mul_le_mul_of_nonneg_left (F.compensator_finite_one G hJ lam hlam0 hlamL hS2)
      (div_nonneg hbw hkappa.le))
  have hV := (F.window_v_le W hJ hkappa hbw).trans
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hS2 (Nat.cast_nonneg J)) (div_nonneg hbw hkappa.le))
  calc
    _ ≤ windowConstant r L * (F.windowU W lam + F.windowV W) :=
      F.window_error_le_uv W theta lam hL hlam0 hlamL
    _ ≤ windowConstant r L *
        ((bw / kappa) * (F.restA I c (L + 2) S2Bound lam / (J : ℝ) +
          Real.sqrt (F.restA I c (L + 2) S2Bound lam / (J : ℝ))) +
            (bw / kappa) * (S2Bound / (J : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hU hV) (window_constant_pos r L).le
    _ = _ := by ring

end ReadField

/-- A positive modulus independent of all finite probability arrays. -/
def windowDelta (r : ℕ) (L bw kappa epsilon : ℝ) : ℝ :=
  (min 1 (epsilon / (3 * (windowConstant r L * (bw / kappa) + 1)))) ^ 2

theorem window_delta_pos (r : ℕ) (L : ℝ) {bw kappa epsilon : ℝ}
    (hbw : 0 ≤ bw) (hkappa : 0 < kappa) (hepsilon : 0 < epsilon) :
    0 < windowDelta r L bw kappa epsilon := by
  unfold windowDelta
  apply sq_pos_of_pos
  apply lt_min zero_lt_one
  apply div_pos hepsilon
  have hC := (window_constant_pos r L).le
  positivity

private theorem window_modulus_budget {D epsilon : ℝ}
    (hD : 0 ≤ D) (hepsilon : 0 < epsilon) :
    let delta := (min 1 (epsilon / (3 * (D + 1)))) ^ 2
    D * (2 * delta + Real.sqrt delta) ≤ epsilon := by
  let t := min 1 (epsilon / (3 * (D + 1)))
  have hden : 0 < 3 * (D + 1) := by positivity
  have ht0 : 0 ≤ t := (lt_min zero_lt_one (div_pos hepsilon hden)).le
  have ht1 : t ≤ 1 := min_le_left _ _
  have hte : t ≤ epsilon / (3 * (D + 1)) := min_le_right _ _
  have hpay : 3 * (D + 1) * t ≤ epsilon := by
    have h := (le_div_iff₀ hden).mp hte
    nlinarith
  change D * (2 * t ^ 2 + Real.sqrt (t ^ 2)) ≤ epsilon
  rw [Real.sqrt_sq ht0]
  have hsmall : 2 * t ^ 2 + t ≤ 3 * t := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsmall hD
  nlinarith

theorem window_delta_budget (r : ℕ) (L : ℝ) {bw kappa epsilon : ℝ}
    (hbw : 0 ≤ bw) (hkappa : 0 < kappa) (hepsilon : 0 < epsilon) :
    (windowConstant r L * (bw / kappa)) *
      (2 * windowDelta r L bw kappa epsilon +
        Real.sqrt (windowDelta r L bw kappa epsilon)) ≤ epsilon :=
  window_modulus_budget
    (mul_nonneg (window_constant_pos r L).le (div_nonneg hbw hkappa.le)) hepsilon

namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- Quantitative S-W under any explicit upper bound for the conditional square sum. -/
theorem window_modulus_finite {r : ℕ} {kappa bw L S2Bound epsilon : ℝ}
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J)
    (W : WindowScheme F r kappa bw) (hkappa : 0 < kappa) (hbw : 0 ≤ bw)
    (hepsilon : 0 < epsilon) (lam : S → Fin J → ℝ)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hS2 : F.S2 ≤ S2Bound)
    (hR : F.restA I c (L + 2) S2Bound lam ≤ windowDelta r L bw kappa epsilon * (J : ℝ))
    (hQ : S2Bound ≤ windowDelta r L bw kappa epsilon * (J : ℝ)) :
    ∀ theta : Fin r → ℝ, F.windowError W lam theta ≤ epsilon := by
  intro theta
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hR' := (div_le_iff₀ hJr).mpr hR
  have hQ' := (div_le_iff₀ hJr).mpr hQ
  have hroot := Real.sqrt_le_sqrt hR'
  have hsum : F.restA I c (L + 2) S2Bound lam / (J : ℝ) +
      Real.sqrt (F.restA I c (L + 2) S2Bound lam / (J : ℝ)) + S2Bound / (J : ℝ) ≤
      2 * windowDelta r L bw kappa epsilon + Real.sqrt (windowDelta r L bw kappa epsilon) := by
    linarith
  exact (F.window_error_le_remainder G hJ W hkappa hbw theta lam hlam0 hlamL hS2).trans
    ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (window_constant_pos r L).le (div_nonneg hbw hkappa.le))).trans
        (window_delta_budget r L hbw hkappa hepsilon))

end ReadField

/-- Paper form with the actual conditional sum S₂. The modulus precedes every
finite alphabet, Fintype instance, array dimension and geometric parameter. -/
theorem window_uniform_finite (r : ℕ) (L bw kappa epsilon : ℝ)
    (_hr : 0 < r) (_hL : 0 < L) (hbw : 0 < bw) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (S : Type*) [Fintype S] (J k : ℕ) (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        ∀ (W : WindowScheme F r kappa bw) (lam : S → Fin J → ℝ),
          (∀ s a, 0 ≤ lam s a) → (∀ s a, lam s a ≤ L) →
          F.restA I c (L + 2) F.S2 lam ≤ delta * (J : ℝ) →
          F.S2 ≤ delta * (J : ℝ) →
          ∀ theta : Fin r → ℝ, F.windowError W lam theta ≤ epsilon := by
  refine ⟨windowDelta r L bw kappa epsilon,
    window_delta_pos r L hbw.le hkappa hepsilon, ?_⟩
  intro S _ J k F I c mStar m G hJ W lam hlam0 hlamL hR hQ
  exact F.window_modulus_finite G hJ W hkappa hbw.le hepsilon lam hlam0 hlamL le_rfl hR hQ

/-- Interface S-W exactly with S₂*, in a genuinely data-independent quantifier
order. Both small quantities remain separate hypotheses. -/
theorem interface_sw (r : ℕ) (L bw kappa epsilon : ℝ)
    (_hr : 0 < r) (_hL : 0 < L) (hbw : 0 < bw) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (S : Type*) [Fintype S] (J k : ℕ) (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        ∀ eta : ℝ, 0 < eta → eta ≤ Real.exp (-6) → F.smallReference eta →
        ∀ (W : WindowScheme F r kappa bw) (lam : S → Fin J → ℝ),
          (∀ s a, 0 ≤ lam s a) → (∀ s a, lam s a ≤ L) →
          F.restA I c (L + 2) (F.s2Star I mStar eta) lam ≤ delta * (J : ℝ) →
          F.s2Star I mStar eta ≤ delta * (J : ℝ) →
          ∀ theta : Fin r → ℝ, F.windowError W lam theta ≤ epsilon := by
  refine ⟨windowDelta r L bw kappa epsilon,
    window_delta_pos r L hbw.le hkappa hepsilon, ?_⟩
  intro S _ J k F I c mStar m G hJ eta heta hsmall hq W lam hlam0 hlamL hR hQ
  exact F.window_modulus_finite G hJ W hkappa hbw.le hepsilon lam hlam0 hlamL
    (F.antipinning G heta hsmall hq) hR hQ

#print axioms ReadField.window_char_poisson_le
#print axioms ReadField.window_error_le_uv
#print axioms ReadField.window_modulus_finite
#print axioms window_uniform_finite
#print axioms interface_sw

end LambertDigits.Probability
