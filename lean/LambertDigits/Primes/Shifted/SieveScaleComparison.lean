import LambertDigits.Primes.Shifted.RealScales

/-! # Uniform comparison of the shifted-prime sieve errors

All constants below are independent of the generating weight and of
the prime-factor threshold. The square-root cutoff and the logarithmic
sieving scale are only numerical parameters in these inequalities.
-/

noncomputable section

namespace LambertDigits.Primes.Shifted

/-- `lem:shifted-omega`: the main sieve term has the
required fourth power of the double logarithm, uniformly in the weight.
-/
theorem sieve_main_scale_compare {u L τ w : ℝ} (hu : 0 < u) (hL : 1 ≤ L)
    (hτ : u/(2*L^2) ≤ τ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    τ^(w-2) ≤ 4*u^(w-2)*L^4 := by
  have hD : 0 < 2*L^2 := by positivity
  have hD1 : 1 ≤ 2*L^2 := by nlinarith
  have hp : (2*L^2)^(2-w) ≤ (2*L^2)^2 := by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hD1 (show 2-w ≤ (2 : ℝ) by linarith)
  calc
    _ ≤ (u/(2*L^2))^(w-2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hτ (by linarith)
    _ = u^(w-2)*(2*L^2)^(2-w) := by
      rw [Real.div_rpow hu.le hD.le, div_eq_mul_inv,
        ← Real.rpow_neg hD.le]
      congr 2
      ring
    _ ≤ u^(w-2)*(2*L^2)^2 :=
      mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hu.le _)
    _ = _ := by ring

/-- `lem:shifted-omega`: the smooth large-part error is
absorbed by two inverse logarithms after the Rankin choice.
-/
theorem sieve_rankin_scale_compare {x u L τ B A : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hxu : Real.log x = u) (huL : Real.log u = L)
    (hL : 1 ≤ L) (hLA : 2*(A+2) ≤ L) (hA : 0 ≤ A)
    (hτ : 0 < τ) (hτupper : τ ≤ u/L^2) (hB : Real.sqrt x ≤ B) :
    B^(-τ⁻¹)*τ^A ≤ u^(-(2 : ℝ)) := by
  have hroot : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hB0 : 0 < B := hroot.trans_le hB
  have hLsq : 0 < L^2 := by positivity
  have hLsq1 : 1 ≤ L^2 := one_le_pow₀ hL
  have hτu : τ ≤ u := hτupper.trans (div_le_self hu.le hLsq1)
  have hc : τ*L^2 ≤ u := (le_div_iff₀ hLsq).mp hτupper
  have hquot : L^2/2 ≤ u/(2*τ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*τ)).mpr
    nlinarith
  have hpow : B^(-τ⁻¹) ≤ Real.exp (-(L^2)/2) := by
    calc
      _ ≤ (Real.sqrt x)^(-τ⁻¹) :=
        Real.rpow_le_rpow_of_nonpos hroot hB (neg_nonpos.mpr (inv_nonneg.mpr hτ.le))
      _ = Real.exp (-u/(2*τ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, Real.rpow_def_of_pos hx, hxu]
        congr 1
        field_simp
      _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hquot)
  have hexp : Real.exp (-(L^2)/2) ≤ u^(-(A+2)) := by
    rw [Real.rpow_def_of_pos hu, huL]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    _ ≤ Real.exp (-(L^2)/2)*τ^A :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hτ.le _)
    _ ≤ Real.exp (-(L^2)/2)*u^A :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le hτu hA) (Real.exp_pos _).le
    _ ≤ u^(-(A+2))*u^A :=
      mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu.le _)
    _ = _ := by rw [← Real.rpow_add hu]; congr 1; ring

/-- `lem:shifted-omega`: the omitted small primes and
the summed absolute sieve errors fit the same inverse-logarithm scale.
-/
theorem sieve_absolute_scale_compare {x u T B : ℝ}
    (hx : 1 ≤ x) (hu : 1 ≤ u) (hT : T ≤ x^((1 : ℝ)/176))
    (hB : B ≤ 2*Real.sqrt x) (_hB0 : 0 ≤ B)
    (hpoly : u^5 ≤ x^((1 : ℝ)/4)) :
    T ≤ x*u^(-(2 : ℝ)) ∧
      B*x^((1 : ℝ)/4)*u^3 ≤ 2*x*u^(-(2 : ℝ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hu2 : u^2 ≤ x^((1 : ℝ)/4) :=
    (pow_le_pow_right₀ hu (by norm_num : 2 ≤ 5)).trans hpoly
  have hT' : T ≤ x^((1 : ℝ)/4) := hT.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hquarter : x^((1 : ℝ)/4)*x^((1 : ℝ)/4) = x^((1 : ℝ)/2) := by
    rw [← Real.rpow_add hx0]
    congr 1
    norm_num
  have hhalf : x^((1 : ℝ)/2) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ)/2 ≤ 1 by norm_num)
  have hTu : T*u^2 ≤ x := by
    calc
      _ ≤ x^((1 : ℝ)/4)*x^((1 : ℝ)/4) :=
        mul_le_mul hT' hu2 (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = x^((1 : ℝ)/2) := hquarter
      _ ≤ x := hhalf
  have hBu : (B*x^((1 : ℝ)/4)*u^3)*u^2 ≤ 2*x := by
    calc
      _ = B*x^((1 : ℝ)/4)*u^5 := by ring
      _ ≤ (2*Real.sqrt x)*x^((1 : ℝ)/4)*x^((1 : ℝ)/4) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hx0.le _))
          hpoly (by positivity) (by positivity)
      _ = 2*x := by
        rw [mul_assoc (2*Real.sqrt x), hquarter, Real.sqrt_eq_rpow]
        rw [show (2*x^((1 : ℝ)/2))*x^((1 : ℝ)/2) =
          2*(x^((1 : ℝ)/2)*x^((1 : ℝ)/2)) by ring,
          ← Real.rpow_add hx0]
        norm_num
  constructor
  · calc
      T ≤ x/u^2 := (le_div_iff₀ (by positivity : 0 < u^2)).mpr hTu
      _ = _ := by rw [Real.rpow_neg hu0.le, Real.rpow_two]; ring
  · calc
      _ ≤ (2*x)/u^2 := (le_div_iff₀ (by positivity : 0 < u^2)).mpr hBu
      _ = _ := by rw [Real.rpow_neg hu0.le, Real.rpow_two]; ring

/-- `lem:shifted-omega`: the target weighted scale
dominates the common error scale uniformly in w and k.
-/
theorem sieve_target_dominates {x u L w k : ℝ}
    (hx : 0 ≤ x) (hu : 1 ≤ u) (hL : 1 ≤ L)
    (hw : 0 < w) (hw1 : w ≤ 1) (hk : 0 ≤ k) :
    x*u^(-(2 : ℝ)) ≤ w^(-k)*x*u^(w-2)*L^4 := by
  have hwk : 1 ≤ w^(-k) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by linarith)
  have hp : u^(-(2 : ℝ)) ≤ u^(w-2) :=
    Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  calc
    _ ≤ x*u^(w-2) := mul_le_mul_of_nonneg_left hp hx
    _ ≤ w^(-k)*x*u^(w-2) := by
      have h := mul_le_mul_of_nonneg_right hwk
        (mul_nonneg hx (Real.rpow_nonneg hu0 (w-2)))
      nlinarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.sieve_main_scale_compare
#print axioms LambertDigits.Primes.Shifted.sieve_rankin_scale_compare
#print axioms LambertDigits.Primes.Shifted.sieve_absolute_scale_compare
#print axioms LambertDigits.Primes.Shifted.sieve_target_dominates
