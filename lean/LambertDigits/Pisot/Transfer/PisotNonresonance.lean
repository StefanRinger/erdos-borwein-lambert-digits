import LambertDigits.Pisot.Transfer.CompanionMatrixSpectrum
import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-! # Elementary multiplicative independence in the noninteger Pisot case -/

noncomputable section
open LambertDigits.Pisot.Geometry Polynomial
open scoped Classical
namespace LambertDigits.Pisot.Transfer

theorem pisot_pow_ne_nat_pow {β : ℝ} (hβ : IsPisot β)
    (hq : 2 ≤ pisotDegree β) {a : ℕ} (ha : 1 ≤ a)
    {m : ℕ} (hm : 0 < m) (n : ℕ) : β ^ m ≠ (a : ℝ) ^ n := by
  intro heq
  let p : Polynomial ℤ := X ^ m - C ((a : ℤ) ^ n)
  have hroot : Polynomial.aeval β p = 0 := by
    simp only [p,map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
      Int.cast_pow,Int.cast_natCast]
    exact sub_eq_zero.mpr heq
  have hd : minpoly ℤ β ∣ p := minpoly.isIntegrallyClosed_dvd hβ.2.1 hroot
  obtain ⟨z,hzinj,hzroot,i₀,hz₀,hstable⟩ := pisot_distinct_roots hβ
  letI : Nontrivial (Fin (pisotDegree β)) := Fin.nontrivial_iff_two_le.mpr hq
  obtain ⟨i,hi⟩ := exists_ne i₀
  have hpz : Polynomial.aeval (z i) p = 0 :=
    Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom ℂ) (z i) hd (hzroot i)
  have hpow : z i ^ m = (a : ℂ) ^ n := by
    simpa only [p,map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
      Int.cast_pow,Int.cast_natCast,map_natCast,sub_eq_zero] using hpz
  have hnorm := congrArg norm hpow
  simp only [norm_pow,Complex.norm_natCast] at hnorm
  have hlt : ‖z i‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) (hstable i hi) hm.ne'
  have hge : (1 : ℝ) ≤ (a : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast ha)
  linarith

theorem irrational_pisot_log_ratio {β : ℝ} (hβ : IsPisot β)
    (hq : 2 ≤ pisotDegree β) {a : ℕ} (ha : 2 ≤ a) :
    Irrational (Real.log β / Real.log (a : ℝ)) := by
  have ha1 : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have ha0 : (0 : ℝ) < a := lt_trans zero_lt_one ha1
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ.1
  have hloga := Real.log_pos ha1
  have hratio0 : 0 < Real.log β / Real.log (a : ℝ) := div_pos (Real.log_pos hβ.1) hloga
  change ¬∃ z : ℚ, (z : ℝ) = Real.log β / Real.log (a : ℝ)
  rintro ⟨z,hz⟩
  have hzR : (0 : ℝ) < z := by rw [hz]; exact hratio0
  have hzpos : (0 : ℚ) < z := Rat.cast_pos.mp hzR
  have hnum : 0 < z.num := Rat.num_pos.mpr hzpos
  have hnumEq : ((z.num.toNat : ℕ) : ℤ) = z.num := Int.toNat_of_nonneg hnum.le
  have hnumR : (z.num.toNat : ℝ) = (z.num : ℝ) := by exact_mod_cast hnumEq
  have hr : Real.log β / Real.log (a : ℝ) = (z.num.toNat : ℝ) / z.den := by
    rw [← hz,Rat.cast_def,hnumR]
  have hden : (z.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_pos.ne'
  have hmul := (div_eq_div_iff hloga.ne' hden).mp hr
  have hlogs : Real.log (β ^ z.den) = Real.log ((a : ℝ) ^ z.num.toNat) := by
    rw [Real.log_pow,Real.log_pow]
    nlinarith
  have hpowers := Real.log_injOn_pos (pow_pos hβ0 z.den) (pow_pos ha0 z.num.toNat) hlogs
  exact pisot_pow_ne_nat_pow hβ hq (by omega : 1 ≤ a) z.den_pos z.num.toNat hpowers

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.pisot_pow_ne_nat_pow
#print axioms LambertDigits.Pisot.Transfer.irrational_pisot_log_ratio
