import LambertDigits.Pisot.Rates.RecoveryScalarBounds
import LambertDigits.Pisot.Rates.RecoverySourceAtMass
import LambertDigits.Rates.Effective.TailThreshold

/-! # Explicit mass bounds for both spectral recovery tails -/

noncomputable section
open Finset Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Rates.Effective
open LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open scoped Classical

namespace LambertDigits.Pisot.Rates

theorem recovery_source_moment_of_mass {a : ℕ} (d : MStarDataDiv a) (Y : ℕ)
    (hmass : tailMassThreshold d 2≤lambda d Y) :
    activePisotMoment d (sourceMomentConstant d) (N d Y) (D d Y) ≤
      (sourceMomentConstant d*exp (1/2))*lambda d Y*exp (lambda d Y/2) := by
  have hC := (sourceMomentConstant_pos d).le
  have hL : 0 < lambda d Y := d.activeScale_pos (Y:ℝ)
  have hbase := (le_max_left _ _).trans hmass
  have hD := dilation_le_quarter_mass d 2 Y hbase
  have hD' : (D d Y:ℝ)≤lambda d Y := by
    have hpos := d.activeScale_pos (Y:ℝ)
    change 0<lambda d Y at hpos
    linarith
  have hA := sample_mass_le_of_tailThreshold d 2 Y hmass
  have he : exp (d.activeScale (4*(N d Y:ℝ))/2)≤exp (1/2)*exp (lambda d Y/2) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    change activeMass d.P₀ (4*(N d Y:ℝ))/2≤_
    linarith
  unfold activePisotMoment
  calc
    _ ≤ (sourceMomentConstant d*lambda d Y)*(exp (1/2)*exp (lambda d Y/2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD' hC) he (exp_pos _).le (by positivity)
    _ = _ := by ring

theorem mass_square_le_sample {a : ℕ} (d : MStarDataDiv a) (Y : ℕ)
    (hmass : arithmeticMassThreshold d 2≤lambda d Y) : (lambda d Y)^2≤N d Y := by
  have hl := mass_ge_4096 d 2 Y hmass
  have hp := fourth_power_le_log_scale d Y hl
  have hlog := log_le_self (Nat.cast_nonneg Y : (0:ℝ)≤Y)
  have hYN : (Y:ℝ)≤N d Y := by exact_mod_cast Y_le_N d Y
  have hs : 1≤92*(lambda d Y)^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (lambda d Y))
  nlinarith only [hh,hp,hlog,hYN]

theorem near_scaled_bound {M C L r : ℝ} (H : ℕ)
    (hC : 0≤C) (hL : 0≤L) (hr0 : 0≤r) (hr1 : r<1)
    (hM : M≤C*L*exp (L/2)) (hcut : r^(H+1)≤exp (-4*L)) :
    (M*r^(H+1)/(1-r))*exp (3*L)≤(C/(1-r))*L*exp (-L/2) := by
  have hh := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul hM hcut (pow_nonneg hr0 _) (by positivity)) (sub_pos.mpr hr1).le)
    (exp_pos (3*L)).le
  apply hh.trans_eq
  have he : exp (L/2)*exp (-4*L)*exp (3*L)=exp (-L/2) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  calc
    _ = (C/(1-r))*L*(exp (L/2)*exp (-4*L)*exp (3*L)) := by ring
    _ = _ := by rw [he]

def recoveryNearConstant {a q : ℕ} (d : MStarDataDiv a)
    (β B ρ : ℝ) (v : Fin q→ℝ) (J : ℕ) : ℝ :=
  (J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent*
    (‖v‖^d.tailExponent*(sourceMomentConstant d*exp (1/2))/(1-(β^d.tailExponent)⁻¹)+
      (sourceMomentConstant d*exp (1/2))*B^d.tailExponent/(1-ρ^d.tailExponent))

def recoveryFarRatio {a : ℕ} (d : MStarDataDiv a) (β : ℝ) : ℝ :=
  sqrt (sqrt ((β^d.tailExponent)⁻¹))

def recoveryFarConstant {a q : ℕ} (d : MStarDataDiv a)
    (β : ℝ) (v : Fin q→ℝ) (J : ℕ) : ℝ :=
  (J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent*‖v‖^d.tailExponent*
    (2*momentConstant d*(β^d.tailExponent)⁻¹)/(1-recoveryFarRatio d β)^3

/-- A closed active-mass threshold for the finite two-sided recovery
and its bit-entropy cost; every component is an explicit real term. -/
def recoveryMassThreshold {a q : ℕ} (d : MStarDataDiv a)
    (β B ρ padding : ℝ) (v : Fin q→ℝ) (J : ℕ) : ℝ :=
  max (signedArithmeticMassThreshold d padding)
    (max (tailMassThreshold d 2)
      (max (32*recoveryNearConstant d β B ρ v J)
        (max (2*recoveryFarConstant d β v J)
          (max (4/(-log (recoveryFarRatio d β)))
            (max 1 (4*(3/log 2+logb 2 (J^q))))))))

theorem recovery_scaled_majorant_of_mass {a q : ℕ} (d : MStarDataDiv a)
    {β B ρ padding : ℝ} (v : Fin q→ℝ) (J : ℕ)
    (hβ : 1<β) (hB : 0≤B) (hρ0 : 0<ρ) (hρ1 : ρ<1)
    (hforward : 4≤padding*(d.tailExponent*log β))
    (hbackward : 4≤padding*(d.tailExponent*(-log ρ)))
    (Y : ℕ) (hmass : recoveryMassThreshold d β B ρ padding v J≤lambda d Y) :
    ((J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent*
      recoveryMomentMajorant d β B ρ padding
        (sourceMomentConstant d) (momentConstant d) v Y)*exp (3*lambda d Y)≤1 := by
  have htests := hmass
  simp only [recoveryMassThreshold,max_le_iff] at htests
  obtain ⟨_,htail,hnear,hfar,hfarScale,hL1,_⟩ := htests
  have hL : 0<lambda d Y := zero_lt_one.trans_le hL1
  let r := (β^d.tailExponent)⁻¹
  let s := sqrt r
  let t := sqrt s
  let C := sourceMomentConstant d*exp (1/2)
  let A := (J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent
  let V := ‖v‖^d.tailExponent
  let M := activePisotMoment d (sourceMomentConstant d) (N d Y) (D d Y)
  let L := lambda d Y
  have hbpow : 1<β^d.tailExponent := one_lt_rpow hβ d.tailExponent_pos
  have hr0 : 0<r := inv_pos.mpr (zero_lt_one.trans hbpow)
  have hr1 : r<1 := inv_lt_one_of_one_lt₀ hbpow
  have hs0 : 0<s := sqrt_pos.mpr hr0
  have hs1 : s<1 := by simpa [s] using sqrt_lt_sqrt hr0.le hr1
  have ht0 : 0<t := sqrt_pos.mpr hs0
  have ht1 : t<1 := by simpa [t] using sqrt_lt_sqrt hs0.le hs1
  have hrb0 : 0≤ρ^d.tailExponent := rpow_nonneg hρ0.le _
  have hrb1 : ρ^d.tailExponent<1 := rpow_lt_one hρ0.le hρ1 d.tailExponent_pos
  have hC : 0≤C := mul_nonneg (sourceMomentConstant_pos d).le (exp_pos _).le
  have hA : 0≤A := by dsimp [A]; positivity
  have hV : 0≤V := rpow_nonneg (norm_nonneg _) _
  have hBpow : 0≤B^d.tailExponent := rpow_nonneg hB _
  have hM : M≤C*L*exp (L/2) := recovery_source_moment_of_mass d Y htail
  have hnf := near_scaled_bound (multiplicativeH d padding Y) hC hL.le hr0.le hr1 hM
    (recoveryPadding_forward_decay d hβ hforward Y)
  have hnb := near_scaled_bound (multiplicativeH d padding Y) hC hL.le hrb0 hrb1 hM
    (recoveryPadding_backward_decay d hρ0 hρ1 hbackward Y)
  have hN := mass_square_le_sample d Y ((le_max_left _ _).trans htail)
  have htp : t^(N d Y)*exp (3*L)≤exp (-L) :=
    far_power_scaled_of_mass ht0 ht1 hL.le _ hN hfarScale
  have htf : LambertDigits.Pisot.Transfer.natTail (fun j:ℕ => ((j:ℝ)+1)*s^j) (N d Y)*exp (3*L)≤
      exp (-L)/(1-t)^3 := by
    have hh := mul_le_mul_of_nonneg_right (linear_tail_closed_bound hs0 hs1 (N d Y))
      (exp_pos (3*L)).le
    apply hh.trans
    change t^(N d Y)/(1-t)^3*exp (3*L)≤_
    calc
      _ = (t^(N d Y)*exp (3*L))/(1-t)^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right htp (pow_nonneg (sub_pos.mpr ht1).le _)
  have hnear0 : 0≤recoveryNearConstant d β B ρ v J := by
    unfold recoveryNearConstant
    have hrf : 0<1-(β^d.tailExponent)⁻¹ := sub_pos.mpr hr1
    have hrb : 0<1-ρ^d.tailExponent := sub_pos.mpr hrb1
    have hC1 := (sourceMomentConstant_pos d).le
    positivity
  have hfar0 : 0≤recoveryFarConstant d β v J := by
    unfold recoveryFarConstant
    have hden : 0<1-recoveryFarRatio d β := sub_pos.mpr ht1
    have hC2 := (momentConstant_pos d).le
    have hr := hr0.le
    change 0≤(J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent*‖v‖^d.tailExponent*
      (2*momentConstant d*r)/(1-recoveryFarRatio d β)^3
    positivity
  have hn := near_absorption_of_mass hnear0 hL hnear
  have hf := far_absorption_of_mass hfar0 hL hfar
  have hscaled :
      ((J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent*
        recoveryMomentMajorant d β B ρ padding (sourceMomentConstant d) (momentConstant d) v Y)*
          exp (3*lambda d Y) ≤
      recoveryNearConstant d β B ρ v J*L*exp (-L/2)+
        recoveryFarConstant d β v J*exp (-L) := by
    have hnf' := mul_le_mul_of_nonneg_left hnf (mul_nonneg hA hV)
    have hnb' := mul_le_mul_of_nonneg_left hnb (mul_nonneg hA hBpow)
    have htf' := mul_le_mul_of_nonneg_left htf
      (show 0≤A*V*(2*momentConstant d*r) by have hc := (momentConstant_pos d).le; positivity)
    have hh := add_le_add (add_le_add hnf' hnb') htf'
    convert hh using 1 <;>
      dsimp [recoveryMomentMajorant,recoveryNearConstant,recoveryFarConstant,recoveryFarRatio,
        M,C,A,V,L,r,s,t] <;> ring
  exact hscaled.trans (by change _≤1; linarith)

#print axioms recovery_source_moment_of_mass
#print axioms mass_square_le_sample
#print axioms near_scaled_bound
#print axioms recovery_scaled_majorant_of_mass

end LambertDigits.Pisot.Rates
