import LambertDigits.Rates.Effective.MeanConstants
import LambertDigits.Rates.Pisot.Arithmetic.RecoveryMoment

/-! # Explicit constants for the actual bilateral recovery moment

`thm:rate-pisot`: the finite source argument is used with the
displayed local-growth constants. No moment constant is selected from
an asymptotic existence statement.
-/

noncomputable section
open Finset Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Rates.Effective
open LambertDigits.Rates.Pisot.Arithmetic
open scoped Classical

namespace LambertDigits.Pisot.Rates

theorem pisot_source_moment_explicit {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ→ℤ} (hu : ∀ n : ℕ, 0<n → u n=d.coeff n)
    {N Q D e : ℕ} {j : ℤ}
    (hN : 0<N) (hQ : 0<Q) (he : 0<e) (heD : e≤D)
    (hQN : 4*(Q:ℝ)≤N) (hj : |(j:ℝ)|≤N) :
    (∑ n∈LambertDigits.Arithmetic.Model.sample (N:ℝ), LambertDigits.Arithmetic.Model.pointMass (N:ℝ) Q n *
      |zeroExtendedCoefficient (fun m => (u m:ℝ))
        ((LambertDigits.Arithmetic.Model.coverIndex e n:ℤ)+j)|^d.tailExponent) ≤
      sourceMomentConstant d*(D:ℝ)*exp (d.activeScale (4*(N:ℝ))/2) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hfour : ⌊4*(N:ℝ)⌋₊=4*N := by
    rw [show 4*(N:ℝ)=((4*N:ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast]
  have hp := sum_zeroExtended_shift_le (LambertDigits.Arithmetic.Model.sample (N:ℝ)) he j
    (fun m => |(u m:ℝ)|^d.tailExponent) (LambertDigits.Arithmetic.Model.pointMass (N:ℝ) Q)
    (a:=2/(N:ℝ)) (by positivity)
    (fun n _ => point_mass_le_two_div hQ hQN n)
    (fun n hn hpos => shiftedCeiling_le_four_N hN1 he hn (abs_le.mp hj).2 hpos)
  have hsets : Icc 1 (4*N)=Ioc 0 (4*N) := by ext n; simp only [mem_Icc,mem_Ioc]; omega
  simp only [hfour,hsets,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hp
  have hm := activeMeanBound_representation_explicit d hu (4*(N:ℝ)) (by linarith)
  rw [hfour] at hm
  calc
    _ = ∑ n∈LambertDigits.Arithmetic.Model.sample (N:ℝ), LambertDigits.Arithmetic.Model.pointMass (N:ℝ) Q n *
        |zeroExtendedCoefficient (fun m => |(u m:ℝ)|^d.tailExponent)
          ((LambertDigits.Arithmetic.Model.coverIndex e n:ℤ)+j)| := by
      simp only [zeroExtendedCoefficient_fractional u d.tailExponent_pos]
    _ ≤ (e:ℝ)*(2/(N:ℝ))*∑ m∈Ioc 0 (4*N), |(u m:ℝ)|^d.tailExponent := hp
    _ ≤ (e:ℝ)*(2/(N:ℝ))*(meanConstant d*(4*(N:ℝ))*
        exp (d.activeScale (4*(N:ℝ))/2)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = sourceMomentConstant d*(e:ℝ)*exp (d.activeScale (4*(N:ℝ))/2) := by
      unfold sourceMomentConstant
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast heD) (sourceMomentConstant_pos d).le

/-- The literal finite common-cut moment, with both constants given
by finite products and elementary functions of the supplied data. -/
theorem common_truncation_moment_explicit {a q : ℕ} (d : MStarDataDiv a)
    {u : ℕ→ℤ} (hu : ∀ n : ℕ, 0<n → u n=d.coeff n)
    (E : (Fin q→ℝ)≃ₗ[ℝ](Fin q→ℝ)) {β B ρ : ℝ}
    (hβ : 1<β) (hB : 0≤B) (hρ0 : 0<ρ) (hρ1 : ρ<1)
    {v : Fin q→ℝ} (hv : E v=β • v) (w : Fin q→ℝ)
    (hdecay : ∀ j, ‖(E^j) w‖≤B*ρ^j)
    (S : LambertDigits.Averages.Sample ℕ) (N Q D e ell k H : ℕ)
    (hset : S.s=LambertDigits.Arithmetic.Model.sample (N:ℝ))
    (hweight : S.w=LambertDigits.Arithmetic.Model.pointMass (N:ℝ) Q)
    (hN : 0<N) (hQ : 0<Q) (he : 0<e) (heD : e≤D)
    (hQN : 4*(Q:ℝ)≤N)
    (hm : ∀ n∈S.s, LambertDigits.Arithmetic.Model.coverIndex e n≤N)
    (hk : k≤ell) (hell : 2*ell≤N) :
    (∑ n∈S.s, S.w n*
      ‖(E^k) (bilateralTruncationError β u v (fun j => (E^j) w)
        (LambertDigits.Arithmetic.Model.coverIndex e n) (ell+H) H)‖^d.tailExponent) ≤
      ‖v‖^d.tailExponent*
        (activePisotMoment d (sourceMomentConstant d) N D*
          ((β^d.tailExponent)⁻¹)^(H+1)/(1-(β^d.tailExponent)⁻¹)+
        (2*momentConstant d*(β^d.tailExponent)⁻¹)*
          natTail (fun j:ℕ => ((j:ℝ)+1)*(sqrt ((β^d.tailExponent)⁻¹))^j) N)+
      activePisotMoment d (sourceMomentConstant d) N D*B^d.tailExponent*
        ((ρ^d.tailExponent)^(H+1)/(1-ρ^d.tailExponent)) := by
  let A := activePisotMoment d (sourceMomentConstant d) N D
  have hA : 0≤A := by
    have hc := (sourceMomentConstant_pos d).le
    dsimp [A,activePisotMoment]
    positivity
  have hplus (j : ℕ) (hj : j<N) :
      (∑ n∈S.s, S.w n*|(u (LambertDigits.Arithmetic.Model.coverIndex e n+j+1):ℝ)|^d.tailExponent)≤A := by
    have hjR : ((j+1:ℕ):ℝ)≤N := by exact_mod_cast hj
    have hh := pisot_source_moment_explicit d hu hN hQ he heD hQN
      (j:=((j+1:ℕ):ℤ)) (by
        rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (j+1))]
        exact hjR)
    change _≤A at hh
    rw [hset,hweight]
    convert hh using 1
    apply sum_congr rfl
    intro n _
    congr 3
    have heq : (LambertDigits.Arithmetic.Model.coverIndex e n:ℤ)+((j+1:ℕ):ℤ)=
        ((LambertDigits.Arithmetic.Model.coverIndex e n+j+1:ℕ):ℤ) := by omega
    rw [heq,zeroExtendedCoefficient_nat _ (by omega)]
  have hminus (j : ℕ) (hj : j<N) :
      (∑ n∈S.s, S.w n*
        |zeroExtendedCoefficient (fun m => (u m:ℝ))
          ((LambertDigits.Arithmetic.Model.coverIndex e n:ℤ)-j)|^d.tailExponent)≤A := by
    have hjR : (j:ℝ)≤N := by exact_mod_cast hj.le
    have hh := pisot_source_moment_explicit d hu hN hQ he heD hQN
      (j:=-(j:ℤ)) (by simpa using hjR)
    rw [hset,hweight]
    simpa only [A,activePisotMoment,sub_eq_add_neg] using hh
  have hh := equiv_commonTruncation_fractional_moment_le S E hβ
    d.tailExponent_pos d.tailExponent_le_one (momentConstant_pos d).le hA hB hρ0 hρ1 hv w u
    (hasSum_betaSeries_divergent hβ ⟨d,hu⟩)
    (e:=1) (fun n hn => by simpa only [pow_one] using coefficientMoment_linear_explicit d hu n hn)
    (LambertDigits.Arithmetic.Model.coverIndex e) hm hplus hminus hdecay hk hell H
  simpa only [pow_one,A] using hh

#print axioms pisot_source_moment_explicit
#print axioms common_truncation_moment_explicit

end LambertDigits.Pisot.Rates
