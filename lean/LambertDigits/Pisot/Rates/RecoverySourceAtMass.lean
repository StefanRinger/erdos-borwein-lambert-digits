import LambertDigits.Pisot.Rates.ExplicitRecoveryMoment
import LambertDigits.Pisot.Rates.EffectiveSourceBounds

/-! # The finite bilateral source at an explicit active-mass threshold -/

noncomputable section
open Finset Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Rates.Effective
open LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Foundations.Entropy
open scoped Classical

namespace LambertDigits.Pisot.Rates

theorem recovery_source_geometry_of_mass {a : ℕ} (d : MStarDataDiv a)
    {padding : ℝ} (hpadding : 0≤padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding≤lambda d Y) :
    (recoverySourceSample d padding Y).s=LambertDigits.Arithmetic.Model.sample (N d Y:ℝ) ∧
    (recoverySourceSample d padding Y).w=LambertDigits.Arithmetic.Model.pointMass (N d Y:ℝ) (Q d Y) ∧
    0<N d Y ∧ 2*multiplicativeEll d padding Y≤N d Y ∧
    ∀ e∈dilations (D d Y), ∀ n∈LambertDigits.Arithmetic.Model.sample (N d Y:ℝ),
      LambertDigits.Arithmetic.Model.coverIndex e n≤N d Y := by
  have hfour := four_modulus_le_sample_of_mass d padding Y hmass
  have hQpos := Q_pos d Y
  have hN : 0<N d Y := by omega
  have hQN : 2*(Q d Y:ℝ)≤N d Y := by exact_mod_cast (show 2*Q d Y≤N d Y by omega)
  have hset : (recoverySourceSample d padding Y).s=LambertDigits.Arithmetic.Model.sample (N d Y:ℝ) ∧
      (recoverySourceSample d padding Y).w=LambertDigits.Arithmetic.Model.pointMass (N d Y:ℝ) (Q d Y) := by
    simp only [recoverySourceSample,dif_pos hQN,arithmeticSourceSample,and_self]
  have hDr := dilation_ge_requirement d 2 Y (signed_arithmetic_old_tests d padding Y hmass)
  have hreq : 72≤dilationRequirement d := le_max_left _ _
  have hD : 4≤D d Y := by exact_mod_cast (show (4:ℝ)≤D d Y by linarith)
  have hcut := signed_cut_lengths_of_mass d hpadding Y hmass
  refine ⟨hset.1,hset.2,hN,?_,?_⟩
  · have hell : multiplicativeEll d padding Y≤Y := by omega
    change 2*multiplicativeEll d padding Y≤D d Y*Y
    nlinarith
  · intro e he n hn
    have he2 : 2≤e := by
      have hh := (mem_Ioc.mp he).1
      change D d Y/2<e at hh
      omega
    have he0 : (0:ℝ)<e := by exact_mod_cast (show 0<e by omega)
    have he2r : (2:ℝ)≤e := by exact_mod_cast he2
    have hnhi : (n:ℝ)≤2*(N d Y:ℝ) :=
      (show (n:ℝ)≤⌊2*(N d Y:ℝ)⌋₊ from by exact_mod_cast (mem_Ioc.mp hn).2).trans
        (Nat.floor_le (by positivity))
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ he0).mpr
      (hnhi.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) (N d Y)]))

/-- `thm:rate-pisot`: every retained row and forward time has
the literal explicit moment majorant at the displayed mass threshold.
-/
theorem recovery_moment_of_mass {a q : ℕ} (d : MStarDataDiv a)
    {padding : ℝ} (hpadding : 0≤padding)
    {u : ℕ→ℤ} (hu : ∀ n:ℕ, 0<n → u n=d.coeff n)
    (E : (Fin q→ℝ)≃ₗ[ℝ](Fin q→ℝ)) {β B ρ : ℝ}
    (hβ : 1<β) (hB : 0≤B) (hρ0 : 0<ρ) (hρ1 : ρ<1)
    {v : Fin q→ℝ} (hv : E v=β • v) (w : Fin q→ℝ)
    (hdecay : ∀ j, ‖(E^j) w‖≤B*ρ^j)
    (Y : ℕ) (hmass : signedArithmeticMassThreshold d padding≤lambda d Y)
    (e : ℕ) (he : e∈dilations (D d Y)) (k : ℕ)
    (hk : k≤multiplicativeEll d padding Y) :
    (∑ n∈(recoverySourceSample d padding Y).s,
      (recoverySourceSample d padding Y).w n*
        ‖recoveryDelta d padding E β u v w Y n e k‖^d.tailExponent) ≤
      recoveryMomentMajorant d β B ρ padding
        (sourceMomentConstant d) (momentConstant d) v Y := by
  obtain ⟨hset,hweight,hN,hell,hcover⟩ := recovery_source_geometry_of_mass d hpadding Y hmass
  exact common_truncation_moment_explicit d hu E hβ hB hρ0 hρ1 hv w hdecay
    (recoverySourceSample d padding Y) (N d Y) (Q d Y) (D d Y) e
    (multiplicativeEll d padding Y) k (multiplicativeH d padding Y)
    hset hweight hN (Q_pos d Y) (dilatation_pos he) (dilatation_le he)
    (by exact_mod_cast four_modulus_le_sample_of_mass d padding Y hmass)
    (fun n hn => hcover e he n (hset ▸ hn)) hk hell

#print axioms recovery_source_geometry_of_mass
#print axioms recovery_moment_of_mass

end LambertDigits.Pisot.Rates
