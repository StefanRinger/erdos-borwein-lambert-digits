import LambertDigits.Rates.ArithmeticData
import LambertDigits.Rates.ArithmeticMembership
import LambertDigits.Rates.CellParameters
import LambertDigits.Normality.Divergence.Exponential.RowCoupling

/-! The true optimized arithmetic source controls its original member mask. -/
namespace LambertDigits.Rates.Arithmetic

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
noncomputable section
variable {a:ℕ} {d:LambertDigits.Normality.Divergence.MStarDataDiv a} (C:ModelData d)

theorem scale_eq_optimized {B : ℕ} (h : HasOptimizedParameters C B) (Y : ℕ) :
    C.scale Y = N d Y := by simp only [ModelData.scale, N, h.D_eq]

theorem primes_eq_optimized {B : ℕ} (h : HasOptimizedParameters C B) (Y : ℕ) :
    C.primes Y = primes d Y := by simp only [ModelData.primes, primes, h.w_eq, h.z_eq]

theorem mean_eq_optimized {B : ℕ} (h : HasOptimizedParameters C B) (Y : ℕ) :
    C.mean Y = mu d Y := by simp only [ModelData.mean, mu, primes_eq_optimized C h]

theorem mean_tendsto_of_optimizedParameters {B : ℕ} (h : HasOptimizedParameters C B) :
    Tendsto C.mean atTop atTop := by
  have he : C.mean = mu d := funext (mean_eq_optimized C h)
  rw [he]
  exact mu_tendsto d

theorem rough_ap_read_of_optimizedParameters {B : ℕ}
    (h : HasOptimizedParameters C B) (Y s n : ℕ)
    (hn : n ∈ apClass (C.scale Y) (C.Q Y) s)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hx : RoughAt (C.D Y) (ceilIndex (r : ℕ) s+(j : ℕ))) :
    RoughAt (C.D Y) (ceilIndex (r : ℕ) n+(j : ℕ)) := by
  have hr := mem_Ioc.mp r.2
  have hrpos : 0 < (r : ℕ) := by omega
  have he : C.Q Y = dilationCRTModulus (C.D Y) := by
    rw [h.Q_eq, h.D_eq]
    rfl
  exact rough_ap_read r.2 (he ▸ dvd_dilationCRTModulus hrpos hr.2)
    (fun p hp hpD => he ▸ dilation_mul_small_prime_dvd_modulus hrpos hr.2 hp hpD) hn hx

/-- The genuine coefficient identity controls the actual coupled member mask. -/
theorem member_of_good_of_coefficient_identity {B:ℕ}
    (h:HasOptimizedParameters C B) (Y s n:ℕ)
    (hn:n∈apClass (C.scale Y) (C.Q Y) s)
    (hS:∀p∈d.S₀,p≤C.D Y) (hDw:C.D Y≤C.w Y)
    (vbar:ℤ) (L0:ℕ) (r:C.Dilation Y) (j:↥(Ioc 0 (C.J Y)))
    (hR:RoughAt (C.D Y) (ceilIndex (r:ℕ) s+(j:ℕ)))
    (hcoeff:(d.coeff (ceilIndex (r:ℕ) n+(j:ℕ)):ℝ)=
      (a:ℝ)^C.counts Y n (C.site Y s r j)*C.coefficient Y s (C.remainder Y s n) r j)
    (hgood:¬paperMembershipBad d (C.D Y) (C.primes Y) vbar L0
      (n+(C.site Y s r j:ℕ))) :
    C.PaperMember Y s (C.remainder Y s n) vbar L0 r j := by
  have hQeq:C.Q Y=dilationCRTModulus (C.D Y) := by rw [h.Q_eq,h.D_eq]; rfl
  have hrQ:(r:ℕ)∣C.Q Y := hQeq ▸ dvd_dilationCRTModulus (C.dilation_pos r) (mem_Ioc.mp r.2).2
  have hactual := C.coeff_eq_count_mul_paperRest Y s n r j hS hDw hrQ hn
  have ha:(a:ℝ)≠0 := by exact_mod_cast (show a≠0 by have := d.two_le_a; omega)
  have hceq:C.coefficient Y s (C.remainder Y s n) r j=
      (paperRestRecord d (C.D Y) (C.primes Y) (n+(C.site Y s r j:ℕ))).value d (r:ℕ) :=
    mul_left_cancel₀ (pow_ne_zero _ ha) (hcoeff.symm.trans hactual)
  have hread := C.actual_read_numerator Y s n r j hrQ hn
  have hm:0<ceilIndex (r:ℕ) n+(j:ℕ) := by have := (mem_Ioc.mp j.2).1; omega
  have hRactual := rough_ap_read_of_optimizedParameters C h Y s n hn r j hR
  have hnorepeat:∀p:ℕ,p.Prime→C.D Y<p→¬p^2∣(r:ℕ)*(ceilIndex (r:ℕ) n+(j:ℕ)) := by
    intro p hp hpD hdvd
    apply hgood
    exact Or.inl ⟨p,hp,hpD,hread ▸ hdvd⟩
  have hdev:|((paperRestRecord d (C.D Y) (C.primes Y)
      (n+(C.site Y s r j:ℕ))).outsideActiveCount:ℤ)-vbar|≤(L0:ℤ) := by
    by_contra hh
    exact hgood (Or.inr (lt_of_not_ge hh))
  refine ⟨hR,((paperRestRecord d (C.D Y) (C.primes Y)
    (n+(C.site Y s r j:ℕ))).outsideActiveCount:ℤ),?_,hdev⟩
  rw [hceq,hread]
  simpa only [zpow_natCast] using paperRestRecord_member_value d (C.primes Y)
    (C.dilation_pos r) hm hRactual hnorepeat hS

/-- The genuine coefficient identity controls the actual coupled member mask. -/
theorem coupling_member_loss_le {B:ℕ}
    (h:HasOptimizedParameters C B) (Y s:ℕ)
    (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y)
    (hS:∀p∈d.S₀,p≤C.D Y) (hDw:C.D Y≤C.w Y)
    (vbar:ℤ) (L0:ℕ) (r:C.Dilation Y) (j:↥(Ioc 0 (C.J Y)))
    (hR:RoughAt (C.D Y) (ceilIndex (r:ℕ) s+(j:ℕ)))
    (hcoeff:∀n∈apClass (C.scale Y) (C.Q Y) s,
      (d.coeff (ceilIndex (r:ℕ) n+(j:ℕ)):ℝ)=
      (a:ℝ)^C.counts Y n (C.site Y s r j)*C.coefficient Y s (C.remainder Y s n) r j) :
    weightedEventMass (C.coupling Y s)
      {z | ¬C.PaperMember Y s (C.remainder Y s z.1) vbar L0 r j} ≤
    (apSample (C.scale Y) (C.Q Y) s hQ hN).expectation (fun n=>
      if paperMembershipBad d (C.D Y) (C.primes Y) vbar L0 (n+(C.site Y s r j:ℕ)) then (1:ℝ) else 0) := by
  rw [← C.coupling_arithmetic_event Y s hQ hN]
  unfold weightedEventMass
  apply Summable.tsum_le_tsum _
    ((C.coupling_hasSum Y s hQ hN).summable.indicator _)
    ((C.coupling_hasSum Y s hQ hN).summable.indicator _)
  intro z
  by_cases hn:z.1∈apClass (C.scale Y) (C.Q Y) s
  · have himp:¬C.PaperMember Y s (C.remainder Y s z.1) vbar L0 r j →
      paperMembershipBad d (C.D Y) (C.primes Y) vbar L0 (z.1+(C.site Y s r j:ℕ)) := by
      intro hnot
      by_contra hbad
      exact hnot (member_of_good_of_coefficient_identity C h Y s z.1 hn hS hDw vbar L0 r j hR (hcoeff z.1 hn) hbad)
    by_cases hmem:C.PaperMember Y s (C.remainder Y s z.1) vbar L0 r j
    · simp only [Set.indicator_apply,Set.mem_setOf_eq,not_false_eq_true,not_true_eq_false,if_false,hmem]
      split_ifs <;> first | exact C.coupling_nonneg Y s hQ hN z | rfl
    · simp only [Set.indicator_apply,Set.mem_setOf_eq,if_pos hmem,if_pos (himp hmem),le_refl]
  · have hz:C.coupling Y s z=0 := C.coupling_zero_outside Y s z.1 hQ hN hn z.2
    simp only [Set.indicator_apply,hz,ite_self,le_refl]

/-- The literal optimized exceptional membership loss. -/
def memberOutBound (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (A K : ℝ) (Y : ℕ) : ℝ :=
  2 / (D d Y : ℝ) + (10 * nu d Y + A) / (L0 d K Y : ℝ) ^ 2

theorem memberOutBound_nonneg (d : LambertDigits.Normality.Divergence.MStarDataDiv a) {A : ℝ}
    (hA : 0 ≤ A) (K : ℝ) (Y : ℕ) : 0 ≤ memberOutBound d A K Y := by
  unfold memberOutBound
  exact add_nonneg (by positivity)
    (div_nonneg (by linarith [activeNu_pos d (Y : ℝ)]) (sq_nonneg _))

/-- All actual sites share the quantitative optimized mask bound. -/
theorem actual_member_loss_eventually {B:ℕ}
    (h:HasOptimizedParameters C B) (hB:2≤B)
    (hcoeff:C.CoefficientIdentity) {K : ℝ} (hK : 0 < K) :
    ∃ A:ℝ,0≤A ∧ ∀ᶠ Y in atTop, ∀s∈range (C.Q Y), ∀r:C.Dilation Y,
      ∀j:↥(Ioc 0 (C.J Y)), RoughAt (C.D Y) (ceilIndex (r:ℕ) s+(j:ℕ)) →
      weightedEventMass (C.coupling Y s)
        {z | ¬C.PaperMember Y s (C.remainder Y s z.1)
          (vbar d Y) (L0 d K Y) r j} ≤ memberOutBound d A K Y := by
  obtain ⟨A,hA,hbound⟩ := paperMembershipBad_mass_eventually d hB
  refine ⟨A,hA,?_⟩
  filter_upwards [hbound,hcoeff,exceptional_primes_small_eventually d,D_le_w_eventually d,
    two_Q_le_N_eventually d, (L0_tendsto d hK).eventually_gt_atTop 0]
    with Y hb hc hSY hDw hAP hL
  intro s hs r j hR
  have hQ:0<C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hN:2*C.Q Y≤C.scale Y := by simpa only [h.Q_eq,scale_eq_optimized C h] using hAP
  have hDw':C.D Y≤C.w Y := by simpa only [h.D_eq,h.w_eq] using hDw
  have hS:∀p∈d.S₀,p≤C.D Y := by simpa only [h.D_eq] using hSY
  apply (coupling_member_loss_le C h Y s hQ hN hS hDw'
    (vbar d Y) (L0 d K Y) r j hR (fun n hn=>hc s hs n hn r j)).trans
  have ht:(C.site Y s r j:ℕ)≤T d B Y := by
    have hh := (C.site Y s r j).isLt
    change (C.site Y s r j:ℕ)<C.D Y*(C.J Y+1)+1 at hh
    simpa only [h.D_eq,h.J_eq,T] using (Nat.le_of_lt_succ hh)
  have hbad := hb s (C.site Y s r j:ℕ) ht (L0 d K Y) hL hAP
  simpa only [scale_eq_optimized C h,h.Q_eq,h.D_eq,primes_eq_optimized C h,
    primes, memberOutBound] using hbad

end
end LambertDigits.Rates.Arithmetic

#print axioms LambertDigits.Rates.Arithmetic.actual_member_loss_eventually
