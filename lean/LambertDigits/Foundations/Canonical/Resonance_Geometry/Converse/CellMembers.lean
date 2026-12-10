import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RowsCoupling

/-! The actual coefficient identity removes any decoder premise from member loss. -/
namespace LambertDigits.Resonance.Geometry.Converse.ExponentialData

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
noncomputable section
variable {a:ℕ} {d:MStarData a} (C:ExponentialData d)

theorem member_of_good_of_coefficient_identity {eta:ℝ} {B:ℕ}
    (h:C.PaperParameter eta B) (Y s n:ℕ)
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
  have hRactual := C.rough_ap_read_of_paperParameters h Y s n hn r j hR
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

theorem coupling_member_loss_le {eta:ℝ} {B:ℕ}
    (h:C.PaperParameter eta B) (Y s:ℕ)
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
      exact hnot (C.member_of_good_of_coefficient_identity h Y s z.1 hn hS hDw vbar L0 r j hR (hcoeff z.1 hn) hbad)
    by_cases hmem:C.PaperMember Y s (C.remainder Y s z.1) vbar L0 r j
    · simp only [Set.indicator_apply,Set.mem_setOf_eq,not_false_eq_true,not_true_eq_false,if_false,hmem]
      split_ifs <;> first | exact C.coupling_nonneg Y s hQ hN z | rfl
    · simp only [Set.indicator_apply,Set.mem_setOf_eq,if_pos hmem,if_pos (himp hmem),le_refl]
  · have hz:C.coupling Y s z=0 := C.coupling_zero_outside Y s z.1 hQ hN hn z.2
    simp only [Set.indicator_apply,hz,ite_self,le_refl]

theorem actual_member_loss_eventually {eta:ℝ} {B:ℕ}
    (h:C.PaperParameter eta B) (heta:0<eta) (hB:2≤B)
    (hcoeff:C.coefficientsIdentity) :
    ∃ A:ℝ,0≤A ∧ ∀ᶠ Y in atTop, ∀s∈range (C.Q Y), ∀r:C.Dilation Y,
      ∀j:↥(Ioc 0 (C.J Y)), RoughAt (C.D Y) (ceilIndex (r:ℕ) s+(j:ℕ)) →
      weightedEventMass (C.coupling Y s)
        {z | ¬C.PaperMember Y s (C.remainder Y s z.1)
          (ExponentialParameters.vbar d Y) (ExponentialParameters.L0 Y) r j} ≤
        ExponentialParameters.memberOutBound A Y := by
  obtain ⟨A,hA,hbound⟩ := ExponentialParameters.actual_memberOutBound_eventually d heta hB
  refine ⟨A,hA,?_⟩
  have hS:∀ᶠ Y in atTop,∀p∈d.S₀,p≤C.D Y := by
    filter_upwards [ExponentialParameters.D_tendsto.eventually_ge_atTop (d.S₀.sup id)] with Y hY
    intro p hp
    rw [h.D_eq]
    exact (le_sup hp).trans hY
  filter_upwards [hbound,hcoeff,hS,ExponentialParameters.D_le_w_eventually,
    ExponentialParameters.AP_size_eventually] with Y hb hc hSY hDw hAP
  intro s hs r j hR
  have hQ:0<C.Q Y := by rw [h.Q_eq]; exact ExponentialParameters.Q_pos Y
  have hN:2*C.Q Y≤C.scale Y := by simpa only [h.Q_eq,C.scale_eq_paper h] using hAP
  have hDw':C.D Y≤C.w Y := by simpa only [h.D_eq,h.w_eq] using hDw
  apply (C.coupling_member_loss_le h Y s hQ hN hSY hDw'
    (ExponentialParameters.vbar d Y) (ExponentialParameters.L0 Y) r j hR
    (fun n hn=>hc s hs n hn r j)).trans
  have ht:(C.site Y s r j:ℕ)≤ExponentialParameters.T eta B Y := by
    have hh := (C.site Y s r j).isLt
    change (C.site Y s r j:ℕ)<C.D Y*(C.J Y+1)+1 at hh
    simpa only [h.D_eq,h.J_eq,ExponentialParameters.T] using (Nat.le_of_lt_succ hh)
  have hbad := hb s (C.site Y s r j:ℕ) ht hAP
  simpa only [C.scale_eq_paper h,h.Q_eq,h.D_eq,C.primes_eq_paper h] using hbad

#print axioms member_of_good_of_coefficient_identity
#print axioms coupling_member_loss_le
#print axioms actual_member_loss_eventually
end
end LambertDigits.Resonance.Geometry.Converse.ExponentialData
