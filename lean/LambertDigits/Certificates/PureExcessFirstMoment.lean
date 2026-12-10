import LambertDigits.Certificates.PureExcessDirectLoss
import LambertDigits.Certificates.PureExcessHitsComparison
import LambertDigits.Binary.ProxyFirstMoment

/-! The weighted first moment on the original rational-slope field. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectMoments
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding PureDirectTargets PureDirectModel PureDirectLoss
set_option backward.isDefEq.respectTransparency false

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < phasePeriod r t)

include hr in
theorem model_hit_comparison (Y η : ℝ) (s : Fin (Q Y)) (K : ModelCoupling Y s) :
    K.law.mean (fun nz => hitsSum
      (ProxyCentralLandings.modelListsPath t Y η (goodClass Y) s nz)) ≤
    K.law.mean (fun nz => hitsSum
      (modelPath d sites k₀ hq Y η (goodClass Y) s nz))+(M Y η : ℝ)*x0 Y := by
  let O := fun nz => hitsSum
    (ProxyCentralLandings.modelListsPath t Y η (goodClass Y) s nz)
  let T := fun nz => hitsSum (modelPath d sites k₀ hq Y η (goodClass Y) s nz)
  let B : ℝ := (M Y η : ℝ)*x0 Y
  have hO := K.law.mean_summable_of_bound O (I Y η : ℝ)
    (fun _ => hits_sum_nonneg _)
    (fun _ => ProxyCentralLandings.hits_sum_list_le_i t Y η (goodClass Y) s _)
  have hT := K.law.mean_summable_of_bound T (I Y η : ℝ)
    (fun _ => hits_sum_nonneg _)
    (fun _ => path_hit_bound d sites k₀ hq Y η (goodClass Y) s _)
  have hB := K.law.sum.summable.mul_right B
  have hTB : Summable (fun nz => K.law.mass nz*(T nz+B)) := by
    simpa only [mul_add] using hT.add hB
  have hp (nz) : O nz ≤ T nz+B := by
    have hh := PureDirectComparison.old_path_hits_le_direct_add_upper hr t Y η
      (goodClass Y) s (fun i => poissonPathEquiv Y nz.2 i+remainderPath Y η (goodClass Y) s nz.1 i)
    simpa only [O,T,B,ProxyCentralLandings.modelListsPath,modelPath,marked,
      PureDirectMarked.markedList,hitsSum,card_marks_list_lift] using hh
  have hh := K.law.mean_le_mean O (fun nz => T nz+B) hO hTB hp
  rw [K.law.mean_add T (fun _ => B) hT hB,K.law.mean_const] at hh
  exact hh

include hr ht in
theorem field_weighted_loss (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    0 ≤ (∑ s, initialWeight Y s*sourceWeightSum d sites k₀ hq Y η s)-
      (PureDirectLoss.field d sites k₀ ht hq Y η (goodClass Y) K).fTarget
        (target d sites k₀ Y η) ∧
    (∑ s, initialWeight Y s*sourceWeightSum d sites k₀ hq Y η s)-
      (PureDirectLoss.field d sites k₀ ht hq Y η (goodClass Y) K).fTarget
        (target d sites k₀ Y η) ≤
      (I Y η : ℝ)-ProxyCentralLandings.modelAssemblyHits t Y η K+(M Y η : ℝ)*x0 Y := by
  have hpoint (s : Fin (Q Y)) := model_weighted_loss d sites k₀ hr ht hq hprime Y η s (K s)
  have h0 := sum_nonneg (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_nonneg (initial_weight_nonneg Y s) (hpoint s).1)
  have h1 := sum_le_sum (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_le_mul_of_nonneg_left
      (show sourceWeightSum d sites k₀ hq Y η s-(K s).law.mean
          (fun nz => weightStatistic d sites k₀ Y η s
            (modelPath d sites k₀ hq Y η (goodClass Y) s nz)) ≤
        (I Y η : ℝ)-(K s).law.mean (fun nz => hitsSum
          (ProxyCentralLandings.modelListsPath t Y η (goodClass Y) s nz))+
            (M Y η : ℝ)*x0 Y from by
        have hh := model_hit_comparison d sites k₀ hr hq Y η s (K s)
        linarith [(hpoint s).2]) (initial_weight_nonneg Y s))
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at h0 h1
  rw [← field_Ftarget d sites k₀ ht hq Y η (goodClass Y) K] at h0 h1
  simp only [← sum_mul,initial_weight_sum,one_mul] at h1
  exact ⟨h0,h1⟩

def lossRate (t : ℕ) (Y η : ℝ) : ℝ :=
  ProxyFirstMoment.lossRate t Y η+(M Y η : ℝ)*x0 Y/I Y η

include hr ht in
theorem field_first_loss_le (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y η) (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hsmall : 2*w Y ≤ x0 Y) :
    |(PureDirectLoss.field d sites k₀ ht hq Y η (goodClass Y) K).fTarget
        (target d sites k₀ Y η)/I Y η-
      (∑ s,initialWeight Y s*sourceWeightSum d sites k₀ hq Y η s)/I Y η| ≤
      lossRate t Y η := by
  have hIpos : (0 : ℝ) < I Y η := by exact_mod_cast hI
  have hw := field_weighted_loss d sites k₀ hr ht hq hprime Y η K
  have hhit := ProxyCentralLandings.central_number_le_assembly_hits t Y η K hdQ hsmall
  calc
    _ = ((∑ s,initialWeight Y s*sourceWeightSum d sites k₀ hq Y η s)-
        (PureDirectLoss.field d sites k₀ ht hq Y η (goodClass Y) K).fTarget
          (target d sites k₀ Y η))/I Y η := by
      rw [← sub_div,abs_div,abs_of_pos hIpos,abs_sub_comm,abs_of_nonneg hw.1]
    _ ≤ ((I Y η : ℝ)-ProxyCentralLandings.modelAssemblyHits t Y η K+
        (M Y η : ℝ)*x0 Y)/I Y η := div_le_div_of_nonneg_right hw.2 hIpos.le
    _ ≤ lossRate t Y η := by
      apply (div_le_iff₀ hIpos).2
      unfold lossRate ProxyFirstMoment.lossRate
      field_simp
      nlinarith

theorem upper_rim_rate_tendsto :
    Tendsto (fun Y => (M Y (1/2) : ℝ)*x0 Y/I Y (1/2)) atTop (𝓝 0) := by
  have hh := x0_div_ell_tendsto.div
    ((tendsto_const_nhds (x := (1 : ℝ))).add x0_div_ell_tendsto) (by norm_num)
  norm_num only [add_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [minus_cell_incidence_pos,eventually_x0_lt_ell] with Y hJI hmargin
  have he : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hmargin).ne'
  have hMnat : M Y (1/2) ≠ 0 := by
    intro hm
    simpa only [I,hm,zero_mul,lt_self_iff_false] using hJI.2
  have hM : (M Y (1/2) : ℝ) ≠ 0 := by exact_mod_cast hMnat
  change ((x0 Y : ℝ)/ell Y)/(1+(x0 Y : ℝ)/ell Y) = _
  unfold I LPrime
  push_cast
  field_simp

theorem lossRate_tendsto (t : ℕ) :
    Tendsto (fun Y => lossRate t Y (1/2)) atTop (𝓝 0) := by
  simpa only [lossRate,add_zero] using
    (ProxyFirstMoment.lossRate_tendsto t).add upper_rim_rate_tendsto

include hr ht in
theorem actual_first_moment (hprime : ∀ p ∈ sites, Nat.Prime p)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r := r) (t := t) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = PureDirectLoss.field d sites k₀ ht hq Y (1/2) (goodClass Y) K) :
    Tendsto (fun Y => (F Y).fTarget (target d sites k₀ Y (1/2))/I Y (1/2)) l
      (𝓝 ((t : ℝ)/r*∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
        (finiteProxyDensity d sites k₀ (phasePeriod r t) γ)^2)) := by
  let C := (t : ℝ)/r*∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
    (finiteProxyDensity d sites k₀ (phasePeriod r t) γ)^2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    ((lossRate_tendsto t).mono_left hl)
  filter_upwards [hF,minus_cell_incidence_pos.filter_mono hl,
    eventually_poissonTailCut_lower.filter_mono hl,
    (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (sourceWeightSum_mean_eventually d sites k₀ hq hprime).filter_mono hl]
    with Y hFY hJI hsmall hlam hnu hsource
  obtain ⟨K,hKY⟩ := hFY
  rw [hKY]
  have hI : (I Y (1/2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have hh := field_first_loss_le d sites k₀ hr ht hq hprime Y (1/2) K hJI.2
    (fun v hv => dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv)
      ((dilations_le hv).trans
        (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0)))) hsmall.1
  rw [hsource (1/2)] at hh
  have he : ((I Y (1/2) : ℝ)*C)/I Y (1/2)=C := by field_simp
  dsimp only [C] at he
  simpa only [Real.norm_eq_abs,he] using hh

end LambertDigits.Certificates.PureDirectMoments

#print axioms LambertDigits.Certificates.PureDirectMoments.actual_first_moment
