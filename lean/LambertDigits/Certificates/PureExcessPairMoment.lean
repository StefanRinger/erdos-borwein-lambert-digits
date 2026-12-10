import LambertDigits.Certificates.PureExcessPairCoupling
import LambertDigits.Certificates.PureExcessArithmeticPairs
import LambertDigits.Certificates.PureExcessPairAggregation
import LambertDigits.Certificates.PureExcessMoments
import LambertDigits.Foundations.Canonical.Binary.ProxyPairClosure

/-! The actual pair moment from the paper's aggregated positive excess. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectMoments
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Collision
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding PureDirectModel PureDirectTargets PureDirectLoss
open PureDirectPairCoupling PureDirectArithmeticPairs PureDirectPairAggregation
set_option backward.isDefEq.respectTransparency false

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < phasePeriod r t)

include hr ht in
theorem field_Ptwo_transfer_normalized (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y η) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ PaperParameter.P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ PaperParameter.P Y → p ∣ Q Y / v)
    (hperiod : ∀ v ∈ words Y η, finiteLabelPeriod sites k₀ (phasePeriod r t) ∣ Q Y / v)
    (hPU : (PaperParameter.P Y : ℝ) ≤ windowUpper Y) :
    (PureDirectLoss.field d sites k₀ ht hq Y η (goodClass Y) K).Ptwo / I Y η ≤
      2 * (1 + 4 * Q Y / N Y) *
        (classCollisionMeanOnDilations (r := r) (t := t) d sites k₀ Y η +
          (t : ℝ) * size (r := r) (t := t) d sites k₀ * collisionBoundaryMean Y η) +
        pairCouplingErrorSharp Y := by
  have htrans := (field_Ptwo_le_arithSample d sites k₀ ht hq Y η (goodClass Y) K
    hdQ hdP hcover hPU).trans
    (add_le_add (arithSample_class_transfer d sites k₀ hr hq hprime Y η (goodClass Y)
      hN hdQ hperiod) le_rfl)
  have hIr : (0 : ℝ) < I Y η := by exact_mod_cast hI
  have hM : M Y η ≠ 0 := by intro h; simp [I, h] at hI
  have hL : LPrime Y ≠ 0 := by
    intro h
    have hz : I Y η = 0 := by change M Y η * LPrime Y = 0; rw [h, Nat.mul_zero]
    omega
  have hMr : (M Y η : ℝ) ≠ 0 := by exact_mod_cast hM
  have hLr : (LPrime Y : ℝ) ≠ 0 := by exact_mod_cast hL
  have hNr : N Y ≠ 0 := by
    have hQp : (0 : ℝ) < Q Y := by exact_mod_cast Q_pos Y
    have hNp : 0 < N Y := lt_of_lt_of_le (mul_pos (by norm_num) hQp) hN
    exact hNp.ne'
  apply (div_le_iff₀ hIr).mpr
  refine htrans.trans_eq ?_
  unfold classCollisionMeanOnDilations collisionBoundaryMean I
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
  push_cast
  field_simp <;> ring

def pairMajorant (Y : ℝ) : ℝ :=
  2 * (1 + 4 * Q Y / N Y) *
    (squareMass (r := r) (t := t) d sites k₀ / 2 + pureAggregatedExcessMean d sites k₀ r t Y +
      (t : ℝ) * size (r := r) (t := t) d sites k₀ * collisionBoundaryMean Y (1 / 2)) +
    pairCouplingErrorSharp Y

include hr ht in
theorem field_Ptwo_eventually (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      (PureDirectLoss.field d sites k₀ ht hq Y (1 / 2) (goodClass Y) K).Ptwo /
        I Y (1 / 2) ≤ pairMajorant (r := r) (t := t) d sites k₀ Y := by
  have hp : 0 < finiteLabelPeriod sites k₀ (phasePeriod r t) :=
    Nat.mul_pos hq (valuationPeriod_pos k₀ hprime)
  filter_upwards [minus_cell_incidence_pos, eventually_four_Q_le_N,
    eventually_ge_atTop (1 : ℝ), LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, eventually_p_le_window_upper,
    fixedPeriod_dvd_quotient_eventually (finiteLabelPeriod sites k₀ (phasePeriod r t)) hp]
    with Y hJI hN hY hlam hnu hPU hper
  intro K
  have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
  have hdQ : ∀ v ∈ words Y (1 / 2), v ∣ Q Y := by
    intro v hv
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv)
      ((dilations_le hv).trans hdsq)
  have hdP : ∀ v ∈ words Y (1 / 2), v ≤ PaperParameter.P Y := by
    intro v hv
    exact (dilations_le hv).trans (hdsq.trans (D_sq_le_P hlam hnu))
  have hcover : ∀ v ∈ words Y (1 / 2), ∀ p : ℕ,
      p.Prime → p ≤ PaperParameter.P Y → p ∣ Q Y / v := by
    intro v hv p hp hpP
    exact prime_dvd_Q_div hlam hnu (dilations_pos hv) (dilations_le hv)
      (Nat.mem_primesLE.mpr ⟨hpP, hp⟩)
  have hh := field_Ptwo_transfer_normalized d sites k₀ hr ht hq hprime Y (1 / 2) K hJI.2 hN
    hdQ hdP hcover (fun v hv => hper v (dilations_pos hv) (dilations_le hv)) hPU
  have hcoef : 0 ≤ 2 * (1 + 4 * (Q Y : ℝ) / N Y) := by
    have hNp : 0 < N Y := N_pos (by linarith)
    positivity
  refine hh.trans ?_
  unfold pairMajorant
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (classCollisionMeanOnDilations_le_aggregated d sites k₀ ht Y) le_rfl)
      hcoef) le_rfl

theorem pairMajorant_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (pureAggregatedExcessMean d sites k₀ r t) l (𝓝 0)) :
    Tendsto (pairMajorant (r := r) (t := t) d sites k₀) l
      (𝓝 (squareMass (r := r) (t := t) d sites k₀)) := by
  have hqN : Tendsto (fun Y => 4 * (Q Y : ℝ) / N Y) l (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      (Q_div_N_tendsto.mono_left hl).const_mul 4
  have hb := (collisionBoundaryMean_half_tendsto.mono_left hl).const_mul
    ((t : ℝ) * size (r := r) (t := t) d sites k₀)
  have he := pair_coupling_error_sharp_tendsto.mono_left hl
  have hh := (((hqN.const_add 1).const_mul 2).mul
    ((hex.const_add (squareMass (r := r) (t := t) d sites k₀ / 2)).add hb)).add he
  simp only [zero_add, mul_zero, add_zero, mul_one] at hh
  have hc : 2 * (squareMass (r := r) (t := t) d sites k₀ / 2) = squareMass (r := r) (t := t) d sites k₀ := by ring
  rw [hc] at hh
  exact hh

include hr ht in
theorem actual_positive_pair_error (hprime : ∀ p ∈ sites, Nat.Prime p)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r := r) (t := t) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = PureDirectLoss.field d sites k₀ ht hq Y (1/2) (goodClass Y) K)
    (hex : Tendsto (pureAggregatedExcessMean d sites k₀ r t) l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo-(F Y).qTarget (target d sites k₀ Y (1/2)))/
        (cellCount r Y (1/2)*size (r := r) (t := t) d sites k₀ : ℕ))) l (𝓝 0) := by
  have hupper := (pairMajorant_tendsto d sites k₀ hl hex).mul
    (minus_incidence_cell_ratio.mono_left hl)
  have hQ := actual_square_moment d sites k₀ hr ht hq hprime hl F hF
  have hzero := (hupper.sub hQ).div_const ((r : ℝ)*size (r := r) (t := t) d sites k₀)
  have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hzero
  simp only [mul_one,sub_self,zero_div,max_self] at hmax
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_left _ _)) _ hmax
  filter_upwards [hF,(field_Ptwo_eventually d sites k₀ hr ht hq hprime).filter_mono hl,
    minus_cell_incidence_pos.filter_mono hl] with Y hFY hpair hJI
  obtain ⟨K,hK⟩ := hFY
  have hI : (I Y (1/2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have hpair' : (F Y).Ptwo/I Y (1/2) ≤ pairMajorant (r := r) (t := t) d sites k₀ Y := by
    rw [hK]
    exact hpair K
  have hJbound := mul_le_mul_of_nonneg_right hpair'
    (div_nonneg (Nat.cast_nonneg (I Y (1/2))) (Nat.cast_nonneg (J Y (1/2))))
  have he : (F Y).Ptwo/I Y (1/2)*((I Y (1/2) : ℝ)/J Y (1/2))=
      (F Y).Ptwo/J Y (1/2) := by field_simp
  rw [he] at hJbound
  apply max_le_max le_rfl
  have hh := div_le_div_of_nonneg_right
    (sub_le_sub_right hJbound ((F Y).qTarget (target d sites k₀ Y (1/2))/J Y (1/2)))
    (show (0 : ℝ) ≤ (r : ℝ)*size (r := r) (t := t) d sites k₀ by positivity)
  have heq : ((F Y).Ptwo-(F Y).qTarget (target d sites k₀ Y (1/2)))/
      (cellCount r Y (1/2)*size (r := r) (t := t) d sites k₀ : ℕ) =
      ((F Y).Ptwo/J Y (1/2)-(F Y).qTarget (target d sites k₀ Y (1/2))/J Y (1/2))/
        ((r : ℝ)*size (r := r) (t := t) d sites k₀) := by
    conv_lhs => arg 2; rw [cellCount_eq]
    push_cast
    ring
  rw [heq]
  exact hh

end LambertDigits.Certificates.PureDirectMoments

#print axioms LambertDigits.Certificates.PureDirectMoments.actual_positive_pair_error
