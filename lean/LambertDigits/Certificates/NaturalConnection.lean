import LambertDigits.Certificates.NaturalAggregation
import LambertDigits.Foundations.Canonical.Binary.ProxySourceBound

/-!
# The conditional pure input from the unit-aggregated excess, slope r=1

The source-field pair hypothesis is proved from the actual aggregated
positive excess. The existing finite marked probability theorem then gives
the source characteristic error on the same scale filter. This is a proved
part of the general conditional corollary, not an assertion of its r>1 case.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Collision
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding LambertDigits.Binary.ProxyPairDistance
open LambertDigits.Binary.ProxyMarkTargets LambertDigits.Binary.ProxyMarkLoss
open LambertDigits.Binary.ProxyPairClosure LambertDigits.Binary.ProxyPairCoupling
open LambertDigits.Binary.ProxyArithmeticPairs LambertDigits.Binary.ProxyClassScaleTransfer
open LambertDigits.Binary.ProxyArithmetic LambertDigits.Binary.ProxyRecovery
open LambertDigits.Binary.ProxyFullCount LambertDigits.Binary.ProxyOutsideSources LambertDigits.Binary.ProxyWindowKernel
open LambertDigits.Binary.ProxySourceBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ) (hq : 0 < q)

def aggregatedPairMajorant (Y : ℝ) : ℝ :=
  2 * (1 + 4 * Q Y / N Y) *
    (squareMass (q := q) d sites k / 2 + aggregatedExcessMean d sites k q Y +
      (q : ℝ) * size (q := q) d sites k * collisionBoundaryMean Y (1 / 2)) +
    pairCouplingErrorSharp Y

theorem field_Ptwo_eventually_aggregated (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      (field d sites k hq Y (1 / 2) (goodClass Y) K).Ptwo /
        I Y (1 / 2) ≤ aggregatedPairMajorant (q := q) d sites k Y := by
  have hp : 0 < finiteLabelPeriod sites k q :=
    Nat.mul_pos hq (valuationPeriod_pos k hprime)
  filter_upwards [minus_cell_incidence_pos, eventually_four_Q_le_N,
    eventually_ge_atTop (1 : ℝ), LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, eventually_p_le_window_upper,
    fixedPeriod_dvd_quotient_eventually (finiteLabelPeriod sites k q) hp]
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
  have hh := field_Ptwo_transfer_normalized d sites k hq hprime Y (1 / 2) K hJI.2 hN
    hdQ hdP hcover (fun v hv => hper v (dilations_pos hv) (dilations_le hv)) hPU
  have hcoef : 0 ≤ 2 * (1 + 4 * (Q Y : ℝ) / N Y) := by
    have hNp : 0 < N Y := N_pos (by linarith)
    positivity
  refine hh.trans ?_
  unfold aggregatedPairMajorant
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (classCollisionMeanOnDilations_le_aggregated d sites k hq Y) le_rfl)
      hcoef) le_rfl

theorem aggregatedPairMajorant_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (aggregatedExcessMean d sites k q) l (𝓝 0)) :
    Tendsto (aggregatedPairMajorant (q := q) d sites k) l
      (𝓝 (squareMass (q := q) d sites k)) := by
  have hqN : Tendsto (fun Y => 4 * (Q Y : ℝ) / N Y) l (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      (Q_div_N_tendsto.mono_left hl).const_mul 4
  have hb := (collisionBoundaryMean_half_tendsto.mono_left hl).const_mul
    ((q : ℝ) * size (q := q) d sites k)
  have he := pair_coupling_error_sharp_tendsto.mono_left hl
  have hh := (((hqN.const_add 1).const_mul 2).mul
    ((hex.const_add (squareMass (q := q) d sites k / 2)).add hb)).add he
  simp only [zero_add, mul_zero, add_zero, mul_one] at hh
  have hc : 2 * (squareMass (q := q) d sites k / 2) = squareMass (q := q) d sites k := by ring
  rw [hc] at hh
  exact hh

/-- The exact positive pair error of the existing marked field tends to zero.
No excess for the individual source-phase classes is assumed. -/
theorem actual_positive_pair_error_of_aggregated
    (hprime : ∀ p ∈ sites, Nat.Prime p) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (J Y (1 / 2) * size (q := q) d sites k) (PaperArray.k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = field d sites k hq Y (1 / 2) (goodClass Y) K)
    (hex : Tendsto (aggregatedExcessMean d sites k q) l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (target d sites k hq Y (1 / 2))) /
        (J Y (1 / 2) * size (q := q) d sites k : ℕ))) l (𝓝 0) := by
  let C := squareMass (q := q) d sites k
  have hG : (size (q := q) d sites k : ℝ) ≠ 0 := by
    have hg : 0 < size (q := q) d sites k :=
      Fintype.card_pos_iff.mpr ⟨periodicLabel d sites k hq 0⟩
    exact_mod_cast hg.ne'
  have hupper := (aggregatedPairMajorant_tendsto d sites k hl hex).mul
    (minus_incidence_cell_ratio.mono_left hl)
  have hzero := (hupper.sub_const C).div_const (size (q := q) d sites k : ℝ)
  have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hzero
  simp only [C, mul_one, sub_self, zero_div, max_self] at hmax
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_left _ _)) _ hmax
  filter_upwards [hF, (field_Ptwo_eventually_aggregated d sites k hq hprime).filter_mono hl,
    minus_cell_incidence_pos.filter_mono hl,
    (target_square_mean_eventually d sites k hq hprime).filter_mono hl]
    with Y hFY hpair hJI hQ
  obtain ⟨K, hKY⟩ := hFY
  have hJ : (J Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.1.ne'
  have hI : (I Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have hQ' : (F Y).qTarget (target d sites k hq Y (1 / 2)) =
      (J Y (1 / 2) : ℝ) * C := by
    rw [hKY]
    exact hQ (1 / 2)
  have hpair' : (F Y).Ptwo / I Y (1 / 2) ≤ aggregatedPairMajorant (q := q) d sites k Y := by
    rw [hKY]
    exact hpair K
  have hJbound := mul_le_mul_of_nonneg_right hpair'
    (div_nonneg (Nat.cast_nonneg (I Y (1 / 2))) (Nat.cast_nonneg (J Y (1 / 2))))
  have he : (F Y).Ptwo / I Y (1 / 2) * ((I Y (1 / 2) : ℝ) / J Y (1 / 2)) =
      (F Y).Ptwo / J Y (1 / 2) := by field_simp
  rw [he] at hJbound
  apply max_le_max le_rfl
  have hh := div_le_div_of_nonneg_right (sub_le_sub_right hJbound C)
    (Nat.cast_nonneg (size (q := q) d sites k) : (0 : ℝ) ≤ size (q := q) d sites k)
  rw [hQ']
  convert hh using 1 <;> push_cast <;> field_simp <;> ring

/-- Conditional pure r=1 input, on the unchanged scale filter. In particular
`l = atTop` gives all-scale convergence of the actual finite marked source law. -/
theorem sourceError_tendsto_of_aggregated (h26 : modelLemma26)
    (hprime : ∀ p ∈ sites, Nat.Prime p) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (aggregatedExcessMean d sites k q) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (θ : ℝ → Fin (R * size (q := q) d sites k) → ℝ) :
    Tendsto (fun Y => sourceError d sites k hq Y R (θ Y)) l (𝓝 0) := by
  let F := fun Y => modelFamily hq Y (sourceLabel d sites k hq Y (1 / 2))
  have hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = field d sites k hq Y (1 / 2) (goodClass Y) K :=
    (modelFamily_eventually hq h26 (fun Y => sourceLabel d sites k hq Y (1 / 2))).filter_mono hl
  have hr := restorationError_tendsto d sites k hq hprime hl F hF R hR θ
  have hp := actual_positive_pair_error_of_aggregated d sites k hq hprime hl F hF hex
  have hw := finite_proxy_window_error_tendsto d sites k hq hprime R hR hl F hF hp θ
  apply squeeze_zero' (Eventually.of_forall fun Y => sourceError_nonneg d sites k hq Y R (θ Y))
    ?_ (by simpa only [add_zero] using hr.add hw)
  filter_upwards [hF] with Y hFY
  obtain ⟨K, hK⟩ := hFY
  apply sourceError_le d sites k hq Y (F Y) _ R (θ Y)
  intro s
  rw [hK]
  rfl

#print axioms actual_positive_pair_error_of_aggregated
#print axioms sourceError_tendsto_of_aggregated

end LambertDigits.Certificates
