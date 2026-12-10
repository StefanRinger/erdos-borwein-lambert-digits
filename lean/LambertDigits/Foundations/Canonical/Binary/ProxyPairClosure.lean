import LambertDigits.Binary.ProxyArithmeticPairs
import LambertDigits.Binary.ProxyPairCoupling
import LambertDigits.Foundations.Canonical.Binary.ProxyClassScaleTransfer
import LambertDigits.Poisson.Hits.MomentsMinus

/-!
# The actual marked pair hypothesis for the binary S-W field

Source collisions are normalized over all sources and therefore have
centre `q*delta_gamma^2/2`. The original sample comparison, finite boundary
cost, and the sharp coupling error give the prescribed square target.
Only the genuine positive class excess is used on the common scale set.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyPairClosure
set_option backward.isDefEq.respectTransparency false
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Collision FiniteEncoding ProxyMarkTargets ProxyMarkLoss
  ProxyPairDistance ProxyArithmeticPairs ProxyPairCoupling
  ProxyClassScaleTransfer ProxyCollisionClosure ProxyClassScales

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

def squareMass : ℝ :=
  (q : ℝ) * ∑ γ : FiniteProxyLabel d sites k₀ q, (finiteProxyDensity d sites k₀ q γ)^2

def classCollisionMeanOnDilations (Y η : ℝ) : ℝ :=
  (∑ γ : FiniteProxyLabel d sites k₀ q, ∑ v ∈ words Y η,
    classCollisionMean q (fun z => finiteProxyLabelHolds d sites k₀ q z γ) (N Y / v)) /
      (M Y η : ℝ)

def classExcessMean (Y : ℝ) : ℝ :=
  dilationMean (finiteClassExcessSum sites d.S₀ k₀ q) Y

theorem classCollisionMeanOnDilations_le (hprime : ∀ p ∈ sites, Nat.Prime p) (Y : ℝ) :
    classCollisionMeanOnDilations (q := q) d sites k₀ Y (1 / 2) ≤
      squareMass (q := q) d sites k₀ / 2 + classExcessMean (q := q) d sites k₀ Y := by
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hpoint (γ : FiniteProxyLabel d sites k₀ q) (v : ℕ) :
      classCollisionMean q (fun z => finiteProxyLabelHolds d sites k₀ q z γ) (N Y / v) ≤
        (q : ℝ) * finiteProxyDensity d sites k₀ q γ ^ 2 / 2 +
          ProxyIntegratedCollision.finiteClassExcess sites d.S₀ k₀ q γ.1 γ.2 (N Y / v) := by
    change classCollisionMean q (sourceClass sites d.S₀ k₀ q γ.1 γ.2) (N Y / v) ≤ _
    rw [finiteClassExcess_eq_proxy_density d hprime]
    have hh := le_max_right 0
      (classCollisionMean q (sourceClass sites d.S₀ k₀ q γ.1 γ.2) (N Y / v) -
        (q : ℝ) * finiteProxyDensity d sites k₀ q γ ^ 2 / 2)
    linarith
  have hsum := sum_le_sum (s := (univ : Finset (FiniteProxyLabel d sites k₀ q)))
    (fun γ _ => sum_le_sum (s := words Y (1 / 2)) (fun v _ => hpoint γ v))
  simp only [sum_add_distrib] at hsum
  have hcenter : (∑ γ : FiniteProxyLabel d sites k₀ q, ∑ _v ∈ words Y (1 / 2),
      (q : ℝ) * finiteProxyDensity d sites k₀ q γ ^ 2 / 2) =
      (M Y (1 / 2) : ℝ) * (squareMass (q := q) d sites k₀ / 2) := by
    simp only [sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div, M, squareMass]
  have hexc : (∑ γ : FiniteProxyLabel d sites k₀ q, ∑ v ∈ words Y (1 / 2),
      ProxyIntegratedCollision.finiteClassExcess sites d.S₀ k₀ q γ.1 γ.2 (N Y / v)) =
      classExcessMean (q := q) d sites k₀ Y * (M Y (1 / 2) : ℝ) := by
    rw [sum_comm]
    unfold classExcessMean dilationMean finiteClassExcessSum
    rw [← words_half_eq_full]
    simp only [N, M]
    exact (div_mul_cancel₀ _ (ne_of_gt hM)).symm
  rw [hcenter, hexc] at hsum
  unfold classCollisionMeanOnDilations
  apply (div_le_iff₀ hM).mpr
  nlinarith

theorem field_Ptwo_transfer_normalized (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y η) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ PaperParameter.P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ PaperParameter.P Y → p ∣ Q Y / v)
    (hperiod : ∀ v ∈ words Y η, finiteLabelPeriod sites k₀ q ∣ Q Y / v)
    (hPU : (PaperParameter.P Y : ℝ) ≤ windowUpper Y) :
    (ProxyMarkLoss.field d sites k₀ hq Y η (goodClass Y) K).Ptwo / I Y η ≤
      2 * (1 + 4 * Q Y / N Y) *
        (classCollisionMeanOnDilations (q := q) d sites k₀ Y η +
          (q : ℝ) * size (q := q) d sites k₀ * collisionBoundaryMean Y η) +
        pairCouplingErrorSharp Y := by
  have ht := (field_Ptwo_le_arithSample d sites k₀ hq Y η (goodClass Y) K
    hdQ hdP hcover hPU).trans
    (add_le_add (arithSample_class_transfer d sites k₀ hq hprime Y η (goodClass Y)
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
  refine ht.trans_eq ?_
  unfold classCollisionMeanOnDilations collisionBoundaryMean I
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
  push_cast
  field_simp <;> ring

def pairMajorant (Y : ℝ) : ℝ :=
  2 * (1 + 4 * Q Y / N Y) *
    (squareMass (q := q) d sites k₀ / 2 + classExcessMean (q := q) d sites k₀ Y +
      (q : ℝ) * size (q := q) d sites k₀ * collisionBoundaryMean Y (1 / 2)) +
    pairCouplingErrorSharp Y

theorem field_Ptwo_eventually (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      (ProxyMarkLoss.field d sites k₀ hq Y (1 / 2) (goodClass Y) K).Ptwo /
        I Y (1 / 2) ≤ pairMajorant (q := q) d sites k₀ Y := by
  have hp : 0 < finiteLabelPeriod sites k₀ q :=
    Nat.mul_pos hq (valuationPeriod_pos k₀ hprime)
  filter_upwards [minus_cell_incidence_pos, eventually_four_Q_le_N,
    eventually_ge_atTop (1 : ℝ), LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, eventually_p_le_window_upper,
    fixedPeriod_dvd_quotient_eventually (finiteLabelPeriod sites k₀ q) hp]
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
  have hh := field_Ptwo_transfer_normalized d sites k₀ hq hprime Y (1 / 2) K hJI.2 hN
    hdQ hdP hcover (fun v hv => hper v (dilations_pos hv) (dilations_le hv)) hPU
  have hcoef : 0 ≤ 2 * (1 + 4 * (Q Y : ℝ) / N Y) := by
    have hNp : 0 < N Y := N_pos (by linarith)
    positivity
  refine hh.trans ?_
  unfold pairMajorant
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (classCollisionMeanOnDilations_le d sites k₀ hprime Y) le_rfl) hcoef) le_rfl

theorem pairMajorant_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (classExcessMean (q := q) d sites k₀) l (𝓝 0)) :
    Tendsto (pairMajorant (q := q) d sites k₀) l
      (𝓝 (squareMass (q := q) d sites k₀)) := by
  have hqN : Tendsto (fun Y => 4 * (Q Y : ℝ) / N Y) l (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      (Q_div_N_tendsto.mono_left hl).const_mul 4
  have hb := (collisionBoundaryMean_half_tendsto.mono_left hl).const_mul
    ((q : ℝ) * size (q := q) d sites k₀)
  have he := pair_coupling_error_sharp_tendsto.mono_left hl
  have hh := (((hqN.const_add 1).const_mul 2).mul
    ((hex.const_add (squareMass (q := q) d sites k₀ / 2)).add hb)).add he
  simp only [zero_add, mul_zero, add_zero, mul_one] at hh
  have hc : 2 * (squareMass (q := q) d sites k₀ / 2) = squareMass (q := q) d sites k₀ := by ring
  rw [hc] at hh
  exact hh

/-- The actual positive pair hypothesis of the finite marked S-W field,
on exactly the scale filter supplied by the class excess. -/
theorem actual_positive_pair_error (hprime : ∀ p ∈ sites, Nat.Prime p)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (J Y (1 / 2) * size (q := q) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = ProxyMarkLoss.field d sites k₀ hq Y (1 / 2) (goodClass Y) K)
    (hex : Tendsto (classExcessMean (q := q) d sites k₀) l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (target d sites k₀ hq Y (1 / 2))) /
        (J Y (1 / 2) * size (q := q) d sites k₀ : ℕ))) l (𝓝 0) := by
  let C := squareMass (q := q) d sites k₀
  have hG : (size (q := q) d sites k₀ : ℝ) ≠ 0 := by
    have hg : 0 < size (q := q) d sites k₀ :=
      Fintype.card_pos_iff.mpr ⟨periodicLabel d sites k₀ hq 0⟩
    exact_mod_cast hg.ne'
  have hupper := (pairMajorant_tendsto d sites k₀ hl hex).mul
    (minus_incidence_cell_ratio.mono_left hl)
  have hzero := (hupper.sub_const C).div_const (size (q := q) d sites k₀ : ℝ)
  have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hzero
  simp only [C, mul_one, sub_self, zero_div, max_self] at hmax
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_left _ _)) _ hmax
  filter_upwards [hF, (field_Ptwo_eventually d sites k₀ hq hprime).filter_mono hl,
    minus_cell_incidence_pos.filter_mono hl,
    (target_square_mean_eventually d sites k₀ hq hprime).filter_mono hl]
    with Y hFY hpair hJI hQ
  obtain ⟨K, hKY⟩ := hFY
  have hJ : (J Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.1.ne'
  have hI : (I Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have hQ' : (F Y).qTarget (target d sites k₀ hq Y (1 / 2)) =
      (J Y (1 / 2) : ℝ) * C := by
    rw [hKY]
    exact hQ (1 / 2)
  have hpair' : (F Y).Ptwo / I Y (1 / 2) ≤ pairMajorant (q := q) d sites k₀ Y := by
    rw [hKY]
    exact hpair K
  have hJbound := mul_le_mul_of_nonneg_right hpair'
    (div_nonneg (Nat.cast_nonneg (I Y (1 / 2))) (Nat.cast_nonneg (J Y (1 / 2))))
  have he : (F Y).Ptwo / I Y (1 / 2) * ((I Y (1 / 2) : ℝ) / J Y (1 / 2)) =
      (F Y).Ptwo / J Y (1 / 2) := by field_simp
  rw [he] at hJbound
  apply max_le_max le_rfl
  have hh := div_le_div_of_nonneg_right (sub_le_sub_right hJbound C)
    (Nat.cast_nonneg (size (q := q) d sites k₀) : (0 : ℝ) ≤ size (q := q) d sites k₀)
  rw [hQ']
  convert hh using 1 <;> push_cast <;> field_simp <;> ring

#print axioms field_Ptwo_transfer_normalized
#print axioms actual_positive_pair_error

end LambertDigits.Binary.ProxyPairClosure
