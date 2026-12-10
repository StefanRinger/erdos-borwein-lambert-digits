import LambertDigits.Binary.ProxyMarkLoss
import LambertDigits.Binary.ProxyCentralLandings
import LambertDigits.Poisson.Hits.MomentsMinus
import LambertDigits.Poisson.Hits.WindowMinusBound

/-!
# The actual target-weighted first moment of the finite proxy field

The weighted source loss is paid with the original bad-class, deletion and
Poisson errors, together with the vanishing q-dependent central boundary.
No first-moment limit is assumed.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyFirstMoment
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open ProxyMarkTargets ProxyMarkLoss
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

/-- Original initial-class average of the actual weighted loss. -/
theorem field_weighted_loss (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    0 ≤ (∑ s, initialWeight Y s * sourceWeightSum d sites k₀ hq Y η s) -
      (field d sites k₀ hq Y η (goodClass Y) K).fTarget (target d sites k₀ hq Y η) ∧
    (∑ s, initialWeight Y s * sourceWeightSum d sites k₀ hq Y η s) -
      (field d sites k₀ hq Y η (goodClass Y) K).fTarget (target d sites k₀ hq Y η) ≤
      (I Y η : ℝ) - ProxyCentralLandings.modelAssemblyHits q Y η K := by
  have h0 := sum_nonneg (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_nonneg (initial_weight_nonneg Y s)
      (model_weighted_loss d sites k₀ hq hprime Y η s (K s)).1)
  have h1 := sum_le_sum (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_le_mul_of_nonneg_left
      (model_weighted_loss d sites k₀ hq hprime Y η s (K s)).2 (initial_weight_nonneg Y s))
  have hcounts (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
      hitsSum (modelPath d sites k₀ hq Y η (goodClass Y) s nz) =
      hitsSum (ProxyCentralLandings.modelListsPath q Y η (goodClass Y) s nz) := by
    simp only [hitsSum, modelPath, marked, ProxyMarkField.markedList,
      card_marks_list_lift, ProxyCentralLandings.modelListsPath]
  simp_rw [hcounts] at h1
  simp only [mul_sub, sum_sub_distrib] at h0 h1
  rw [← field_Ftarget] at h0 h1
  rw [← sum_mul, initial_weight_sum, one_mul] at h1
  exact ⟨h0, h1⟩

def lossRate (q : ℕ) (Y η : ℝ) : ℝ :=
  ((I Y η : ℝ) - ProxyCentralLandings.centralNumber q Y η) / I Y η + badClassMass Y +
    (∑ s, initialWeight Y s * deletionSum Y η s) / I Y η + poissonTailRate Y

theorem field_first_loss_le (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y η) (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hsmall : 2 * w Y ≤ x0 Y) :
    |(field d sites k₀ hq Y η (goodClass Y) K).fTarget (target d sites k₀ hq Y η) / I Y η -
      (∑ s, initialWeight Y s * sourceWeightSum d sites k₀ hq Y η s) / I Y η| ≤
      lossRate q Y η := by
  have hIpos : (0 : ℝ) < I Y η := by exact_mod_cast hI
  have hw := field_weighted_loss d sites k₀ hq hprime Y η K
  have ht := ProxyCentralLandings.central_number_le_assembly_hits q Y η K hdQ hsmall
  calc
    _ = ((∑ s, initialWeight Y s * sourceWeightSum d sites k₀ hq Y η s) -
      (field d sites k₀ hq Y η (goodClass Y) K).fTarget (target d sites k₀ hq Y η)) / I Y η := by
      rw [← sub_div, abs_div, abs_of_pos hIpos, abs_sub_comm, abs_of_nonneg hw.1]
    _ ≤ ((I Y η : ℝ) - ProxyCentralLandings.modelAssemblyHits q Y η K) / I Y η :=
      div_le_div_of_nonneg_right hw.2 hIpos.le
    _ ≤ lossRate q Y η := by
      apply (div_le_iff₀ hIpos).2
      unfold lossRate
      field_simp
      nlinarith

theorem lossRate_tendsto (q : ℕ) :
    Tendsto (fun Y => lossRate q Y (1 / 2)) atTop (𝓝 0) := by
  have hI := minus_incidence_cell_ratio
  have hC := ProxyCentralLandings.central_normalization_tendsto q (1 / 2)
    (by norm_num) (by norm_num)
  have hInv : Tendsto (fun Y => (J Y (1 / 2) : ℝ) / I Y (1 / 2)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hI.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hb0 := (hI.sub hC).div hI (by norm_num : (1 : ℝ) ≠ 0)
  norm_num only [sub_self, zero_div] at hb0
  have hb : Tendsto (fun Y =>
      ((I Y (1 / 2) : ℝ) - ProxyCentralLandings.centralNumber q Y (1 / 2)) /
        I Y (1 / 2)) atTop (𝓝 0) := by
    apply hb0.congr'
    filter_upwards [minus_cell_incidence_pos] with Y hJI
    have hJ : (J Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.1.ne'
    change (((I Y (1 / 2) : ℝ) / J Y (1 / 2) -
      (ProxyCentralLandings.centralNumber q Y (1 / 2) : ℝ) / J Y (1 / 2)) /
      ((I Y (1 / 2) : ℝ) / J Y (1 / 2))) = _
    field_simp
  have hd0 := (deletion_mass_tendsto_half (1 / 2) (by norm_num) (by norm_num)).mul hInv
  norm_num only [zero_mul] at hd0
  have hd : Tendsto (fun Y =>
      (∑ s, initialWeight Y s * deletionSum Y (1 / 2) s) / I Y (1 / 2)) atTop (𝓝 0) := by
    apply hd0.congr'
    filter_upwards [minus_cell_incidence_pos] with Y hJI
    have hJ : (J Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.1.ne'
    unfold deletionMass
    field_simp
  simpa only [lossRate, add_zero] using
    ((hb.add badClassMass_tendsto).add hd).add poissonTailRate_tendsto

/-- Genuine target-weighted first moment. The actual model identification
is required only eventually, as supplied by the original coupling theorem. -/
theorem actual_first_moment (hprime : ∀ p ∈ sites, Nat.Prime p)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (J Y (1 / 2) * size (q := q) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = field d sites k₀ hq Y (1 / 2) (goodClass Y) K) :
    Tendsto (fun Y => (F Y).fTarget (target d sites k₀ hq Y (1 / 2)) / I Y (1 / 2)) l
      (𝓝 ((q : ℝ) * ∑ γ : FiniteProxyLabel d sites k₀ q,
        (finiteProxyDensity d sites k₀ q γ)^2)) := by
  let C := (q : ℝ) * ∑ γ : FiniteProxyLabel d sites k₀ q,
    (finiteProxyDensity d sites k₀ q γ)^2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    ((lossRate_tendsto q).mono_left hl)
  filter_upwards [hF, minus_cell_incidence_pos.filter_mono hl,
    eventually_poissonTailCut_lower.filter_mono hl,
    (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (sourceWeightSum_mean_eventually d sites k₀ hq hprime).filter_mono hl]
    with Y hFY hJI hsmall hlam hnu hsource
  obtain ⟨K, hKY⟩ := hFY
  rw [hKY]
  have hI : (I Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have hh := field_first_loss_le d sites k₀ hq hprime Y (1 / 2) K hJI.2
    (fun v hv => dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv)
      ((dilations_le hv).trans
        (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0)))) hsmall.1
  rw [hsource (1 / 2)] at hh
  have he : ((I Y (1 / 2) : ℝ) * C) / I Y (1 / 2) = C := by field_simp
  dsimp only [C] at he
  simpa only [Real.norm_eq_abs, he] using hh

/-- The normalization needed by the S-W intensity estimate. -/
theorem actual_weighted_first_minus_square (hprime : ∀ p ∈ sites, Nat.Prime p)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (J Y (1 / 2) * size (q := q) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = field d sites k₀ hq Y (1 / 2) (goodClass Y) K) :
    Tendsto (fun Y =>
      ((F Y).fTarget (target d sites k₀ hq Y (1 / 2)) -
        (F Y).qTarget (target d sites k₀ hq Y (1 / 2))) /
        (J Y (1 / 2) * size (q := q) d sites k₀ : ℕ)) l (𝓝 0) := by
  let C := (q : ℝ) * ∑ γ : FiniteProxyLabel d sites k₀ q,
    (finiteProxyDensity d sites k₀ q γ)^2
  have hG : (size (q := q) d sites k₀ : ℝ) ≠ 0 := by
    have hg : 0 < size (q := q) d sites k₀ :=
      Fintype.card_pos_iff.mpr ⟨periodicLabel d sites k₀ hq 0⟩
    exact_mod_cast hg.ne'
  have hFirst : Tendsto (fun Y =>
      (F Y).fTarget (target d sites k₀ hq Y (1 / 2)) / I Y (1 / 2)) l (𝓝 C) :=
    actual_first_moment d sites k₀ hq hprime hl F hF
  have hh := ((hFirst.mul (minus_incidence_cell_ratio.mono_left hl)).sub
    (tendsto_const_nhds (x := C))).div_const (size (q := q) d sites k₀ : ℝ)
  simp only [mul_one, sub_self, zero_div] at hh
  apply hh.congr'
  filter_upwards [hF, minus_cell_incidence_pos.filter_mono hl,
    (target_square_mean_eventually d sites k₀ hq hprime).filter_mono hl]
    with Y hFY hJI hQ
  obtain ⟨K, hKY⟩ := hFY
  have hJ : (J Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.1.ne'
  have hI : (I Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have hQ' : (F Y).qTarget (target d sites k₀ hq Y (1 / 2)) =
      (J Y (1 / 2) : ℝ) * C := by
    rw [hKY]
    exact hQ (1 / 2)
  rw [hQ']
  push_cast
  field_simp

#print axioms field_first_loss_le
#print axioms lossRate_tendsto
#print axioms actual_first_moment
#print axioms actual_weighted_first_minus_square

end LambertDigits.Binary.ProxyFirstMoment
