import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.ScaleContinuity
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.DyadicCesaro
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.ScaleLocalFrequency

/-!
# Octave maximal entropy forces ordinary normality

The weights and the finite octave are selected after the requested entropy
tolerance. Their pointwise lower bound ensures that a fixed relative
neighborhood of the largest divisor carries positive total weight.
Continuity in the real scale then gives maximal entropy at every large
scale. No arithmetic hypothesis occurs in this module.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The abstract octave hypothesis. The octave and its weights may depend
on the word length and tolerance, and are fixed before the real scale. -/
def HasOctaveMaxEntropy (B : ℕ) (α : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε →
    ∃ D : ℕ, 1 ≤ D ∧ ∃ w : ℕ → ℝ,
      (∀ d ∈ Ioc (D / 2) D, 0 ≤ w d) ∧
      (∀ d ∈ Ioc (D / 2) D, 1 / (4 * (D : ℝ)) ≤ w d) ∧
      (∑ d ∈ Ioc (D / 2) D, w d = 1) ∧
      ∀ᶠ N : ℝ in atTop,
        1 - ε ≤ ∑ d ∈ Ioc (D / 2) D, w d *
          (blockEntropy B r (dyadicFreq B r α (N / d)) / (r * logb 2 B))

/-- Divisors sufficiently close to the right endpoint lie in the octave. -/
theorem octave_near_right_subset {D : ℕ} (hD : 1 ≤ D) {θ : ℝ}
    (hθ : 0 < θ) (hθhalf : θ ≤ 1 / 2) :
    Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D ⊆ Ioc (D / 2) D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hden : 0 < 1 + θ := by linarith
  have hhalf : ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) / 2 := by
    have hn : D / 2 + D / 2 ≤ D := by omega
    have hr : ((D / 2 : ℕ) : ℝ) + (D / 2 : ℕ) ≤ (D : ℝ) := by exact_mod_cast hn
    linarith
  have hquot : (D : ℝ) / 2 < (D : ℝ) / (1 + θ) := by
    rw [lt_div_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hθhalf hDr.le
    nlinarith
  intro d hd
  obtain ⟨hdlo, hdhi⟩ := mem_Icc.mp hd
  have hdloR : (⌈(D : ℝ) / (1 + θ)⌉₊ : ℝ) ≤ d := by exact_mod_cast hdlo
  have hlt : ((D / 2 : ℕ) : ℝ) < d :=
    hhalf.trans_lt (hquot.trans_le ((Nat.le_ceil _).trans hdloR))
  exact mem_Ioc.mpr ⟨by exact_mod_cast hlt, hdhi⟩

/-- The right-end neighborhood has a positive proportion of all divisors.
The bound is valid even when the neighborhood contains only its endpoint. -/
theorem octave_near_right_card_ge {D : ℕ} (hD : 1 ≤ D) {θ : ℝ}
    (hθ : 0 < θ) (hθhalf : θ ≤ 1 / 2) :
    (D : ℝ) * θ / 2 ≤ ((Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D).card : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hden : 0 < 1 + θ := by linarith
  let q : ℝ := (D : ℝ) / (1 + θ)
  let m : ℕ := ⌈q⌉₊
  have hm : m ≤ D := Nat.ceil_le.mpr (div_le_self hDr.le (by linarith))
  have hcard : ((Icc m D).card : ℝ) = (D : ℝ) + 1 - m := by
    rw [Nat.card_Icc, Nat.cast_sub (show m ≤ D + 1 by omega)]
    norm_num
  have hceil : (m : ℝ) < q + 1 := Nat.ceil_lt_add_one (by dsimp [q]; positivity)
  have hcardlo : (D : ℝ) - q ≤ ((Icc m D).card : ℝ) := by
    rw [hcard]
    linarith
  have hqhalf : (D : ℝ) / 2 ≤ q :=
    div_le_div_of_nonneg_left hDr.le hden (by linarith : 1 + θ ≤ 2)
  have hqmul : q * (1 + θ) = (D : ℝ) := div_mul_cancel₀ _ hden.ne'
  have hmul := mul_le_mul_of_nonneg_right hqhalf hθ.le
  change (D : ℝ) * θ / 2 ≤ ((Icc m D).card : ℝ)
  nlinarith

/-- The minimum individual weight supplies uniform mass near the largest
divisor, independently of the octave size and the selected weights. -/
theorem octave_near_right_weight_mass {D : ℕ} (hD : 1 ≤ D) {θ : ℝ}
    (hθ : 0 < θ) (hθhalf : θ ≤ 1 / 2) (w : ℕ → ℝ)
    (hw : ∀ d ∈ Ioc (D / 2) D, 1 / (4 * (D : ℝ)) ≤ w d) :
    θ / 8 ≤ ∑ d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, w d := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hsub := octave_near_right_subset hD hθ hθhalf
  have hcard := octave_near_right_card_ge hD hθ hθhalf
  calc
    θ / 8 = ((D : ℝ) * θ / 2) * (1 / (4 * (D : ℝ))) := by
      field_simp
      norm_num
    _ ≤ ((Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D).card : ℝ) *
        (1 / (4 * (D : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, 1 / (4 * (D : ℝ)) := by simp
    _ ≤ _ := sum_le_sum fun d hd => hw d (hsub hd)

/-- Maximal octave entropy forces an arbitrarily small entropy deficit
at every sufficiently large real scale. -/
theorem HasOctaveMaxEntropy.eventually_entropy_ge {B : ℕ} (hB : 2 ≤ B)
    {α : ℝ} (h : HasOctaveMaxEntropy B α) (r : ℕ) (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      (1 - ε) * (r * logb 2 B) ≤ blockEntropy B r (dyadicFreq B r α Y) := by
  have hB0 : 0 < B := by omega
  let cap : ℝ := r * logb 2 B
  have hcap : 0 < cap := wordCapacity_pos hB hr
  obtain ⟨δ, hδ, hcont⟩ := exists_delta_finiteEntropy
    (α := Fin (B ^ r)) (ε := (ε / 2) * cap) (by positivity)
  let θ : ℝ := min (1 / 2) (δ / 14)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθhalf : θ ≤ 1 / 2 := min_le_left _ _
  have hθ1 : θ ≤ 1 := hθhalf.trans (by norm_num)
  have hθδ : 14 * θ ≤ δ := by
    have hle : θ ≤ δ / 14 := min_le_right _ _
    linarith
  obtain ⟨D, hD, w, hw0, hwmin, hwsum, havg⟩ :=
    h r hr ((ε / 2) * θ / 8) (by positivity)
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have ht : Tendsto (fun Y : ℝ => (D : ℝ) * Y) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hDr).mpr tendsto_id
  have hsub := octave_near_right_subset hD hθ hθhalf
  have hmass := octave_near_right_weight_mass hD hθ hθhalf w hwmin
  filter_upwards [ht.eventually havg, eventually_ge_atTop (4 / θ)] with Y hYavg hY
  have hY0 : 0 ≤ Y := (div_nonneg (by norm_num) hθ.le).trans hY
  have hθY : 4 ≤ θ * Y := by
    have hmul := (div_le_iff₀ hθ).mp hY
    nlinarith
  have hY1 : 1 ≤ Y := by
    have hmul := mul_le_mul_of_nonneg_right hθ1 hY0
    nlinarith
  have hscale (d : ℕ) (hd : d ∈ Ioc (D / 2) D) :
      Y ≤ (D : ℝ) * Y / d := by
    have hdpos : (0 : ℝ) < d := by
      exact_mod_cast (show 0 < d by have := (mem_Ioc.mp hd).1; omega)
    have hdD : (d : ℝ) ≤ D := by exact_mod_cast (mem_Ioc.mp hd).2
    rw [le_div_iff₀ hdpos]
    nlinarith [mul_le_mul_of_nonneg_right hdD hY0]
  have hsmallscale (d : ℕ) (hd : d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D) :
      (D : ℝ) * Y / d ≤ (1 + θ) * Y := by
    have hdpos : (0 : ℝ) < d := by
      exact_mod_cast (show 0 < d by have := (mem_Ioc.mp (hsub hd)).1; omega)
    have hdlo : (D : ℝ) / (1 + θ) ≤ d :=
      (Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hd).1)
    have hmul : (D : ℝ) ≤ (d : ℝ) * (1 + θ) :=
      (div_le_iff₀ (by linarith : 0 < 1 + θ)).mp hdlo
    rw [div_le_iff₀ hdpos]
    nlinarith [mul_le_mul_of_nonneg_right hmul hY0]
  let F : ℕ → ℝ := fun d =>
    1 - blockEntropy B r (dyadicFreq B r α ((D : ℝ) * Y / d)) / cap
  let E : ℝ := 1 - blockEntropy B r (dyadicFreq B r α Y) / cap
  have hF (d : ℕ) (hd : d ∈ Ioc (D / 2) D) : 0 ≤ F d := by
    dsimp [F]
    have hu := blockEntropy_dyadicFreq_le hB0 r α ((D : ℝ) * Y / d)
      (hY1.trans (hscale d hd))
    have hdiv : blockEntropy B r (dyadicFreq B r α ((D : ℝ) * Y / d)) / cap ≤ 1 :=
      (div_le_one hcap).mpr hu
    linarith
  have hclose (d : ℕ) (hd : d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D) :
      |blockEntropy B r (dyadicFreq B r α ((D : ℝ) * Y / d)) -
        blockEntropy B r (dyadicFreq B r α Y)| ≤ (ε / 2) * cap := by
    rw [blockEntropy_eq_finiteEntropy, blockEntropy_eq_finiteEntropy]
    apply hcont
    · exact fun v => dyadicFreq_mem_Icc B r α _ (hY1.trans (hscale d (hsub hd))) v
    · exact fun v => dyadicFreq_mem_Icc B r α Y hY1 v
    · intro v
      rw [abs_sub_comm]
      exact (abs_dyadicFreq_sub_le_of_close_scale B r α hθ hθ1 hY
        (hscale d (hsub hd)) (hsmallscale d hd) v).trans hθδ
  have hFlower (d : ℕ) (hd : d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D) :
      E - ε / 2 ≤ F d := by
    have hc := (abs_le.mp (hclose d hd)).2
    have hquot :
        blockEntropy B r (dyadicFreq B r α ((D : ℝ) * Y / d)) / cap ≤
          blockEntropy B r (dyadicFreq B r α Y) / cap + ε / 2 := by
      rw [div_le_iff₀ hcap]
      have hcancel := div_mul_cancel₀
        (blockEntropy B r (dyadicFreq B r α Y)) hcap.ne'
      nlinarith
    dsimp [E, F]
    linarith
  have htotal : (∑ d ∈ Ioc (D / 2) D, w d * F d) ≤ (ε / 2) * θ / 8 := by
    have hid :
        (∑ d ∈ Ioc (D / 2) D, w d * F d) =
          1 - ∑ d ∈ Ioc (D / 2) D, w d *
            (blockEntropy B r (dyadicFreq B r α ((D : ℝ) * Y / d)) / cap) := by
      dsimp [F]
      simp only [mul_sub, mul_one, sum_sub_distrib, hwsum]
    rw [hid]
    exact sub_le_iff_le_add.mpr (by linarith [hYavg])
  have hE : E ≤ ε := by
    by_cases hEsmall : E ≤ ε / 2
    · linarith
    · have hEpos : 0 ≤ E - ε / 2 := by linarith
      have hcost : θ / 8 * (E - ε / 2) ≤ (ε / 2) * θ / 8 := by
        calc
          θ / 8 * (E - ε / 2) ≤
              (∑ d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, w d) * (E - ε / 2) :=
            mul_le_mul_of_nonneg_right hmass hEpos
          _ = ∑ d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, w d * (E - ε / 2) :=
            by rw [sum_mul]
          _ ≤ ∑ d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, w d * F d :=
            sum_le_sum fun d hd =>
              mul_le_mul_of_nonneg_left (hFlower d hd) (hw0 d (hsub hd))
          _ ≤ ∑ d ∈ Ioc (D / 2) D, w d * F d :=
            sum_le_sum_of_subset_of_nonneg hsub
              (fun d hd _ => mul_nonneg (hw0 d hd) (hF d hd))
          _ ≤ _ := htotal
      have hcost' : θ / 8 * (E - ε / 2) ≤ (θ / 8) * (ε / 2) := by
        calc _ ≤ _ := hcost
          _ = _ := by ring
      have hcancel := le_of_mul_le_mul_left hcost' (show 0 < θ / 8 by positivity)
      linarith
  have hquot : 1 - ε ≤ blockEntropy B r (dyadicFreq B r α Y) / cap := by
    dsimp [E] at hE
    linarith
  exact (le_div_iff₀ hcap).mp hquot

/-- Every fixed dyadic word entropy tends to its full capacity through all
real scales under the abstract octave hypothesis. -/
theorem HasOctaveMaxEntropy.tendsto_blockEntropy {B : ℕ} (hB : 2 ≤ B)
    {α : ℝ} (h : HasOctaveMaxEntropy B α) (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun Y : ℝ => blockEntropy B r (dyadicFreq B r α Y)) atTop
      (𝓝 (r * logb 2 B)) := by
  have hcap := wordCapacity_pos hB hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlo := h.eventually_entropy_ge hB r hr
    (ε := ε / (2 * (r * logb 2 B))) (by positivity)
  filter_upwards [hlo, eventually_ge_atTop (1 : ℝ)] with Y hlow hY
  have hu := blockEntropy_dyadicFreq_le (by omega : 0 < B) r α Y hY
  have heq : (1 - ε / (2 * (r * logb 2 B))) * (r * logb 2 B) =
      r * logb 2 B - ε / 2 := by
    rw [sub_mul, one_mul, ← div_div, div_mul_cancel₀ _ hcap.ne']
  rw [heq] at hlow
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

/-- Maximal dyadic entropy gives the exact standard normality statement.
This interface is also used after the additive-companion transfer. -/
theorem isNormal_of_tendsto_dyadicEntropy {B : ℕ} (hB : 2 ≤ B) (α : ℝ)
    (h : ∀ r : ℕ, 1 ≤ r →
      Tendsto (fun Y : ℝ => blockEntropy B r (dyadicFreq B r α Y)) atTop
        (𝓝 (r * logb 2 B))) :
    PrimeGapNormality.BFree.IsNormal B α := by
  apply isNormal_of_dyadicFreq_tendsto hB α
  intro r hr v hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hfour : 0 < 4 * log (2 : ℝ) := by positivity
  have hbelow : r * logb 2 B - ε ^ 2 / (4 * log 2) < r * logb 2 B := by
    have hpos : 0 < ε ^ 2 / (4 * log 2) := by positivity
    linarith
  filter_upwards [(h r hr).eventually (lt_mem_nhds hbelow),
    eventually_ge_atTop (1 : ℝ)] with Y hYentropy hY
  have hp := abs_dyadicFreq_sub_uniform_sq_le (by omega : 0 < B) r α Y hY hv
  have hgap : r * logb 2 B - blockEntropy B r (dyadicFreq B r α Y) <
      ε ^ 2 / (4 * log 2) := by linarith
  have hsq : |dyadicFreq B r α Y v - 1 / (B : ℝ) ^ r| ^ 2 < ε ^ 2 := by
    have hmul := (lt_div_iff₀ hfour).mp hgap
    nlinarith
  have habs := (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hsq
  simpa only [Real.dist_eq, one_div] using habs

/-- The abstract octave hypothesis implies ordinary normality with no
subsequence restriction and no change to the imported definition. -/
theorem HasOctaveMaxEntropy.isNormal {B : ℕ} (hB : 2 ≤ B)
    {α : ℝ} (h : HasOctaveMaxEntropy B α) :
    PrimeGapNormality.BFree.IsNormal B α :=
  isNormal_of_tendsto_dyadicEntropy hB α (fun r hr => h.tendsto_blockEntropy hB r hr)

end LambertDigits.Averages
