import LambertDigits.Resonance.ProfileModel
import LambertDigits.Resonance.ProfileTransfer
import LambertDigits.MultiValue.Model.Exponential.ActualData

/-! # Entropy transfer for count-dependent site functions

The source, coupling, and score of the multivalue model are unchanged.
Only the observable in the class entropy inequality depends on the profile.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.ZeroBlocks

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a}
variable (C : ModelData d) (F : SiteFunction C) (u : ℕ → ℤ)

theorem class_entropy_ge {B Y s : ℕ} (hB : 2 ≤ B)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hcoeff : ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      truncatedSignedCeilingWord (by omega : 0 < B) u (C.L Y) (C.J Y) (C.D Y) n =
        modelCode C F (by omega) Y s (C.remainder Y s n) (C.counts Y n))
    (hatom : ∀ w : C.Remainder Y s,
      ∀ c : JointWordAlphabet B (C.L Y) (C.D Y), ∀ e : C.PivotRecord Y,
      weightedEventMass (C.reference Y)
          {x | modelCode C F (by omega : 0 < B) Y s w x = c ∧ C.pivotCounts Y s w x = e} ≤
        weightedEventMass (C.reference Y) {x | C.pivotCounts Y s w x = e} *
          Real.exp (-C.score Y e)) :
    C.expectedScore Y s - apEntropy (C.remainder Y s) (C.scale Y) (C.Q Y) s -
      (Real.log 2 +
        countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s) (C.reference Y) *
          C.capacity B Y) ≤
      apEntropy (truncatedSignedCeilingWord (by omega : 0 < B) u
        (C.L Y) (C.J Y) (C.D Y)) (C.scale Y) (C.Q Y) s := by
  let S := apSample (C.scale Y) (C.Q Y) s hQ hN
  let _ : Nonempty (Fin (B ^ C.L Y)) := ⟨⟨0, Nat.pow_pos (by omega)⟩⟩
  have h := LambertDigits.Resonance.Geometry.Converse.actual_entropy_ge_local_atoms S (C.reference_nonneg Y) (C.reference_hasSum Y)
    (C.counts Y) (C.remainder Y s) (modelCode C F (by omega : 0 < B) Y s)
    (C.pivotCounts Y s)
    (truncatedSignedCeilingWord (by omega : 0 < B) u (C.L Y) (C.J Y) (C.D Y))
    hcoeff
    (fun _ e => C.score Y e) hatom
  dsimp only at h
  have he :
      (coupledObservableSample (S.referenceCoupling (C.counts Y) (C.reference Y))
        (S.referenceCoupling_nonneg (C.reference_nonneg Y) (C.counts Y))
        (S.referenceCoupling_hasSum (C.reference_nonneg Y) (C.reference_hasSum Y) (C.counts Y))
        Prod.snd (fun z => C.remainder Y s z.1)
        (modelCode C F (by omega : 0 < B) Y s) (C.pivotCounts Y s)).expectation
          (fun v => C.score Y v.2.2) = C.expectedScore Y s := by
    unfold coupledObservableSample
    rw [finiteObservableSample_expectation]
    change (∑' z : ℕ × C.Source Y,
      (apSample (C.scale Y) (C.Q Y) s hQ hN).referenceCoupling
        (C.counts Y) (C.reference Y) z *
          C.score Y (C.pivotCounts Y s (C.remainder Y s z.1) z.2)) = _
    rw [← C.coupling_eq_referenceCoupling Y s hQ hN]
    rfl
  rw [he] at h
  dsimp only [S] at h
  rw [apSample_H, apSample_H, log_card_jointWordAlphabet] at h
  have hlaw : (apSample (C.scale Y) (C.Q Y) s hQ hN).law (C.counts Y) =
      apLaw (C.counts Y) (C.scale Y) (C.Q Y) s :=
    funext (apSample_law (C.counts Y) s hQ hN)
  rw [hlaw] at h
  exact h

theorem deficit_tendsto_zero {B : ℕ} (hB : 2 ≤ B) (hread : Reads C F u)
    (hmodel : C.ModelApproximation) (hrem : C.RemainderEntropy B)
    (hatom : LocalAtoms C F (by omega : 0 < B))
    (hcover : C.CardCoverage B) (hframe : C.FrameConditions B) :
    Tendsto (fun Y => averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B)
      u (C.L Y) (C.J Y) (C.D Y) (C.scale Y) (C.Q Y)) atTop (𝓝 0) := by
  have hbudget := ((hcover.add hrem).add (C.flagCost_tendsto_zero hB hframe)).add hmodel
  simp only [add_zero] at hbudget
  apply squeeze_zero' _ _ hbudget
  · filter_upwards [hframe.D_pos, hframe.Q_pos, C.eventually_large_classes hframe,
      hframe.L_large.eventually_gt_atTop 0] with Y hD hQ hN hL
    let A := truncatedSignedCeilingWord (by omega : 0 < B) u (C.L Y) (C.J Y) (C.D Y)
    have h := (average_apEntropy_le_residueMixtureEntropy A hQ hN).trans
      (residueMixtureEntropy_le_log_card A hQ hN)
    rw [log_card_jointWordAlphabet] at h
    have hd := (div_le_one (C.capacity_pos hB hL hD)).mpr h
    exact sub_nonneg.mpr hd
  filter_upwards [hframe.D_pos, hframe.Q_pos, C.eventually_large_classes hframe,
    hframe.L_large.eventually_gt_atTop 0, hread, hatom] with Y hD hQ hN hL hc ha
  have hsum := sum_le_sum (s := range (C.Q Y))
    (fun s hs => class_entropy_ge C F u hB hQ hN
      (fun n hn => code_eq_actual C F (by omega) u Y s n (hc s hs n hn)) (ha s hs))
  have hq : (0 : ℝ) < C.Q Y := Nat.cast_pos.mpr hQ
  have hc := C.capacity_pos hB hL hD
  have hh := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hsum hq.le) hc.le
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← sum_mul] at hh
  have heq : C.meanScore Y / C.capacity B Y - C.remainderCost B Y -
      (Real.log 2 / C.capacity B Y + C.meanTV Y) =
      ((∑ s ∈ range (C.Q Y), C.expectedScore Y s) -
        (∑ s ∈ range (C.Q Y), apEntropy (C.remainder Y s) (C.scale Y) (C.Q Y) s) -
        ((C.Q Y : ℝ) * Real.log 2 +
          (∑ s ∈ range (C.Q Y),
            countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s) (C.reference Y)) *
            C.capacity B Y)) / C.Q Y / C.capacity B Y := by
    dsimp only [ModelData.meanScore, ModelData.remainderCost, ModelData.meanTV]
    field_simp
  rw [← heq] at hh
  have hshort : 1 - C.meanScore Y / C.capacity B Y ≤ C.coverageDeficit B Y := le_max_right _ _
  change 1 -
    ((∑ s ∈ range (C.Q Y),
      apEntropy (truncatedSignedCeilingWord (by omega : 0 < B) u
        (C.L Y) (C.J Y) (C.D Y)) (C.scale Y) (C.Q Y) s) / C.Q Y) / C.capacity B Y ≤ _
  linarith

theorem wordDeficit_of_cards (d : MultiValueData a) {B : ℕ} (hB : 2 ≤ B)
    (θ : ℕ → ℝ) (pivot : PaperSelection d B θ)
    (F : SiteFunction (paperData d B θ pivot)) (u : ℕ → ℤ)
    (hθ : ∀ᶠ Y in atTop, 0 < θ Y ∧ θ Y < 1)
    (hr : Reads (paperData d B θ pivot) F u)
    (ha : LocalAtoms (paperData d B θ pivot) F (by omega : 0 < B))
    (hc : (paperData d B θ pivot).CardCoverage B) :
    WordDeficit d.majorantModel hB u := by
  obtain ⟨_, hm, hre, hf⟩ := paperData_actual_inputs d hB θ pivot hθ
  exact deficit_tendsto_zero (paperData d B θ pivot) F u hB hr hm hre ha hc hf

end LambertDigits.Resonance.Lattice
