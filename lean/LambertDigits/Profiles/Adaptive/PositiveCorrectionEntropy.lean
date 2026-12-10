import LambertDigits.Profiles.Adaptive.PositiveEventEntropy

/-! # Entropy of a binary correction with rare dependent exceptions

Selective copy of the profile-independent correction-entropy block.
The exceptional record contains the two actual counters. Their dependence
on the correction and on the model is unrestricted; p=0 is included.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive.PositiveEntropy
open LambertDigits.Averages

variable {ι α κ : Type*}

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem eventSampleMean (S : Sample ι) (E : ι → Prop)
    (hp : 0 < eventMass S E) (V : ι → ℝ) :
    (eventSample S E hp).mean V =
      (∑ i ∈ S.s with E i, S.w i * V i) / eventMass S E := by
  change (∑ i ∈ S.s.filter E, (S.w i / eventMass S E) * V i) = _
  simp only [div_mul_eq_mul_div, ← sum_div]

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem eventSampleMeanLe (S : Sample ι) (E : ι → Prop)
    (hp : 0 < eventMass S E) (V : ι → ℝ) {M : ℝ}
    (hV : ∀ i ∈ S.s, 0 ≤ V i) (hM : S.mean V ≤ M) :
    (eventSample S E hp).mean V ≤ M / eventMass S E := by
  rw [eventSampleMean]
  apply div_le_div_of_nonneg_right _ hp.le
  calc
    (∑ i ∈ S.s with E i, S.w i * V i) ≤ ∑ i ∈ S.s, S.w i * V i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i hi _ => mul_nonneg (S.w_nonneg i hi) (hV i hi))
    _ = S.mean V := rfl
    _ ≤ M := hM

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem eventFlagEntropy (S : Sample ι) (E : ι → Prop) :
    S.H (eventRecord E (fun _ => ())) =
      binEntropy (eventMass S E) / log 2 := by
  rcases (eventMassNonneg S E).eq_or_lt with hp | hp
  · rw [eventRecordEntropyZero S E _ hp.symm, ← hp, binEntropy_zero, zero_div]
  · rw [eventRecordEntropy S E _ hp, Sample.H_const, mul_zero, add_zero]

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem exceptionPairEntropyBound (S : Sample ι) (E : ι → Prop)
    (X Y : ι → ℤ) {M : ℝ}
    (hX : S.mean (fun i => |(X i : ℝ)|) ≤ M)
    (hY : S.mean (fun i => |(Y i : ℝ)|) ≤ M) :
    S.H (eventRecord E (fun i => (X i, Y i))) ≤
      binEntropy (eventMass S E) / log 2 +
        eventMass S E *
          (2 * logb 2 (1 + M / eventMass S E) + 6) := by
  rcases (eventMassNonneg S E).eq_or_lt with hp | hp
  · rw [eventRecordEntropyZero S E _ hp.symm, ← hp]
    simp
  · let T := eventSample S E hp
    have hXm : T.mean (fun i => |(X i : ℝ)|) ≤ M / eventMass S E :=
      eventSampleMeanLe S E hp _ (fun _ _ => abs_nonneg _) hX
    have hYm : T.mean (fun i => |(Y i : ℝ)|) ≤ M / eventMass S E :=
      eventSampleMeanLe S E hp _ (fun _ _ => abs_nonneg _) hY
    have hXE := LambertDigits.Foundations.Entropy.entropy_E1_finite T X 0
      (by simpa only [Int.cast_zero, sub_zero] using hXm)
    have hYE := LambertDigits.Foundations.Entropy.entropy_E1_finite T Y 0
      (by simpa only [Int.cast_zero, sub_zero] using hYm)
    have hpair : T.H (fun i => (X i, Y i)) ≤
        2 * logb 2 (1 + M / eventMass S E) + 6 := by
      have hh := T.H_prod_le X Y
      linarith
    rw [eventRecordEntropy S E _ hp]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpair hp.le)

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem correctionEntropyFromTwoRecords (S : Sample ι) (E : ι → Prop)
    (Δ X Y : ι → ℤ) (ε : ℤ)
    (hgood : ∀ i ∈ S.s, ¬ E i → Δ i = 0 ∨ Δ i = ε)
    (hpair : ∀ i ∈ S.s, ∀ j ∈ S.s,
      X j = X i → Y j = Y i → Δ j = Δ i) :
    S.H Δ ≤
      S.H (eventRecord (fun i => ¬ E i ∧ Δ i ≠ 0) (fun _ => ())) +
        S.H (eventRecord E (fun i => (X i, Y i))) := by
  apply S.H_le_add_of_determined
  intro i hi j hj hflag hrecord
  by_cases hEi : E i
  · by_cases hEj : E j
    · have hxy : (X j, Y j) = (X i, Y i) :=
        Option.some.inj (by simpa only [eventRecord, if_pos hEi, if_pos hEj]
          using hrecord)
      exact hpair i hi j hj (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    · simp [eventRecord, hEi, hEj] at hrecord
  · by_cases hEj : E j
    · simp [eventRecord, hEi, hEj] at hrecord
    · by_cases hi0 : Δ i = 0
      · by_cases hj0 : Δ j = 0
        · exact hj0.trans hi0.symm
        · simp [eventRecord, hEi, hEj, hi0, hj0] at hflag
      · by_cases hj0 : Δ j = 0
        · simp [eventRecord, hEi, hEj, hi0, hj0] at hflag
        · exact ((hgood j hj hEj).resolve_left hj0).trans
            ((hgood i hi hEi).resolve_left hi0).symm

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem flatCorrectionEntropyBound (S : Sample ι) (E : ι → Prop)
    (Δ X Y : ι → ℤ) (ε : ℤ) {M : ℝ}
    (hgood : ∀ i ∈ S.s, ¬ E i → Δ i = 0 ∨ Δ i = ε)
    (hpair : ∀ i ∈ S.s, ∀ j ∈ S.s,
      X j = X i → Y j = Y i → Δ j = Δ i)
    (hX : S.mean (fun i => |(X i : ℝ)|) ≤ M)
    (hY : S.mean (fun i => |(Y i : ℝ)|) ≤ M) :
    S.H Δ ≤
      binEntropy (eventMass S (fun i => ¬ E i ∧ Δ i ≠ 0)) / log 2 +
        binEntropy (eventMass S E) / log 2 +
        eventMass S E *
          (2 * logb 2 (1 + M / eventMass S E) + 6) := by
  have h := correctionEntropyFromTwoRecords S E Δ X Y ε hgood hpair
  rw [eventFlagEntropy] at h
  have he := exceptionPairEntropyBound S E X Y hX hY
  linarith

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
def correctionEntropyBound (p q M : ℝ) : ℝ :=
  binEntropy q / log 2 + binEntropy p / log 2 +
    p * (2 * logb 2 (1 + M / p) + 6)

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem rareLogMomentNonneg {p M : ℝ} (hp : 0 ≤ p) (hM : 0 ≤ M) :
    0 ≤ p * log (1 + M / p) := by
  apply mul_nonneg hp
  apply log_nonneg
  have hdiv := div_nonneg hM hp
  linarith

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem rareLogMomentBound {p M : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hM : 0 ≤ M) :
    p * log (1 + M / p) ≤ p * log (1 + M) - p * log p := by
  rcases hp.eq_or_lt with hp0 | hp0
  · rw [← hp0]
    simp
  · have harg : 1 + M / p ≤ (1 + M) / p := by
      apply (le_div_iff₀ hp0).mpr
      rw [add_mul, one_mul, div_mul_cancel₀ _ hp0.ne']
      linarith
    have hlog := log_le_log (by positivity : 0 < 1 + M / p) harg
    rw [log_div (by positivity : 1 + M ≠ 0) hp0.ne'] at hlog
    simpa only [mul_sub] using mul_le_mul_of_nonneg_left hlog hp

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem rareLogMomentTendsto {τ : Type*} {l : Filter τ}
    (p M : τ → ℝ)
    (hp0 : ∀ᶠ t in l, 0 ≤ p t) (hp1 : ∀ᶠ t in l, p t ≤ 1)
    (hM : ∀ᶠ t in l, 0 ≤ M t)
    (hp : Tendsto p l (𝓝 0))
    (hlog : Tendsto (fun t => p t * log (1 + M t)) l (𝓝 0)) :
    Tendsto (fun t => p t * log (1 + M t / p t)) l (𝓝 0) := by
  have hplog : Tendsto (fun t => p t * log (p t)) l (𝓝 0) := by
    simpa only [Function.comp_def, log_zero, mul_zero] using
      (continuous_mul_log.tendsto 0).comp hp
  have hupper : Tendsto
      (fun t => p t * log (1 + M t) - p t * log (p t)) l (𝓝 0) := by
    simpa only [sub_zero] using hlog.sub hplog
  apply squeeze_zero' _ _ hupper
  · filter_upwards [hp0, hM] with t hpt hMt
    exact rareLogMomentNonneg hpt hMt
  · filter_upwards [hp0, hp1, hM] with t hpt hpt1 hMt
    exact rareLogMomentBound hpt hpt1 hMt

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem correctionEntropyBoundTendsto {τ : Type*} {l : Filter τ}
    (p q M : τ → ℝ)
    (hp0 : ∀ᶠ t in l, 0 ≤ p t) (hp1 : ∀ᶠ t in l, p t ≤ 1)
    (hM : ∀ᶠ t in l, 0 ≤ M t)
    (hp : Tendsto p l (𝓝 0)) (hq : Tendsto q l (𝓝 0))
    (hlog : Tendsto (fun t => p t * log (1 + M t)) l (𝓝 0)) :
    Tendsto (fun t => correctionEntropyBound (p t) (q t) (M t)) l (𝓝 0) := by
  have hbp : Tendsto (fun t => binEntropy (p t)) l (𝓝 0) := by
    simpa only [Function.comp_def, binEntropy_zero] using
      (binEntropy_continuous.tendsto 0).comp hp
  have hbq : Tendsto (fun t => binEntropy (q t)) l (𝓝 0) := by
    simpa only [Function.comp_def, binEntropy_zero] using
      (binEntropy_continuous.tendsto 0).comp hq
  have hrare := rareLogMomentTendsto p M hp0 hp1 hM hp hlog
  have hrareb : Tendsto (fun t => p t * logb 2 (1 + M t / p t)) l (𝓝 0) := by
    simpa only [logb, mul_div_assoc, zero_div] using hrare.div_const (log 2)
  have hall := ((hbq.div_const (log 2)).add (hbp.div_const (log 2))).add
    ((hrareb.const_mul 2).add (hp.mul_const 6))
  simp only [zero_div, zero_mul, mul_zero, add_zero] at hall
  convert hall using 1
  funext t
  unfold correctionEntropyBound
  ring

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem flatEntropyTendsto {τ : Type*} {l : Filter τ}
    (S : τ → Sample ι) (Δ : τ → ι → ℤ) (p q M : τ → ℝ)
    (hp0 : ∀ᶠ t in l, 0 ≤ p t) (hp1 : ∀ᶠ t in l, p t ≤ 1)
    (hM : ∀ᶠ t in l, 0 ≤ M t)
    (hp : Tendsto p l (𝓝 0)) (hq : Tendsto q l (𝓝 0))
    (hlog : Tendsto (fun t => p t * log (1 + M t)) l (𝓝 0))
    (hbound : ∀ᶠ t in l,
      (S t).H (Δ t) ≤ correctionEntropyBound (p t) (q t) (M t)) :
    Tendsto (fun t => (S t).H (Δ t)) l (𝓝 0) := by
  apply squeeze_zero' _ hbound
    (correctionEntropyBoundTendsto p q M hp0 hp1 hM hp hq hlog)
  exact Filter.Eventually.of_forall fun t => (S t).H_nonneg (Δ t)

/-- Paper: prop:positive (Proposition F.32), the actual flat correction entropy.
-/
theorem flatCorrectionMixtureEntropyBound (Q : Sample κ) (S : κ → Sample ι)
    {R : ℕ} (E : Fin R → (Σ _k : κ, ι) → Prop)
    (Δ X Y : (Σ _k : κ, ι) → Fin R → ℤ) (ε : Fin R → ℤ) (M : Fin R → ℝ)
    (hgood : ∀ j, ∀ i ∈ (Q.mixture S).s,
      ¬ E j i → Δ i j = 0 ∨ Δ i j = ε j)
    (hpair : ∀ j, ∀ i ∈ (Q.mixture S).s, ∀ i' ∈ (Q.mixture S).s,
      X i' j = X i j → Y i' j = Y i j → Δ i' j = Δ i j)
    (hX : ∀ j, (Q.mixture S).mean (fun i => |(X i j : ℝ)|) ≤ M j)
    (hY : ∀ j, (Q.mixture S).mean (fun i => |(Y i j : ℝ)|) ≤ M j) :
    (∑ k ∈ Q.s, Q.w k * (S k).H (fun i => Δ ⟨k, i⟩)) ≤
      ∑ j : Fin R, correctionEntropyBound
        (eventMass (Q.mixture S) (E j))
        (eventMass (Q.mixture S) (fun i => ¬ E j i ∧ Δ i j ≠ 0)) (M j) := by
  calc
    _ ≤ (Q.mixture S).H Δ := Q.H_mixture_ge_average S Δ
    _ ≤ ∑ j : Fin R, (Q.mixture S).H (fun i => Δ i j) :=
      (Q.mixture S).H_pi_le_sum_bits Δ
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      exact flatCorrectionEntropyBound (Q.mixture S) (E j)
        (fun i => Δ i j) (fun i => X i j) (fun i => Y i j) (ε j)
        (hgood j) (hpair j) (hX j) (hY j)

#print axioms eventSampleMeanLe
#print axioms eventFlagEntropy
#print axioms exceptionPairEntropyBound
#print axioms correctionEntropyFromTwoRecords
#print axioms flatCorrectionEntropyBound
#print axioms rareLogMomentBound
#print axioms rareLogMomentTendsto
#print axioms correctionEntropyBoundTendsto
#print axioms flatEntropyTendsto
#print axioms flatCorrectionMixtureEntropyBound

end LambertDigits.Profiles.Adaptive.PositiveEntropy
