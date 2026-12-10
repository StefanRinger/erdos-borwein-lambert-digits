import LambertDigits.Profiles.Adaptive.PositiveCorrectionEntropy

/-! # Rare dependent records on the actual residue mixture

Selective copy of the profile-independent rare-reading block. The rare
mask may depend on the source class, and the observable may depend on every
other coordinate. The proof uses the true common mixture and includes mass zero.
-/
noncomputable section
open Finset Real Filter
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveEntropy
open LambertDigits.Averages

/-- Paper: prop:positive (Proposition F.32), rare dependent reads on the actual residue mixture.
-/
def rareReadEntropyBound (ρ C : ℝ) : ℝ :=
  binEntropy ρ / log 2 + ρ * (logb 2 (1 + C / ρ) + 3)

/-- Paper: prop:positive (Proposition F.32), rare dependent reads on the actual residue mixture.
-/
theorem rareRecordEntropyBound {ι : Type*} (S : Sample ι)
    (lesen : ι → Prop) (X : ι → ℤ) {C : ℝ}
    (hM : S.mean (fun i => |(X i : ℝ)|) ≤ C) :
    S.H (eventRecord lesen X) ≤ rareReadEntropyBound (eventMass S lesen) C := by
  rcases (eventMassNonneg S lesen).eq_or_lt with hρ | hρ
  · rw [eventRecordEntropyZero S lesen X hρ.symm, ← hρ]
    simp [rareReadEntropyBound]
  · have hm := eventSampleMeanLe S lesen hρ
      (fun i => |(X i : ℝ)|) (fun _ _ => abs_nonneg _) hM
    have hE1 := LambertDigits.Foundations.Entropy.entropy_E1_finite (eventSample S lesen hρ) X 0
      (by simpa only [Int.cast_zero, sub_zero] using hm)
    rw [eventRecordEntropy S lesen X hρ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hE1 hρ.le)

/-- Paper: prop:positive (Proposition F.32), rare dependent reads on the actual residue mixture.
-/
theorem readMassMixture {κ ι : Type*} (Q : Sample κ) (S : κ → Sample ι)
    (lesen : κ → Prop) :
    eventMass (Q.mixture S) (fun i => lesen i.1) = eventMass Q lesen := by
  unfold eventMass
  simp only [Sample.mixture, sum_filter, sum_sigma]
  apply sum_congr rfl
  intro k _hk
  by_cases hk : lesen k
  · simp only [hk, if_true, ← mul_sum, (S k).sum_w, mul_one]
  · simp only [hk, if_false, sum_const_zero]

/-- Paper: prop:positive (Proposition F.32), rare dependent reads on the actual residue mixture.
-/
theorem rareComponentEntropyBound {κ ι : Type*}
    (Q : Sample κ) (S : κ → Sample ι) (lesen : κ → Prop)
    (X : (Σ _k : κ, ι) → ℤ) {C : ℝ}
    (hM : (Q.mixture S).mean (fun i => |(X i : ℝ)|) ≤ C) :
    (∑ k ∈ Q.s, Q.w k * (if lesen k then (S k).H (fun i => X ⟨k,i⟩) else 0)) ≤
      rareReadEntropyBound (eventMass Q lesen) C := by
  let W := eventRecord (fun i : (Σ _k : κ, ι) => lesen i.1) X
  have hcomponent (k : κ) :
      (if lesen k then (S k).H (fun i => X ⟨k,i⟩) else 0) ≤
        (S k).H (fun i => W ⟨k,i⟩) := by
    by_cases hk : lesen k
    · rw [if_pos hk]
      apply (S k).H_le_of_determined
      intro i _hi j _hj heq
      exact Option.some.inj (by simpa only [W, eventRecord, if_pos hk] using heq)
    · rw [if_neg hk]
      exact (S k).H_nonneg _
  have hmixture :
      (∑ k ∈ Q.s, Q.w k * (if lesen k then (S k).H (fun i => X ⟨k,i⟩) else 0)) ≤
        (Q.mixture S).H W := by
    exact (sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (hcomponent k) (Q.w_nonneg k hk))).trans
        (Q.H_mixture_ge_average S W)
  have hrare := rareRecordEntropyBound (Q.mixture S)
    (fun i => lesen i.1) X hM
  rw [readMassMixture Q S lesen] at hrare
  exact hmixture.trans hrare

/-- Paper: prop:positive (Proposition F.32), rare dependent reads on the actual residue mixture.
-/
theorem rareReadEntropyBoundTendsto {τ : Type*} {l : Filter τ}
    (ρ : τ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hρ0 : ∀ᶠ t in l, 0 ≤ ρ t) (hρ1 : ∀ᶠ t in l, ρ t ≤ 1)
    (hρ : Tendsto ρ l (𝓝 0)) :
    Tendsto (fun t => rareReadEntropyBound (ρ t) C) l (𝓝 0) := by
  have hlog : Tendsto (fun t => ρ t * log (1 + C)) l (𝓝 0) := by
    simpa only [zero_mul] using hρ.mul_const (log (1 + C))
  have hrare := rareLogMomentTendsto ρ (fun _ => C) hρ0 hρ1
    (Filter.Eventually.of_forall fun _ => hC) hρ hlog
  have hrareb : Tendsto (fun t => ρ t * logb 2 (1 + C / ρ t)) l (𝓝 0) := by
    simpa only [logb, mul_div_assoc, zero_div] using hrare.div_const (log 2)
  have hb : Tendsto (fun t => binEntropy (ρ t)) l (𝓝 0) := by
    simpa only [Function.comp_def, binEntropy_zero] using
      (binEntropy_continuous.tendsto 0).comp hρ
  have hall := (hb.div_const (log 2)).add (hrareb.add (hρ.mul_const 3))
  simp only [zero_div, zero_mul, add_zero] at hall
  convert hall using 1
  funext t
  unfold rareReadEntropyBound
  ring

/-- Paper: prop:positive (Proposition F.32), rare dependent reads on the actual residue mixture.
-/
theorem rareComponentEntropyTendsto
    {τ : Type*} {l : Filter τ} {κ ι : τ → Type*}
    (Q : ∀ t, Sample (κ t)) (S : ∀ t, κ t → Sample (ι t))
    (lesen : ∀ t, κ t → Prop) (X : ∀ t, (Σ _k : κ t, ι t) → ℤ)
    (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ᶠ t in l, ((Q t).mixture (S t)).mean (fun i => |(X t i : ℝ)|) ≤ C)
    (hρ : Tendsto (fun t => eventMass (Q t) (lesen t)) l (𝓝 0)) :
    Tendsto (fun t => ∑ k ∈ (Q t).s, (Q t).w k *
      (if lesen t k then (S t k).H (fun i => X t ⟨k,i⟩) else 0)) l (𝓝 0) := by
  apply squeeze_zero' _ _ (rareReadEntropyBoundTendsto _ C hC
    (Filter.Eventually.of_forall fun t => eventMassNonneg (Q t) (lesen t))
    (Filter.Eventually.of_forall fun t => eventMassLeOne (Q t) (lesen t)) hρ)
  · exact Filter.Eventually.of_forall fun t => sum_nonneg fun k hk =>
      mul_nonneg ((Q t).w_nonneg k hk) (by
        split_ifs <;> first | exact (S t k).H_nonneg _ | exact le_rfl)
  · filter_upwards [hM] with t ht
    exact rareComponentEntropyBound (Q t) (S t) (lesen t) (X t) ht

/-- Paper: prop:positive (Proposition F.32), rare dependent reads on the actual residue mixture.
-/
theorem rareVectorEntropyBound {κ ι : Type*}
    (Q : Sample κ) (S : κ → Sample ι) {R : ℕ}
    (lesen : Fin R → κ → Prop) (X : (Σ _k : κ, ι) → Fin R → ℤ)
    {ρ C : ℝ}
    (hlesen : ∀ j, eventMass Q (lesen j) = ρ)
    (hM : ∀ j, (Q.mixture S).mean (fun i => |(X i j : ℝ)|) ≤ C) :
    (∑ k ∈ Q.s, Q.w k * (S k).H (fun i j =>
      eventRecord (fun u : (Σ _k : κ, ι) => lesen j u.1)
        (fun u => X u j) ⟨k,i⟩)) ≤ (R : ℝ) * rareReadEntropyBound ρ C := by
  let W : (Σ _k : κ, ι) → Fin R → Option ℤ := fun i j =>
    eventRecord (fun u => lesen j u.1) (fun u => X u j) i
  have hcoord (j : Fin R) :
      (Q.mixture S).H (fun i => W i j) ≤ rareReadEntropyBound ρ C := by
    have h := rareRecordEntropyBound (Q.mixture S)
      (fun u => lesen j u.1) (fun u => X u j) (hM j)
    rwa [readMassMixture Q S (lesen j), hlesen j] at h
  calc
    _ ≤ (Q.mixture S).H W := Q.H_mixture_ge_average S W
    _ ≤ ∑ j : Fin R, (Q.mixture S).H (fun i => W i j) :=
      (Q.mixture S).H_pi_le_sum_bits W
    _ ≤ ∑ _j : Fin R, rareReadEntropyBound ρ C := sum_le_sum (fun j _ => hcoord j)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Paper: prop:positive (Proposition F.32), a variable unconditioned moment
is allowed when its actual rare logarithmic budget tends to zero.
-/
theorem rareReadEntropyBoundVariableTendsto {τ : Type*} {l : Filter τ}
    (ρ M : τ → ℝ)
    (hρ0 : ∀ᶠ t in l, 0 ≤ ρ t) (hρ1 : ∀ᶠ t in l, ρ t ≤ 1)
    (hM : ∀ᶠ t in l, 0 ≤ M t)
    (hρ : Tendsto ρ l (𝓝 0))
    (hlog : Tendsto (fun t => ρ t * log (1 + M t)) l (𝓝 0)) :
    Tendsto (fun t => rareReadEntropyBound (ρ t) (M t)) l (𝓝 0) := by
  have hrare := rareLogMomentTendsto ρ M hρ0 hρ1 hM hρ hlog
  have hrareb : Tendsto (fun t => ρ t * logb 2 (1 + M t / ρ t)) l (𝓝 0) := by
    simpa only [logb, mul_div_assoc, zero_div] using hrare.div_const (log 2)
  have hb : Tendsto (fun t => binEntropy (ρ t)) l (𝓝 0) := by
    simpa only [Function.comp_def, binEntropy_zero] using
      (binEntropy_continuous.tendsto 0).comp hρ
  have hall := (hb.div_const (log 2)).add (hrareb.add (hρ.mul_const 3))
  simp only [zero_div, zero_mul, add_zero] at hall
  convert hall using 1
  funext t
  unfold rareReadEntropyBound
  ring

/-- Paper: prop:positive (Proposition F.32), nonnegativity of the full
rare-record entropy majorant, including the zero-density endpoint.
-/
theorem rareReadEntropyBoundNonneg {ρ C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C) :
    0 ≤ rareReadEntropyBound ρ C := by
  unfold rareReadEntropyBound
  apply add_nonneg
  · exact div_nonneg (binEntropy_nonneg hρ0 hρ1) (log_pos one_lt_two).le
  · apply mul_nonneg hρ0
    apply add_nonneg _ (by norm_num)
    rw [logb]
    exact div_nonneg (log_nonneg (by linarith [div_nonneg hC hρ0]))
      (log_pos one_lt_two).le

end LambertDigits.Profiles.Adaptive.PositiveEntropy
#print axioms LambertDigits.Profiles.Adaptive.PositiveEntropy.rareVectorEntropyBound
#print axioms LambertDigits.Profiles.Adaptive.PositiveEntropy.rareReadEntropyBoundVariableTendsto
