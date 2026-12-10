import LambertDigits.Profiles.Adaptive.PositiveFlatTail
import LambertDigits.Profiles.Adaptive.PositiveUniformEntropy

/-! # The uniform scalar flat entropy bound on the actual finite sample

The two numerical moments remain explicit inputs to this finite adapter.
They will be supplied by the adaptive AP-reading theorems. Neither the
remainder nor the correction is assumed independent of a counter.
-/

noncomputable section
open Filter Real Finset
open scoped Classical Topology BigOperators
universe u

namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages

/-- Paper: prop:positive (Proposition F.32), the two finite event
conventions are identical on the same weighted source.
-/
theorem eventMassEqSampleEvent {ι : Type*} (S : Sample ι) (E : ι → Prop) :
    PositiveEntropy.eventMass S E = sampleEvent S E := by
  simp only [PositiveEntropy.eventMass,sampleEvent,Sample.mean,mul_ite,mul_one,mul_zero,
    ← sum_filter]

/-- Paper: prop:positive (Proposition F.32), the actual finite
second-moment Markov inequality, without a probabilistic independence input.
-/
theorem sampleSquareTail {ι : Type*} (S : Sample ι) (r : ι → ℕ)
    {R M : ℝ} (hR : 0 < R) (hM : S.mean (fun i => (r i : ℝ)^2) ≤ M) :
    sampleEvent S (fun i => R < (r i : ℝ)) ≤ M/R^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
  calc
    _ = S.mean (fun i => (if R < (r i : ℝ) then 1 else 0)*R^2) := by
      simpa only [sampleEvent,mul_comm] using
        (S.mean_const_mul (R^2) (fun i => if R < (r i : ℝ) then 1 else 0)).symm
    _ ≤ S.mean (fun i => (r i : ℝ)^2) := by
      apply S.mean_mono
      intro i _
      split_ifs with h
      · simp only [one_mul]
        nlinarith
      · simp only [zero_mul]
        exact sq_nonneg _
    _ ≤ M := hM

namespace Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the true bad-event
probability from the two actual source moments and the counter tail.
-/
theorem flatBadEventBound {ι : Type*} (S : Sample ι) (z r : ι → ℕ)
    (s : ℕ → ℝ) (Y C : ℝ) (hC : 0 ≤ C) (hnu : 1 ≤ nu Y)
    (hnuLam : nu Y ≤ lambda Y)
    (hrest : S.mean (fun i => (r i : ℝ)^2) ≤ C*nu Y^2)
    (htail : sampleEvent S (fun i => flatCountRadius Y < |(z i : ℝ)-poissonMean s Y|) ≤
      4/lambda Y^4+2/nu Y^4) :
    sampleEvent S (fun i => ¬(r i ≤ flatRestBound Y ∧
      |(z i : ℝ)-poissonMean s Y| ≤ flatCountRadius Y)) ≤ (C+6)/nu Y^2 := by
  have hnu0 : 0 < nu Y := by linarith
  have hlam0 : 0 < lambda Y := hnu0.trans_le hnuLam
  have hR := (flatRestBoundBounds hnu).1
  have hRpos : (0 : ℝ) < flatRestBound Y := (pow_pos hnu0 3).trans_le hR
  have hmarkov := sampleSquareTail S r hRpos hrest
  have htailR : sampleEvent S (fun i => flatRestBound Y < r i) ≤ C/nu Y^4 := by
    have hevent : sampleEvent S (fun i => (flatRestBound Y : ℝ) < (r i : ℝ)) =
        sampleEvent S (fun i => flatRestBound Y < r i) := by
      congr 1
      funext i
      exact propext (Nat.cast_lt (α := ℝ))
    rw [hevent] at hmarkov
    apply hmarkov.trans
    calc
      _ ≤ C*nu Y^2/(nu Y^3)^2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (pow_pos hnu0 3))
          (pow_le_pow_left₀ (by positivity) hR 2)
      _ = C/nu Y^4 := by field_simp [hnu0.ne'] <;> ring
  have hbad : sampleEvent S (fun i => ¬(r i ≤ flatRestBound Y ∧
      |(z i : ℝ)-poissonMean s Y| ≤ flatCountRadius Y)) ≤
      sampleEvent S (fun i => flatRestBound Y < r i)+
        sampleEvent S (fun i => flatCountRadius Y < |(z i : ℝ)-poissonMean s Y|) := by
    have hsub := sampleEventMono S
      (fun i => ¬(r i ≤ flatRestBound Y ∧ |(z i : ℝ)-poissonMean s Y| ≤ flatCountRadius Y))
      (fun i => flatRestBound Y < r i ∨ flatCountRadius Y < |(z i : ℝ)-poissonMean s Y|) (by
      intro i _ hi
      push_neg at hi
      by_cases hr : r i ≤ flatRestBound Y
      · exact Or.inr (hi hr)
      · exact Or.inl (lt_of_not_ge hr))
    exact hsub.trans (sampleEventOr S _ _)
  have herror : 4/lambda Y^4 ≤ 4/nu Y^4 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hnu0 4)
      (pow_le_pow_left₀ hnu0.le hnuLam 4)
  have hrate : (C+6)/nu Y^4 ≤ (C+6)/nu Y^2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hnu0 2)
      (by nlinarith [sq_nonneg (nu Y^2-1),one_le_pow₀ (n := 2) hnu])
  calc
    _ ≤ C/nu Y^4+(4/lambda Y^4+2/nu Y^4) :=
      hbad.trans (add_le_add htailR htail)
    _ ≤ C/nu Y^4+(4/nu Y^4+2/nu Y^4) := by linarith
    _ = (C+6)/nu Y^4 := by ring
    _ ≤ _ := hrate

/-- Paper: prop:positive (Proposition F.32), a single entropy
threshold works for every finite source and every changing coordinate once
its two arithmetic moments and the proved counter events are supplied.
-/
theorem flatEntropyUniformlySmall
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      ∀ (ι : Type u) (S : Sample ι) (z r : ι → ℕ),
      S.mean (fun i => (r i : ℝ)^2) ≤ C*nu Y^2 →
      S.mean (fun i => ((z i+r i : ℕ) : ℝ)+(z i : ℝ)) ≤ A*lambda Y →
      sampleEvent S (fun i => flatCountRadius Y < |(z i : ℝ)-poissonMean s Y|) ≤
        4/lambda Y^4+2/nu Y^4 →
      sampleEvent S (fun i => r i ≤ flatRestBound Y ∧
        |(z i : ℝ)-poissonMean s Y| ≤ flatCountRadius Y ∧
          positiveCorrection ψ (z i+r i) (z i) ≠ 0) ≤ flatChangeRate c Y →
      S.H (fun i => positiveCorrection ψ (z i+r i) (z i)) < ε := by
  obtain ⟨sign,_hsign,hbinary⟩ := flatSignedBinaryCorrectionEventually hK hs
  filter_upwards [hbinary,
    PositiveEntropy.correctionEntropyUniformlySmall nu (flatChangeRate c) A (C+6) hA
      nu_tendsto (flatChangeRateTendsto c) hε,
    lambda_tendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1]
      with Y hbinary hcost hlam hnu
  intro hflat ι S z r hrest hmean htail hchange
  let E := fun i => ¬(r i ≤ flatRestBound Y ∧
    |(z i : ℝ)-poissonMean s Y| ≤ flatCountRadius Y)
  let Δ := fun i => positiveCorrection ψ (z i+r i) (z i)
  let X := fun i => ((z i+r i : ℕ) : ℤ)
  let Z := fun i => (z i : ℤ)
  have hnuLam : nu Y ≤ lambda Y := by
    change log (lambda Y) ≤ lambda Y
    exact log_le_self (by linarith)
  have hp := flatBadEventBound S z r s Y C hC hnu hnuLam hrest htail
  have hpMass : PositiveEntropy.eventMass S E ≤ (C+6)/nu Y^2 := by
    rwa [eventMassEqSampleEvent]
  have hqMass : PositiveEntropy.eventMass S (fun i => ¬ E i ∧ Δ i ≠ 0) ≤ flatChangeRate c Y := by
    rw [eventMassEqSampleEvent]
    convert hchange using 1
    congr 1
    funext i
    simp only [E,Δ,not_not,and_assoc]
  have hX : S.mean (fun i => |(X i : ℝ)|) ≤ A*lambda Y := by
    have hpoint : ∀ i ∈ S.s, |(X i : ℝ)| ≤ ((z i+r i : ℕ) : ℝ)+(z i : ℝ) := by
      intro i _
      dsimp only [X]
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (z i+r i))]
      linarith [Nat.cast_nonneg (α := ℝ) (z i)]
    exact (S.mean_mono hpoint).trans hmean
  have hZ : S.mean (fun i => |(Z i : ℝ)|) ≤ A*lambda Y := by
    have hpoint : ∀ i ∈ S.s, |(Z i : ℝ)| ≤ ((z i+r i : ℕ) : ℝ)+(z i : ℝ) := by
      intro i _
      dsimp only [Z]
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (z i))]
      linarith [Nat.cast_nonneg (α := ℝ) (z i+r i)]
    exact (S.mean_mono hpoint).trans hmean
  have hbound := PositiveEntropy.flatCorrectionEntropyBound S E Δ X Z sign
    (by
      intro i _ hi
      have hgood : r i ≤ flatRestBound Y ∧
          |(z i : ℝ)-poissonMean s Y| ≤ flatCountRadius Y := by
        simpa only [E,not_not] using hi
      exact hbinary hflat (z i) (r i) hgood.2 hgood.1)
    (by
      intro i _ j _ hX hZ
      dsimp only [X] at hX
      dsimp only [Z] at hZ
      have hx : z j+r j = z i+r i := by exact_mod_cast hX
      have hz : z j = z i := by exact_mod_cast hZ
      change ψ (z j+r j)-ψ (z j) = ψ (z i+r i)-ψ (z i)
      rw [hx,hz]) hX hZ
  have hMA : A*lambda Y ≤ A*exp (nu Y) := by
    have he : exp (nu Y) = lambda Y := exp_log (by linarith)
    rw [he]
  have hsmall := hcost (PositiveEntropy.eventMass S E)
    (PositiveEntropy.eventMass S (fun i => ¬ E i ∧ Δ i ≠ 0)) (A*lambda Y)
    (PositiveEntropy.eventMassNonneg S E) hpMass
    (PositiveEntropy.eventMassNonneg S _) hqMass (by positivity) hMA
  exact hbound.trans_lt hsmall

end Adaptive
end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatBadEventBound
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatEntropyUniformlySmall
