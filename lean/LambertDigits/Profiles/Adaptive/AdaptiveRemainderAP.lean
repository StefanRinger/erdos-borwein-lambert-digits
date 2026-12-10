import LambertDigits.Profiles.Adaptive.AdaptiveRemainderAPScales

/-! # The complete uniform actual AP remainder moment for the corresponding statement
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.Remainder
open LambertDigits.Arithmetic.Model.PaperParameter (nu_tendsto)
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the genuine remainder mean is at most 24nu in every original AP and at every offset t≤N.
-/
theorem remainderAPMeanEventually {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∃ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      ∀ a : Fin (frameworkModulus (dilation s Y)), ∀ t : ℕ, (t : ℝ) ≤ sampleScale s Y →
        (naturalAPSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a
          (framework_modulus_pos _) hN).mean
          (fun n => (remainderCount (dilation s Y) (primeWindow s Y) (n+t) : ℝ)) ≤ 24*nu Y := by
  have herr := (frameModulusDivSqrtTendsto hK hs).const_mul (4 : ℝ)
  simp only [mul_zero] at herr
  filter_upwards [readScaleEventually hK hs, omittedMassEventually hK hs,
    herr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    nu_tendsto.eventually_ge_atTop 1] with Y hN hmass he hnu
  refine ⟨hN, ?_⟩
  intro a t ht
  have hcount := progressionRemainderMeanTriple (framework_modulus_pos _) hN a
    (primeWindow s Y) t ht
    (fun p hp hpD => (primeCoprimeFrameModulus hp hpD).symm)
  have he' : 4*(frameworkModulus (dilation s Y) : ℝ)/sqrt (sampleScale s Y) ≤ 1 := by
    simpa only [mul_div_assoc] using he
  linarith

/-- Paper: prop:positive (Proposition F.32), the same uniform bound on the literal integer AP sample, with no change of source.
-/
theorem remainderProgressionMeanEventually {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∃ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      ∀ a : Fin (frameworkModulus (dilation s Y)), ∀ t : ℕ, (t : ℝ) ≤ sampleScale s Y →
        (progressionSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val
          (framework_modulus_pos _) hN).mean
          (fun n => (remainderCount (dilation s Y) (primeWindow s Y) (n.toNat+t) : ℝ)) ≤
            24*nu Y := by
  filter_upwards [remainderAPMeanEventually hK hs] with Y h
  obtain ⟨hN, hbound⟩ := h
  refine ⟨hN, ?_⟩
  intro a t ht
  have he := naturalAPMeanEqProgression (framework_modulus_pos _) hN a
    (fun n => (remainderCount (dilation s Y) (primeWindow s Y) (n+t) : ℝ))
  exact he.symm.trans_le (hbound a t ht)

/-- Paper: prop:positive (Proposition F.32), even residue-dependent original offsets retain the same genuine moment under the common AP mixture.
-/
theorem remainderMixtureMeanEventually {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∃ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      ∀ t : Fin (frameworkModulus (dilation s Y)) → ℕ,
        (∀ a, (t a : ℝ) ≤ sampleScale s Y) →
        (readSample s Y hN).mean
          (fun an => (remainderCount (dilation s Y) (primeWindow s Y) (an.2.toNat+t an.1) : ℝ)) ≤
            24*nu Y := by
  filter_upwards [remainderProgressionMeanEventually hK hs] with Y h
  obtain ⟨hN, hbound⟩ := h
  refine ⟨hN, ?_⟩
  intro t ht
  exact PositiveSource.progressionMixtureMeanBound (framework_modulus_pos _) hN _ _
    (fun a => hbound a (t a) (ht a))

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.remainderAPMeanEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.remainderProgressionMeanEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.remainderMixtureMeanEventually
