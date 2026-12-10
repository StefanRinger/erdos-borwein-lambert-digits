import LambertDigits.Pisot.Transfer.AdditiveNames
import LambertDigits.Pisot.Transfer.ActiveRecord
import LambertDigits.Pisot.Transfer.FrameworkAlphabet
import LambertDigits.Pisot.Transfer.ActiveFrameworkScales

/-! # The entropy frame data for the additive Pisot theorem -/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

def activeAlphabetK {β : ℝ} (hβ : IsPisot β) (J : ℕ) (hJ : 0 < J) : ℕ → ℕ :=
  Classical.choose (pisot_frame_alphabet hβ J hJ)

theorem active_alphabet_k_spec {β : ℝ} (hβ : IsPisot β) (J : ℕ) (hJ : 0 < J) :
    (∀ r, 1 ≤ activeAlphabetK hβ J hJ r) ∧
      (∀ r θ, (cubeFrameAlphabet (companionMatrix (minpoly ℤ β)) J hJ r θ).card ≤
        activeAlphabetK hβ J hJ r) ∧
      Tendsto (fun r : ℕ => Real.logb 2 (activeAlphabetK hβ J hJ r : ℝ) / (r : ℝ))
        atTop (𝓝 (Real.logb 2 β)) :=
  Classical.choose_spec (pisot_frame_alphabet hβ J hJ)

def additiveFrameworkScale {β : ℝ} (hβ : IsPisot β) (f : ℕ → ℤ)
    (C : ℝ) (hC : 1 ≤ C) (c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (J : ℕ) (hJ : 0 < J) (Y : ℝ) : FrameworkScale (CubeTheta (pisotDegree β) J) where
  D := activeD f Y
  ell := activeEll f Y
  p := activeMassNat f C c hbound Y
  source := activeSourceNat f C c Y
  Z := activeZNat f C c hbound Y
  zStar := activeZStarNat f C c Y
  W := activeWNat f C c Y
  restAlphabet := activeRemainderAlphabet f c Y
  modelName := activeModelName hβ f C c J hJ Y
  eta := activeEtaNat f C hC c β Y
  gain := activeGainNat f C hC c Y

def additiveFramework {β : ℝ} (hβ : IsPisot β) (f : ℕ → ℤ)
    (C : ℝ) (hC : 1 ≤ C) (c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (J : ℕ) (hJ : 0 < J) : FrameworkData (CubeTheta (pisotDegree β) J) where
  a := cubeFrameSymbols (companionMatrix (minpoly ℤ β)) J hJ
    (powerPoint β (betaSeries β (LambertDigits.Averages.stronglyAdditiveCompanion f)))
  K := activeAlphabetK hβ J hJ
  alphabet := cubeFrameAlphabet (companionMatrix (minpoly ℤ β)) J hJ
  scale := additiveFrameworkScale hβ f C hC c hbound J hJ
  h := Real.logb 2 β
  error := fun Y => 4 / activeMass f Y ^ (4 : ℕ)
  gainError := fun Y => 1 - activeGainRate f C hC β Y

theorem additive_framework_alphabet_names {β : ℝ} (hβ : IsPisot β) (f : ℕ → ℤ)
    (C : ℝ) (hC : 1 ≤ C) (c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (J : ℕ) (hJ : 0 < J) :
    ∀ r θ m, name ((additiveFramework hβ f C hC c hbound J hJ).a θ) r m ∈
      (additiveFramework hβ f C hC c hbound J hJ).alphabet r θ := by
  intro r θ m
  exact cubeFrameSymbols_word_mem_alphabet _ _ _ _ θ r m

theorem additive_framework_model_alphabet {β : ℝ} (hβ : IsPisot β) (f : ℕ → ℤ)
    (C : ℝ) (hC : 1 ≤ C) (c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (J : ℕ) (hJ : 0 < J) (Y : ℝ) :
    ∀ θ s w z d, ((additiveFramework hβ f C hC c hbound J hJ).scale Y).modelName θ s w z d ∈
      (additiveFramework hβ f C hC c hbound J hJ).alphabet (activeEll f Y) θ :=
  fun θ s w z d => active_model_name_alphabet hβ f C c J hJ Y θ s w z d

theorem additive_framework_remainder_small {β : ℝ} (hβ : IsPisot β) {f : ℕ → ℤ}
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J) :
    Tendsto (fun Y => ((additiveFramework hβ f C hC c hbound J hJ).scale Y).meanRemainderEntropy /
      ((((additiveFramework hβ f C hC c hbound J hJ).scale Y).M : ℝ) * activeEll f Y))
      atTop (𝓝 0) :=
  active_mean_remainder_entropy_tendsto (by linarith : 0 ≤ C) hc hbound hdiv

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.additive_framework_alphabet_names
#print axioms LambertDigits.Pisot.Transfer.additive_framework_remainder_small
