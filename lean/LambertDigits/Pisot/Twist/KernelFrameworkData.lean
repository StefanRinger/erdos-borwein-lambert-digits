import LambertDigits.Pisot.Twist.KernelNames
import LambertDigits.Pisot.Transfer.AdditiveFrameworkData

/-! # The actual framework data of the periodic twist -/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false

def twistFrameworkScale {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (J : ℕ) (hJ : 0 < J) (Y : ℝ) : FrameworkScale (CubeTheta (pisotDegree β) J) where
  D := activeD f Y
  ell := activeEll f Y
  p := activeMassNat f C c hbound Y
  source := activeSourceNat f C c Y
  Z := activeZNat f C c hbound Y
  zStar := activeZStarNat f C c Y
  W := twistWNat k₀ hk f C c Y
  restAlphabet := twistRestAlphabet k₀ hk f c Y
  modelName := twistModelName hβ χ k₀ hk f C c J hJ Y
  eta := activeEtaNat f C hC c β Y
  gain := activeGainNat f C hC c Y

def twistFramework {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (J : ℕ) (hJ : 0 < J) : FrameworkData (CubeTheta (pisotDegree β) J) where
  a := cubeFrameSymbols (companionMatrix (minpoly ℤ β)) J hJ
    (powerPoint β (betaSeries β (fun n => χ (n : ℤ) *
      LambertDigits.Averages.stronglyAdditiveCompanion f n)))
  K := activeAlphabetK hβ J hJ
  alphabet := cubeFrameAlphabet (companionMatrix (minpoly ℤ β)) J hJ
  scale := twistFrameworkScale hβ χ k₀ hk f C hC c hbound J hJ
  h := Real.logb 2 β
  error := fun Y => 4 / activeMass f Y ^ (4 : ℕ)
  gainError := fun Y => 1 - activeGainRate f C hC β Y

theorem twist_framework_alphabet_names {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ)
    (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (J : ℕ) (hJ : 0 < J) :
    ∀ r θ m, name ((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).a θ) r m ∈
      (twistFramework hβ χ k₀ hk f C hC c hbound J hJ).alphabet r θ := by
  intro r θ m
  exact cubeFrameSymbols_word_mem_alphabet _ _ _ _ θ r m

theorem twist_framework_model_alphabet {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ)
    (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (J : ℕ) (hJ : 0 < J) (Y : ℝ) :
    ∀ θ s w z d,
      ((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).modelName θ s w z d ∈
        (twistFramework hβ χ k₀ hk f C hC c hbound J hJ).alphabet (activeEll f Y) θ :=
  fun θ s w z d => twist_model_name_alphabet hβ χ k₀ hk f C c J hJ Y θ s w z d

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.twist_framework_alphabet_names
#print axioms LambertDigits.Pisot.Twist.twist_framework_model_alphabet
