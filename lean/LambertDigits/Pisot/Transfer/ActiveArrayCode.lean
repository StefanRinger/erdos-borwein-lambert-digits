import LambertDigits.Pisot.Geometry.CubeAlphabet
import LambertDigits.Foundations.Canonical.Foundations_Entropy.FiniteEntropy

/-!
# Lossless array encoding for the actual entropy frame

The source is unchanged. The existing entropy adapter for finite observations
transports the problem to the already checked sample theory; only the
injectivity of the symbol code is then used.
-/

noncomputable section
open LambertDigits.Foundations.Entropy
open scoped Classical

namespace LambertDigits.Pisot.Transfer

/-- The product-indexed typed array becomes the frame's curried natural array. -/
def cubeArrayCode {D : Type*} {ell q J : ℕ}
    (x : D × Fin ell → Fin q → Fin J) : D → Fin ell → ℕ :=
  fun d k => LambertDigits.Pisot.Geometry.cubeSymbolCode (x (d,k))

theorem cubeArrayCode_injective {D : Type*} {ell q J : ℕ} :
    Function.Injective (cubeArrayCode (D := D) (ell := ell) (q := q) (J := J)) := by
  intro x y hxy
  funext dk
  apply LambertDigits.Pisot.Geometry.cubeSymbolCode_injective
  exact congrFun (congrFun hxy dk.1) dk.2

/-- A direct application of the existing finite-observation transport. -/
theorem finite_observation_injective_entropy {Ω α β : Type*} [Fintype α]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → α) (g : α → β) (hg : Function.Injective g) :
    discreteEntropyBit p (fun ω => g (X ω)) = discreteEntropyBit p X := by
  let S := LambertDigits.Digits.Foundation.EntropyTransfer.finiteObservableSample p hp hs X
  have hX := observation_entropy hp hs X (fun x : α => x)
  have hgX := observation_entropy hp hs X g
  change discreteEntropyBit p X = S.H (fun x : α => x) / Real.log 2 at hX
  change discreteEntropyBit p (fun ω => g (X ω)) = S.H g / Real.log 2 at hgX
  rw [hgX, hX]
  congr 1
  apply le_antisymm
  · apply S.H_le_of_determined g (fun x : α => x)
    intro i _ j _ hij
    exact congrArg g hij
  · apply S.H_le_of_determined (fun x : α => x) g
    intro i _ j _ hij
    exact hg hij

theorem finite_observation_injective_conditional_entropy {Ω α β γ δ : Type*}
    [Fintype α] [Fintype β] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → α) (Y : Ω → β) (g : α → γ) (h : β → δ)
    (hg : Function.Injective g) (hh : Function.Injective h) :
    conditionalEntropyBit p (fun ω => g (X ω)) (fun ω => h (Y ω)) =
      conditionalEntropyBit p X Y := by
  have hpair : Function.Injective (fun z : α × β => (g z.1, h z.2)) := by
    intro z w heq
    exact Prod.ext (hg (congrArg Prod.fst heq)) (hh (congrArg Prod.snd heq))
  have hjoint := finite_observation_injective_entropy hp hs (fun ω => (X ω, Y ω))
    (fun z : α × β => (g z.1, h z.2)) hpair
  change discreteEntropyBit p (fun ω => (g (X ω), h (Y ω))) =
    discreteEntropyBit p (fun ω => (X ω, Y ω)) at hjoint
  unfold conditionalEntropyBit
  rw [hjoint, finite_observation_injective_entropy hp hs Y h hh]

theorem discrete_entropy_bit_cube_array_code {Ω D : Type*} [Fintype D]
    {ell q J : ℕ} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → D × Fin ell → Fin q → Fin J) :
    discreteEntropyBit p (fun ω => cubeArrayCode (X ω)) = discreteEntropyBit p X :=
  finite_observation_injective_entropy hp hs X cubeArrayCode cubeArrayCode_injective

/-- Both arrays are recoded simultaneously, preserving their dependence. -/
theorem conditional_entropy_bit_cube_array_code {Ω D : Type*} [Fintype D]
    {ell q J : ℕ} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X Y : Ω → D × Fin ell → Fin q → Fin J) :
    conditionalEntropyBit p (fun ω => cubeArrayCode (X ω)) (fun ω => cubeArrayCode (Y ω)) =
      conditionalEntropyBit p X Y :=
  finite_observation_injective_conditional_entropy hp hs X Y cubeArrayCode cubeArrayCode
    cubeArrayCode_injective cubeArrayCode_injective

#print axioms discrete_entropy_bit_cube_array_code
#print axioms conditional_entropy_bit_cube_array_code

end LambertDigits.Pisot.Transfer
