import LambertDigits.Foundations.Canonical.Foundations_Entropy

/-!
# Reusable entropy adapters for an actual coupled source

Equality on the mass support, lossless renaming and finite original
sources preserve the observed laws. These statements assume neither
normality nor independence.
-/

noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology BigOperators

namespace LambertDigits.Examples.Poisson
open LambertDigits.Foundations.Entropy

/-- Observations equal on the nonzero support have exactly the same law. -/
theorem image_mass_congr_support {Ω α : Type*} (p : Ω → ℝ) (X Y : Ω → α)
    (h : ∀ ω, p ω ≠ 0 → X ω = Y ω) : imageMass p X = imageMass p Y := by
  funext a
  apply tsum_congr
  intro ω
  by_cases hp : p ω = 0
  · simp [hp]
  · rw [h ω hp]

theorem conditional_entropy_bit_congr_support {Ω α β : Type*}
    (p : Ω → ℝ) (X X' : Ω → α) (Y Y' : Ω → β)
    (hX : ∀ ω, p ω ≠ 0 → X ω = X' ω)
    (hY : ∀ ω, p ω ≠ 0 → Y ω = Y' ω) :
    conditionalEntropyBit p X Y = conditionalEntropyBit p X' Y' := by
  have hpair := image_mass_congr_support p (fun ω => (X ω,Y ω))
    (fun ω => (X' ω,Y' ω)) (fun ω hω => Prod.ext (hX ω hω) (hY ω hω))
  have hy := image_mass_congr_support p Y Y' hY
  simp only [conditionalEntropyBit, discreteEntropyBit, hpair, hy]

/-- A bijective relabeling of the observed alphabet preserves bit entropy. -/
theorem discrete_entropy_bit_equiv {Ω α β : Type*} (p : Ω → ℝ)
    (X : Ω → α) (e : α ≃ β) :
    discreteEntropyBit p (fun ω => e (X ω)) = discreteEntropyBit p X := by
  have hb (b : β) : imageMass p (fun ω => e (X ω)) b = imageMass p X (e.symm b) := by
    apply tsum_congr
    intro ω
    rw [e.apply_eq_iff_eq_symm_apply]
  unfold discreteEntropyBit
  simp_rw [hb]
  exact congrArg (fun x : ℝ => x / log 2)
    (e.symm.tsum_eq (fun a => -(imageMass p X a) * log (imageMass p X a)))

theorem conditional_entropy_bit_equiv {Ω α β α' β' : Type*}
    (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (e : α ≃ α') (f : β ≃ β') :
    conditionalEntropyBit p (fun ω => e (X ω)) (fun ω => f (Y ω)) =
      conditionalEntropyBit p X Y := by
  unfold conditionalEntropyBit
  change discreteEntropyBit p (fun ω => (Equiv.prodCongr e f) (X ω,Y ω)) -
    discreteEntropyBit p (fun ω => f (Y ω)) = _
  rw [discrete_entropy_bit_equiv, discrete_entropy_bit_equiv]

/-- The same rows, enumerated by a finite ordinal instead of the dilation subtype. -/
def rowsEquiv {A B C : Type*} (e : A ≃ B) : (A → C) ≃ (B → C) where
  toFun x b := x (e.symm b)
  invFun y a := y (e a)
  left_inv x := by funext a; simp
  right_inv y := by funext b; simp

/-- A finite original source law extracted from any actual coupling. -/
def finiteSourcesSample {Ω : Type*} (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (q : Ω → ℕ) (T : Finset ℕ)
    (hT : ∀ n, n ∉ T → imageMass p q n = 0) : LambertDigits.Averages.Sample ℕ where
  s := T
  w := imageMass p q
  w_nonneg := fun n _ => image_mass_nonneg hp q n
  sum_w := by
    have hall : HasSum (imageMass p q) 1 := by
      simpa only [image_mass_eq_weighted_pushforward] using
        LambertDigits.Digits.Foundation.EntropyTransfer.hasSum_weightedPushforward hs q
    calc
      (∑ n ∈ T, imageMass p q n) = ∑' n, imageMass p q n :=
        (tsum_eq_sum (fun n hn => hT n hn)).symm
      _ = 1 := hall.tsum_eq

theorem finite_sources_sample_law {Ω : Type*} (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (q : Ω → ℕ) (T : Finset ℕ)
    (hT : ∀ n, n ∉ T → imageMass p q n = 0) :
    imageMass p q = samplesMass (finiteSourcesSample p hp hs q T hT) := by
  funext n
  by_cases hn : n ∈ T
  · simp [samplesMass, finiteSourcesSample, hn]
  · simp [samplesMass, finiteSourcesSample, hn, hT n hn]

theorem sample_conditional_entropy_nonneg {ι α β : Type*}
    (S : LambertDigits.Averages.Sample ι) (X : ι → α) (Y : ι → β) :
    0 ≤ conditionalEntropyBit (samplesMass S) X Y := by
  simp only [conditionalEntropyBit, discrete_entropy_bit_sample]
  have h := S.H_le_of_determined Y (fun i => (X i,Y i))
    (fun _ _ _ _ h => congrArg Prod.snd h)
  linarith

#print axioms image_mass_congr_support
#print axioms conditional_entropy_bit_congr_support
#print axioms discrete_entropy_bit_equiv
#print axioms conditional_entropy_bit_equiv
#print axioms finite_sources_sample_law
#print axioms sample_conditional_entropy_nonneg

end LambertDigits.Examples.Poisson
