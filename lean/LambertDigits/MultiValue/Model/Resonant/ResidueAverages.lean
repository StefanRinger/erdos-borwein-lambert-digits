import LambertDigits.MultiValue.Model.Resonant.ModelTests
import LambertDigits.MultiValue.Model.Resonant.ResidueModel
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ResidueClasses

/-! # The actual finite comparisons for the divergence class -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.MultiValue.Model.Resonant
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant LambertDigits.Normality.Divergence

namespace ZeroWindow

/-- support-sensitive average of the genuine weighted law.
-/
def hitProbability {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s j : ℕ) : ℝ :=
  supportedFiniteHitKernel (range (r * (f.primeWindow d).card + 1))
    (d.weightedAtom (f.primeWindow d)) t 1 (f.width t) (r * f.Δ)
    (fun b => d.residueUnit f.w b ≠ 0) (d.residueGamma f.w)
    (d.residueHeight f.w) j (s + j)

/-- support-sensitive average of the genuine weighted law.
-/
def tailExpectation {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s j : ℕ) : ℝ :=
  supportedFiniteTailKernel (range (r * (f.primeWindow d).card + 1))
    (d.weightedAtom (f.primeWindow d)) (c : ℝ) t 1 (f.width t) (r * f.Δ)
    (fun b => d.residueUnit f.w b ≠ 0) (d.residueGamma f.w)
    (d.residueHeight f.w) j (s + j)

/-- support-sensitive average of the genuine weighted law.
-/
def Upsilon {c r : ℕ} (f : ZeroWindow) (d : Data c r) (t s : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 f.S, f.hitProbability d t s j

/-- support-sensitive average of the genuine weighted law.
-/
def Phi {c r : ℕ} (f : ZeroWindow) (d : Data c r) (t s : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 f.S, f.tailExpectation d t s j

/-- support-sensitive average of the genuine weighted law.
-/
def meanBound {c r : ℕ} (f : ZeroWindow) (d : Data c r) (t : ℕ) : ℝ :=
  truncatedSupportDensity d.model f.w * ((f.L + f.L₀ : ℕ) + (r : ℝ) / t * f.Δ) +
    d.residueHeightMeanBound / t + 1

/-- support-sensitive average of the genuine weighted law.
-/
def goodResidues {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t k : ℕ) (δ heightCut : ℝ) : Finset ℕ :=
  (range (supportModulus f.w)).filter (fun s =>
    f.Upsilon d t s ≤ (k : ℝ) / 10 ∧
    f.Phi d t s ≤ 5 / δ ∧
    ∀ j ∈ Ioc 0 f.S, (d.residueHeight f.w (s + j) : ℝ) ≤ heightCut)

/-- support-sensitive average of the genuine weighted law.
-/
lemma hitProbability_nonneg {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s j : ℕ) : 0 ≤ f.hitProbability d t s j := by
  unfold hitProbability supportedFiniteHitKernel
  split_ifs
  · apply finiteHitKernel_nonneg
    intro k hk
    exact d.weightedAtom_nonneg _ (f.primeWindow_prime d) k
  · rfl

/-- support-sensitive average of the genuine weighted law.
-/
lemma tailExpectation_nonneg {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s j : ℕ) : 0 ≤ f.tailExpectation d t s j := by
  unfold tailExpectation supportedFiniteTailKernel finiteTailKernel
  split_ifs
  · apply sum_nonneg
    intro k hk
    exact mul_nonneg (positiveTailWeight_nonneg _ _ _ _ (Nat.cast_nonneg c))
      (d.weightedAtom_nonneg _ (f.primeWindow_prime d) k)
  · rfl

/-- support-sensitive average of the genuine weighted law.
-/
lemma Upsilon_nonneg {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s : ℕ) : 0 ≤ f.Upsilon d t s :=
  sum_nonneg (fun j _ => f.hitProbability_nonneg d t s j)

/-- support-sensitive average of the genuine weighted law.
-/
lemma Phi_nonneg {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s : ℕ) : 0 ≤ f.Phi d t s :=
  sum_nonneg (fun j _ => f.tailExpectation_nonneg d t s j)

/-- support-sensitive average of the genuine weighted law.
-/
lemma modelHit_le_hitProbability {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s j : ℕ) : f.modelHit d t s j ≤ f.hitProbability d t s j :=
  f.modelHit_le_finiteHitKernel d t s j

/-- support-sensitive average of the genuine weighted law.
-/
lemma modelTail_le_tailExpectation {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s j : ℕ) : f.modelTail d t s j ≤ f.tailExpectation d t s j :=
  f.modelTail_le_finiteTailKernel d t s j

/-- support-sensitive average of the genuine weighted law.
-/
theorem mean_Upsilon_le {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (hc : 2 ≤ c) (t : ℕ) (ht : 0 < t) (hS : ∀ p ∈ d.S₀, p ≤ f.w) :
    (1 / (supportModulus f.w : ℝ)) *
      (∑ s ∈ range (supportModulus f.w), f.Upsilon d t s) ≤
        f.meanBound d t := by
  exact d.mean_residueHitKernel_le hS
    (range (r * (f.primeWindow d).card + 1)) (Ioc 0 f.S) (d.weightedAtom (f.primeWindow d))
    t (f.L + f.L₀) f.Δ
    (fun k _ => d.weightedAtom_nonneg _ (f.primeWindow_prime d) k)
    (d.weightedAtom_sum_range _ (f.primeWindow_prime d)).le ht

/-- support-sensitive average of the genuine weighted law.
-/
theorem mean_Phi_le_one {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (hc : 2 ≤ c) (t : ℕ) (ht : 0 < t) (hS : ∀ p ∈ d.S₀, p ≤ f.w) :
    (1 / (supportModulus f.w : ℝ)) *
      (∑ s ∈ range (supportModulus f.w), f.Phi d t s) ≤ 1 := by
  exact d.mean_residueTailKernel_le_one hS
    (range (r * (f.primeWindow d).card + 1)) (Ioc 0 f.S) (d.weightedAtom (f.primeWindow d))
    t (f.L + f.L₀) f.Δ
    (fun k _ => d.weightedAtom_nonneg _ (f.primeWindow_prime d) k)
    (d.weightedAtom_sum_range _ (f.primeWindow_prime d)).le ht

/-- support-sensitive average of the genuine weighted law.
-/
theorem hitProbability_le_atom {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s j : ℕ) (hr : 0 < r) (atom : ℝ) (hatom : 0 ≤ atom)
    (hlaw : ∀ κ ∈ range (r * (f.primeWindow d).card + 1),
      d.weightedAtom (f.primeWindow d) κ ≤ atom) :
    f.hitProbability d t s j ≤
      ((f.width t + d.residueHeight f.w (s + j) + r * f.Δ : ℕ) : ℝ) * atom := by
  simpa only [one_mul, hitProbability] using supportedFiniteHitKernel_range_le_atom (r * (f.primeWindow d).card) t 1 (f.width t) (r * f.Δ)
    (d.weightedAtom (f.primeWindow d)) (fun b => d.residueUnit f.w b ≠ 0)
    (d.residueGamma f.w) (d.residueHeight f.w) j (s + j) (by decide) atom hatom hlaw

/-- support-sensitive average of the genuine weighted law.
-/
theorem modelHit_le_on_goodResidues {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t k s j : ℕ) (δ heightCut atom : ℝ) (hr : 0 < r) (hatom : 0 ≤ atom)
    (hlaw : ∀ κ ∈ range (r * (f.primeWindow d).card + 1),
      d.weightedAtom (f.primeWindow d) κ ≤ atom)
    (hs : s ∈ f.goodResidues d t k δ heightCut) (hj : j ∈ Ioc 0 f.S) :
    f.modelHit d t s j ≤
      ((f.width t : ℝ) + heightCut + r * f.Δ) * atom := by
  have hs' := hs
  simp only [goodResidues, mem_filter] at hs'
  have hh := hs'.2.2.2 j hj
  apply (f.modelHit_le_hitProbability d t s j).trans
  apply (f.hitProbability_le_atom d t s j hr atom hatom hlaw).trans
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) hatom

end ZeroWindow

#check @ZeroWindow.hitProbability
#print axioms ZeroWindow.hitProbability
#check @ZeroWindow.tailExpectation
#print axioms ZeroWindow.tailExpectation
#check @ZeroWindow.Upsilon
#print axioms ZeroWindow.Upsilon
#check @ZeroWindow.Phi
#print axioms ZeroWindow.Phi
#check @ZeroWindow.meanBound
#print axioms ZeroWindow.meanBound
#check @ZeroWindow.goodResidues
#print axioms ZeroWindow.goodResidues
#check @ZeroWindow.hitProbability_nonneg
#print axioms ZeroWindow.hitProbability_nonneg
#check @ZeroWindow.tailExpectation_nonneg
#print axioms ZeroWindow.tailExpectation_nonneg
#check @ZeroWindow.Upsilon_nonneg
#print axioms ZeroWindow.Upsilon_nonneg
#check @ZeroWindow.Phi_nonneg
#print axioms ZeroWindow.Phi_nonneg
#check @ZeroWindow.modelHit_le_hitProbability
#print axioms ZeroWindow.modelHit_le_hitProbability
#check @ZeroWindow.modelTail_le_tailExpectation
#print axioms ZeroWindow.modelTail_le_tailExpectation
#check @ZeroWindow.mean_Upsilon_le
#print axioms ZeroWindow.mean_Upsilon_le
#check @ZeroWindow.mean_Phi_le_one
#print axioms ZeroWindow.mean_Phi_le_one
#check @ZeroWindow.hitProbability_le_atom
#print axioms ZeroWindow.hitProbability_le_atom
#check @ZeroWindow.modelHit_le_on_goodResidues
#print axioms ZeroWindow.modelHit_le_on_goodResidues

end LambertDigits.MultiValue.Model.Resonant
