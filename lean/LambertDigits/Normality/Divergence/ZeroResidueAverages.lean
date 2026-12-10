import LambertDigits.Normality.Divergence.ZeroModelTests
import LambertDigits.Normality.Divergence.ZeroResidueModel
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ResidueClasses

/-! # The actual finite comparisons for the divergence class -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant

namespace ZeroWindow

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
def hitProbability {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) : ℝ :=
  supportedFiniteHitKernel (range ((f.primeWindow d).card + 1))
    (bernoulliAtom (f.primeWindow d)) t r (f.width t) f.Δ
    (fun b => d.residueUnit f.w b ≠ 0) (fun b => r * d.residueGamma f.w b)
    (d.residueHeight c f.w) j (s + j)

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
def tailExpectation {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) : ℝ :=
  supportedFiniteTailKernel (range ((f.primeWindow d).card + 1))
    (bernoulliAtom (f.primeWindow d)) (c : ℝ) t r (f.width t) f.Δ
    (fun b => d.residueUnit f.w b ≠ 0) (fun b => r * d.residueGamma f.w b)
    (d.residueHeight c f.w) j (s + j)

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
def Upsilon {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a) (c r t s : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 f.S, f.hitProbability d c r t s j

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
def Phi {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a) (c r t s : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 f.S, f.tailExpectation d c r t s j

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
def meanBound {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a) (c r t : ℕ) : ℝ :=
  truncatedSupportDensity d f.w * ((f.L + f.L₀ : ℕ) + (r : ℝ) / t * f.Δ) +
    d.residueHeightMeanBound c / t + 1

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
def goodResidues {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t k : ℕ) (δ heightCut : ℝ) : Finset ℕ :=
  (range (supportModulus f.w)).filter (fun s =>
    f.Upsilon d c r t s ≤ (k : ℝ) / 10 ∧
    f.Phi d c r t s ≤ 5 / δ ∧
    ∀ j ∈ Ioc 0 f.S, (d.residueHeight c f.w (s + j) : ℝ) ≤ heightCut)

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
lemma hitProbability_nonneg {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) : 0 ≤ f.hitProbability d c r t s j := by
  unfold hitProbability supportedFiniteHitKernel
  split_ifs
  · apply finiteHitKernel_nonneg
    intro k hk
    exact bernoulliAtom_nonneg _ (fun p hp => (f.primeWindow_prime d p hp).one_lt.le) k
  · rfl

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
lemma tailExpectation_nonneg {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) : 0 ≤ f.tailExpectation d c r t s j := by
  unfold tailExpectation supportedFiniteTailKernel finiteTailKernel
  split_ifs
  · apply sum_nonneg
    intro k hk
    exact mul_nonneg (positiveTailWeight_nonneg _ _ _ _ (Nat.cast_nonneg c))
      (bernoulliAtom_nonneg _ (fun p hp => (f.primeWindow_prime d p hp).one_lt.le) k)
  · rfl

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
lemma Upsilon_nonneg {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s : ℕ) : 0 ≤ f.Upsilon d c r t s :=
  sum_nonneg (fun j _ => f.hitProbability_nonneg d c r t s j)

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
lemma Phi_nonneg {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s : ℕ) : 0 ≤ f.Phi d c r t s :=
  sum_nonneg (fun j _ => f.tailExpectation_nonneg d c r t s j)

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
lemma modelHit_le_hitProbability {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) : f.modelHit d c r t s j ≤ f.hitProbability d c r t s j :=
  f.modelHit_le_finiteHitKernel d c r t s j

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
lemma modelTail_le_tailExpectation {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) : f.modelTail d c r t s j ≤ f.tailExpectation d c r t s j :=
  f.modelTail_le_finiteTailKernel d c r t s j

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
theorem mean_Upsilon_le {a c : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (hc : 2 ≤ c) (r t : ℕ) (ht : 0 < t) (hS : ∀ p ∈ d.S₀, p ≤ f.w) :
    (1 / (supportModulus f.w : ℝ)) *
      (∑ s ∈ range (supportModulus f.w), f.Upsilon d c r t s) ≤
        f.meanBound d c r t := by
  exact d.mean_residueHitKernel_le hc hS
    (range ((f.primeWindow d).card + 1)) (Ioc 0 f.S) (bernoulliAtom (f.primeWindow d))
    t r (f.L + f.L₀) f.Δ
    (fun k _ => bernoulliAtom_nonneg _ (fun p hp => (f.primeWindow_prime d p hp).one_lt.le) k)
    (bernoulliAtom_sum_range _).le ht

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
theorem mean_Phi_le_one {a c : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (hc : 2 ≤ c) (r t : ℕ) (ht : 0 < t) (hS : ∀ p ∈ d.S₀, p ≤ f.w) :
    (1 / (supportModulus f.w : ℝ)) *
      (∑ s ∈ range (supportModulus f.w), f.Phi d c r t s) ≤ 1 := by
  exact d.mean_residueTailKernel_le_one hc hS
    (range ((f.primeWindow d).card + 1)) (Ioc 0 f.S) (bernoulliAtom (f.primeWindow d))
    t r (f.L + f.L₀) f.Δ
    (fun k _ => bernoulliAtom_nonneg _ (fun p hp => (f.primeWindow_prime d p hp).one_lt.le) k)
    (bernoulliAtom_sum_range _).le ht

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
theorem hitProbability_le_atom {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) (hr : 0 < r) (atom : ℝ) (hatom : 0 ≤ atom)
    (hlaw : ∀ κ ∈ range ((f.primeWindow d).card + 1),
      bernoulliAtom (f.primeWindow d) κ ≤ atom) :
    f.hitProbability d c r t s j ≤
      ((f.width t + d.residueHeight c f.w (s + j) + r * f.Δ : ℕ) : ℝ) * atom :=
  supportedFiniteHitKernel_range_le_atom (f.primeWindow d).card t r (f.width t) f.Δ
    (bernoulliAtom (f.primeWindow d)) (fun b => d.residueUnit f.w b ≠ 0)
    (fun b => r * d.residueGamma f.w b) (d.residueHeight c f.w) j (s + j) hr atom hatom hlaw

/-- Paper: app:zero-blocks (Appendix F.4). Actual divergence-data comparison.
-/
theorem modelHit_le_on_goodResidues {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t k s j : ℕ) (δ heightCut atom : ℝ) (hr : 0 < r) (hatom : 0 ≤ atom)
    (hlaw : ∀ κ ∈ range ((f.primeWindow d).card + 1),
      bernoulliAtom (f.primeWindow d) κ ≤ atom)
    (hs : s ∈ f.goodResidues d c r t k δ heightCut) (hj : j ∈ Ioc 0 f.S) :
    f.modelHit d c r t s j ≤
      ((f.width t : ℝ) + heightCut + r * f.Δ) * atom := by
  have hs' := hs
  simp only [goodResidues, mem_filter] at hs'
  have hh := hs'.2.2.2 j hj
  apply (f.modelHit_le_hitProbability d c r t s j).trans
  apply (f.hitProbability_le_atom d c r t s j hr atom hatom hlaw).trans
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

end LambertDigits.Normality.Divergence
