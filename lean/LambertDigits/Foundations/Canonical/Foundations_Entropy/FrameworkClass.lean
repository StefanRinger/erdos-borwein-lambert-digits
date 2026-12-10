import LambertDigits.Foundations.Canonical.Foundations_Entropy.FiniteEntropy

/-!
# The reference gain on a residue class

This connection uses only the unconditional local atom bound at a fixed
remainder value. Replacing the model counts by the arithmetic counts then
costs at most a binary error indicator plus the error proportion times
the logarithm of the common product alphabet.
-/

open Finset Real Filter
open scoped Classical Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Foundations.Entropy

/-- Conditional masses do not depend on which decision procedure represents
an event. This normalizes finite-function equality and classical equality. -/
private theorem tsum_ite_eq_eventMass {Ω : Type*} (p : Ω → ℝ)
    (E : Ω → Prop) [DecidablePred E] :
    (∑' ω, if E ω then p ω else 0) =
      LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass p {ω | E ω} := by
  unfold LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass
  apply tsum_congr
  intro ω
  by_cases h : E ω <;> simp [Set.indicator_apply, h]

/-- Common alphabet of all rows at a fixed scale. -/
def jointNamesAlphabet {Θ : Type*} (S : FrameworkScale Θ)
    (C : Finset (Fin S.ell → ℕ)) :
    Finset (↥(dilations S.D) → Fin S.ell → ℕ) :=
  Fintype.piFinset (fun _ => C)

/-- Exact product size; it may grow with the scale. -/
theorem joint_names_alphabet_card {Θ : Type*} (S : FrameworkScale Θ)
    (C : Finset (Fin S.ell → ℕ)) :
    (jointNamesAlphabet S C).card = C.card ^ S.M := by
  simp [jointNamesAlphabet, Fintype.card_piFinset, FrameworkScale.M]

/-- Lemma directly for a single residue class of the framework.
-/
theorem framework_class_cross_entropy {Θ : Type*} (S : FrameworkScale Θ)
    (θ : Θ) (s : Fin (frameworkModulus S.D)) (C : Finset (Fin S.ell → ℕ))
    (hp : ∀ ω, 0 ≤ S.p s ω) (hs : HasSum (S.p s) 1)
    (hW : ∀ ω, S.W s ω ∈ S.restAlphabet)
    (hA : ∀ w z d, S.modelName θ s w z d ∈ C)
    (hg : ∀ w e, 0 ≤ S.gain s w e)
    (hatom : ∀ w c e,
      (∑' ω, if S.modelName θ s w (S.zStar s ω) = c ∧
        S.eta s w (S.zStar s ω) = e then S.p s ω else 0) ≤
      (∑' ω, if S.eta s w (S.zStar s ω) = e then S.p s ω else 0) *
        (2 : ℝ) ^ (-S.gain s w e)) :
    Summable (fun ω => S.p s ω * S.gain s (S.W s ω)
      (S.eta s (S.W s ω) (S.zStar s ω))) ∧
      (∑' ω, S.p s ω * S.gain s (S.W s ω)
        (S.eta s (S.W s ω) (S.zStar s ω))) -
        discreteEntropyBit (S.p s) (S.W s) ≤
        discreteEntropyBit (S.p s)
          (fun ω => S.modelName θ s (S.W s ω) (S.zStar s ω)) := by
  apply cross_entropy_framework hp hs (S.W s)
    (fun w ω => S.modelName θ s w (S.zStar s ω))
    (fun w ω => S.eta s w (S.zStar s ω))
    (jointNamesAlphabet S C) S.restAlphabet hW
  · intro w _ ω
    exact Fintype.mem_piFinset.mpr (fun d => hA w (S.zStar s ω) d)
  · exact fun w _ e => hg w e
  · intro w _ c e
    convert hatom w c e using 1
    all_goals
      first
      | rfl
      | apply tsum_congr; intro ω; split_ifs <;> rfl
      | congr 1; apply tsum_congr; intro ω; split_ifs <;> rfl

/-- The replacement Z*→Z on the entire common alphabet, without any
independence assumption on the remainder W. -/
theorem framework_class_coupling {Θ : Type*} (S : FrameworkScale Θ)
    (θ : Θ) (s : Fin (frameworkModulus S.D)) (C : Finset (Fin S.ell → ℕ))
    (K : ℕ) (hcard : C.card ≤ K)
    (hp : ∀ ω, 0 ≤ S.p s ω) (hs : HasSum (S.p s) 1)
    (hA : ∀ w z d, S.modelName θ s w z d ∈ C)
    {δ : ℝ} (hkopplung :
      (∑' ω, if S.Z s ω ≠ S.zStar s ω then S.p s ω else 0) ≤ δ) :
    |discreteEntropyBit (S.p s)
        (fun ω => S.modelName θ s (S.W s ω) (S.zStar s ω)) -
      discreteEntropyBit (S.p s)
        (fun ω => S.modelName θ s (S.W s ω) (S.Z s ω))| ≤
      1 + δ * (S.M : ℝ) * logb 2 K := by
  let X := fun ω => S.modelName θ s (S.W s ω) (S.zStar s ω)
  let Y := fun ω => S.modelName θ s (S.W s ω) (S.Z s ω)
  let E := jointNamesAlphabet S C
  have hX : ∀ ω, X ω ∈ E := fun ω =>
    Fintype.mem_piFinset.mpr (fun d => hA _ _ d)
  have hY : ∀ ω, Y ω ∈ E := fun ω =>
    Fintype.mem_piFinset.mpr (fun d => hA _ _ d)
  have hsubset : {ω | X ω ≠ Y ω} ⊆ {ω | S.Z s ω ≠ S.zStar s ω} := by
    intro ω hne heq
    apply hne
    dsimp only [X, Y]
    rw [heq]
  have hδ : (∑' ω, if X ω ≠ Y ω then S.p s ω else 0) ≤ δ := by
    have h := LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass_mono hp hs.summable hsubset
    simp only [LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass,
      Set.indicator_apply, Set.mem_setOf_eq] at h
    exact h.trans hkopplung
  have hδ0 : 0 ≤ δ := by
    apply le_trans _ hkopplung
    apply tsum_nonneg
    intro ω
    split_ifs
    · exact hp ω
    · exact le_refl 0
  have hEpos : 0 < E.card := Finset.card_pos.mpr ⟨X 0, hX 0⟩
  have hEcard : E.card ≤ K ^ S.M := by
    rw [joint_names_alphabet_card]
    exact Nat.pow_le_pow_left hcard S.M
  have hlog : logb 2 E.card ≤ (S.M : ℝ) * logb 2 K := by
    calc
      logb 2 E.card ≤ logb 2 ((K : ℝ) ^ S.M) := by
        unfold logb
        exact div_le_div_of_nonneg_right
          (log_le_log (by exact_mod_cast hEpos) (by exact_mod_cast hEcard))
          (log_pos one_lt_two).le
      _ = (S.M : ℝ) * logb 2 K := by
        rw [logb, log_pow, logb]
        ring
  have h := discrete_entropy_bit_coupling hp hs X Y E hX hY (δ := δ) (by
    convert hδ using 1
    all_goals
      first
      | rfl
      | apply tsum_congr; intro ω; split_ifs <;> rfl)
  apply h.trans
  have hb := mul_le_mul_of_nonneg_left hlog hδ0
  nlinarith

/-- The exact classwise form of equation (frame:class), including the
subsequent coupling loss on the arithmetic words. -/
theorem framework_class_entropy {Θ : Type*} (S : FrameworkScale Θ)
    (θ : Θ) (s : Fin (frameworkModulus S.D)) (C : Finset (Fin S.ell → ℕ))
    (K : ℕ) (hcard : C.card ≤ K)
    (hp : ∀ ω, 0 ≤ S.p s ω) (hs : HasSum (S.p s) 1)
    (hW : ∀ ω, S.W s ω ∈ S.restAlphabet)
    (hA : ∀ w z d, S.modelName θ s w z d ∈ C)
    (hg : ∀ w e, 0 ≤ S.gain s w e)
    (hatom : ∀ w c e,
      (∑' ω, if S.modelName θ s w (S.zStar s ω) = c ∧
        S.eta s w (S.zStar s ω) = e then S.p s ω else 0) ≤
      (∑' ω, if S.eta s w (S.zStar s ω) = e then S.p s ω else 0) *
        (2 : ℝ) ^ (-S.gain s w e))
    {δ : ℝ} (hkopplung :
      (∑' ω, if S.Z s ω ≠ S.zStar s ω then S.p s ω else 0) ≤ δ) :
    (∑' ω, S.p s ω * S.gain s (S.W s ω)
        (S.eta s (S.W s ω) (S.zStar s ω))) -
      discreteEntropyBit (S.p s) (S.W s) -
      (1 + δ * (S.M : ℝ) * logb 2 K) ≤
      discreteEntropyBit (S.p s)
        (fun ω => S.modelName θ s (S.W s ω) (S.Z s ω)) := by
  have hgain := (framework_class_cross_entropy S θ s C hp hs hW hA hg hatom).2
  have hcoupled := framework_class_coupling S θ s C K hcard hp hs hA hkopplung
  have hdiff := le_abs_self
    (discreteEntropyBit (S.p s)
      (fun ω => S.modelName θ s (S.W s ω) (S.zStar s ω)) -
      discreteEntropyBit (S.p s)
      (fun ω => S.modelName θ s (S.W s ω) (S.Z s ω)))
  linarith

#print axioms framework_class_cross_entropy
#print axioms framework_class_coupling
#print axioms framework_class_entropy

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.framework_class_cross_entropy
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.framework_class_coupling
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.framework_class_entropy
