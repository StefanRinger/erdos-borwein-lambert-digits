/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaddingStateMask

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:graph (Lemma E.9), exact-state expansion with any numerical full-padding cut. -/
noncomputable def maskedWordBoolean {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (Q : Finset ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (p : Fin R → Fin J → ℕ) (eligible : ℕ → ℕ → Prop) (L K : ℝ)
    (mask : ℕ → (data.Q → Bool) → Prop)
    (x : BooleanCube (Fintype.card (ActualWordInput data s R m))) : ℝ :=
  let S := fun r => activeState (fun i => x (actualWordQIndex data s R m r i))
  if (∀ r, (S r).card ≤ ⌊400 * Real.log L⌋₊) ∧
      (prohibitedWordKeepCircuit data.pairs h s (actualWordBadIndex data s R m)).eval x = true
    then maskedWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step p mask S
      (fun k => x (actualWordPIndex data s R m k))
    else 0

/-- Paper: as:graph (Lemma E.9), the state cut stays in the numerical coefficient table. -/
theorem maskedWordBoolean_factor {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (Q : Finset ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (p : Fin R → Fin J → ℕ) (eligible : ℕ → ℕ → Prop) (L K : ℝ)
    (mask : ℕ → (data.Q → Bool) → Prop)
    (x : BooleanCube (Fintype.card (ActualWordInput data s R m))) :
    maskedWordBoolean data s Q e step p eligible L K mask x =
      if wordPaddingMask e mask step
        (fun r => activeState (fun i => x (actualWordQIndex data s R m r i)))
      then actualWordBoolean data s Q e step p eligible L K x else 0 := by
  unfold maskedWordBoolean maskedWordCoefficient actualWordBoolean
  dsimp only
  split_ifs <;> rfl

/-- Paper: as:graph (Lemma E.9), the enlarged Boolean expansion is exactly the signed integer word. -/
theorem maskedWordBoolean_integer {h J M R m : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ retainedPrimeDivisors data.Q) (e : Fin m ≃ data.Q)
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (eligible : ℕ → ℕ → Prop) (L K : ℝ) (mask : ℕ → (data.Q → Bool) → Prop)
    (hL : 1 ≤ L) (n : ℤ)
    (hR : 0 < R) (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    maskedWordBoolean data s Q e step (fun i j => (w j i).val) eligible L K mask
      (actualWordIntegerBits data s e step label n) =
    scalarWalkProduct h
      (maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex data.Q)
        (fun d => centeredTuple d.primeFactors) L K (paddingMaskExtra data.Q L mask)
        h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z))
      n (List.ofFn step) := by
  dsimp only
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let x := actualWordIntegerBits data s e step label n
  have hS (r : Fin (R + 1)) :
      activeState (fun i => x (actualWordQIndex data s R m r i)) =
        paddingActiveState data.Q e (wordVertexSite h step n r) := by
    unfold paddingActiveState
    congr 1
    funext i
    exact actualWordQIndex_eval data s e step label n r i
  change maskedWordBoolean data s Q e step (fun i j => (w j i).val) eligible L K mask x = _
  rw [maskedWordBoolean_factor]
  have hold := actualWordBoolean_integer data s Q hQ e w forward padding hprime hdisjoint
    label hlabel eligible L K hL n hR hclosed
  change actualWordBoolean data s Q e step (fun i j => (w j i).val) eligible L K x = _ at hold
  rw [hold]
  unfold paddingMaskExtra
  rw [scalarWalkProduct_extraMask]
  have hm : wordPaddingMask e mask step
      (fun r => activeState (fun i => x (actualWordQIndex data s R m r i))) ↔
      ∀ i : Fin R,
        mask (step i).tuple (fun p => decide ((p.val : ℤ) ∣ wordVertexSite h step n i.castSucc)) ∧
        mask (step i).tuple (fun p => decide ((p.val : ℤ) ∣ wordVertexSite h step n i.succ)) := by
    simp only [wordPaddingMask, hS, paddingBitsOfState_active]
  rw [hm]
  split_ifs <;> rfl

#print axioms maskedWordBoolean_factor
#print axioms maskedWordBoolean_integer

end LambertDigits.Correlation.Construction
