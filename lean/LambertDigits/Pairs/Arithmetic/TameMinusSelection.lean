import LambertDigits.Pairs.Arithmetic.TameMinusJointCounts
import LambertDigits.Pairs.Arithmetic.CountingWindowDefinitions

/-! # The exact unmarked coordinates in a genuine marked source window -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical NNReal
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the positive
half of the physical window in its sole nonzero unit class. -/
def tameMinusSelection (H : ℕ) : Fin H ↪ Fin ((2*(1*H))*((2^1)^1)) where
  toFun j := finProdFinEquiv (⟨H+j.val,by have := j.isLt; omega⟩,⟨1,by decide⟩)
  inj' := by
    intro j k hjk
    have hh := congrArg (fun i => (finProdFinEquiv.symm i).1.val) hjk
    simp only [Equiv.symm_apply_apply] at hh
    apply Fin.ext
    omega

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the selected
physical position is exactly the target m+j+1 of the original minus map. -/
theorem tameMinusSelectedCount (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    (H m : ℕ) (j : Fin H) :
    centeredMarkedCounts (tamePureData f hf C hC1 hC) 1 1 H m (tameMinusSelection H j) =
      additiveMinusCount f (m+(j.val+1)) := by
  simp only [centeredMarkedCounts,tameMinusSelection,Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply,LambertDigits.NumberFields.Galois.CAPWindow.offset,Nat.cast_one,one_mul]
  have he : (m:ℤ)+((H+j.val:ℕ):ℤ)+1-(H:ℤ)=(m+(j.val+1):ℕ) := by omega
  have he' : (m:ℤ)+(((H+j.val:ℕ):ℤ)+1-(H:ℤ))=(m+(j.val+1):ℕ) := by omega
  rw [he']
  exact tamePureAllCount f hf C hC1 hC 1 le_rfl ⟨1,by decide⟩ rfl _

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), each selected
original tame-minus coordinate has precisely Poisson intensity one. -/
theorem tameMinusSelectedRate (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    (H ψ : ℕ) (j : Fin H) :
    centeredMarkedRates (tamePureData f hf C hC1 hC) 1 1 H ψ (tameMinusSelection H j) = 1 := by
  apply Subtype.ext
  simp only [centeredMarkedRates,tameMinusSelection,Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply,LambertDigits.NumberFields.Galois.PartiallyActiveData.phaseIndex,Nat.cast_one,
    Int.emod_one,Int.toNat_zero,tamePureClassDensity f hf C hC1 hC 1 le_rfl 1,
    ite_true,div_one,mul_one]
  norm_num

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tameMinusSelectedCount
#print axioms LambertDigits.Pairs.Arithmetic.tameMinusSelectedRate
