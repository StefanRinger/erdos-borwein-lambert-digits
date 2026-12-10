import LambertDigits.Pairs.Arithmetic.TameMinusExcess
import LambertDigits.Pairs.Arithmetic.BigOmegaCounts
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceJointSources

/-! # Complete tame-minus fibers and the literal Omega counter -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
This is the complete positive-source fiber of the integer minus map;
negative small heights are not replaced by natural subtraction. -/
def additiveMinusCount (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.card {n : ℕ // 0 < n ∧ additiveMinusHeight f n = (m : ℤ)}

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the actual
physical height of the tame pure data at a positive source. -/
theorem tamePurePhysicalHeight (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    {n : ℕ} (hn : 0 < n) :
    LambertDigits.NumberFields.Galois.PartiallyActiveField.physicalHeight (tamePureData f hf C hC1 hC) 1 n =
      additiveMinusHeight f n := by
  have he := tamePureExponent f hf C hC1 hC (n := n) (Nat.ne_of_gt hn)
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveField.physicalHeight,Nat.cast_one,one_mul,
    he,additiveMinusHeight]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the only
nonzero unit mark has precisely the complete original minus fiber. -/
theorem tamePureAllCount (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    (R : ℕ) (hR : 1 ≤ R) (γ : Fin ((2^1)^R)) (hγ : γ.val = 1) (m : ℕ) :
    LambertDigits.NumberFields.Galois.PartiallyActiveUWindowTransfer.allCount (tamePureData f hf C hC1 hC) 1 R m γ =
      additiveMinusCount f m := by
  have hpow : 1 < (2 : ℕ)^R := one_lt_pow₀ (by norm_num) (by omega)
  have hmod : (1 : ℤ) % (((2^1)^R : ℕ) : ℤ) = 1 := by
    apply Int.emod_eq_of_lt (by norm_num)
    simpa only [pow_one] using (show (1 : ℤ)<((2^R : ℕ):ℤ) by exact_mod_cast hpow)
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro n
  constructor
  · rintro ⟨hn,_,hh,_⟩
    exact ⟨hn,(tamePurePhysicalHeight f hf C hC1 hC hn) ▸ hh⟩
  · rintro ⟨hn,hh⟩
    refine ⟨hn,?_,?_,?_⟩
    · simp only [tamePureUnit]; norm_num
    · simpa only [tamePurePhysicalHeight f hf C hC1 hC hn] using hh
    · simp only [tamePureUnit,hmod,hγ,Nat.cast_one]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), every other
mark of the tame pure model has identically zero actual counts. -/
theorem tamePureAllCountZero (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    (R : ℕ) (hR : 1 ≤ R) (γ : Fin ((2^1)^R)) (hγ : γ.val ≠ 1) (z : ℤ) :
    LambertDigits.NumberFields.Galois.PartiallyActiveUWindowTransfer.allCount (tamePureData f hf C hC1 hC) 1 R z γ = 0 := by
  have hpow : 1 < (2 : ℕ)^R := one_lt_pow₀ (by norm_num) (by omega)
  have hmod : (1 : ℤ) % (((2^1)^R : ℕ) : ℤ) = 1 := by
    apply Int.emod_eq_of_lt (by norm_num)
    simpa only [pow_one] using (show (1 : ℤ)<((2^R : ℕ):ℤ) by exact_mod_cast hpow)
  have hn : (1 : ℤ) ≠ (γ.val : ℤ) := by exact_mod_cast Ne.symm hγ
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveUWindowTransfer.allCount
  have hempty : IsEmpty {q : ℕ // 0 < q ∧
      (tamePureData f hf C hC1 hC).unitMark q ≠ 0 ∧
      LambertDigits.NumberFields.Galois.PartiallyActiveField.physicalHeight (tamePureData f hf C hC1 hC) 1 q = z ∧
      (tamePureData f hf C hC1 hC).unitMark q % (((2^1)^R : ℕ) : ℤ) = (γ.val : ℤ)} := by
    refine ⟨fun q => hn ?_⟩
    simpa only [tamePureUnit,hmod] using q.property.2.2.2
  exact @Nat.card_of_isEmpty _ hempty

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the explicit
Omega-minus Finset counter equals the full positive-source fiber. -/
theorem bigOmegaMinusCountEq :
    bigOmegaMinusCount = additiveMinusCount ArithmeticFunction.cardFactors := by
  funext m
  let T := (Icc 1 (2*m)).filter fun n => n-ArithmeticFunction.cardFactors n=m
  have hs (n : ℕ) : n ∈ T ↔
      0 < n ∧ additiveMinusHeight ArithmeticFunction.cardFactors n = (m : ℤ) := by
    simp only [T,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hn,_⟩,heq⟩
      refine ⟨by omega,?_⟩
      rw [← bigOmegaMinusCast,heq]
    · rintro ⟨hn,heq⟩
      have heqN : n-ArithmeticFunction.cardFactors n=m := by
        apply Int.ofNat_inj.mp
        simpa only [bigOmegaMinusCast] using heq
      have hb := bigOmegaTwoMulLE n
      exact ⟨⟨by omega,by omega⟩,heqN⟩
  change T.card=Nat.card {n:ℕ // 0<n ∧ additiveMinusHeight ArithmeticFunction.cardFactors n=(m:ℤ)}
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hs)

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tamePureAllCount
#print axioms LambertDigits.Pairs.Arithmetic.bigOmegaMinusCountEq
