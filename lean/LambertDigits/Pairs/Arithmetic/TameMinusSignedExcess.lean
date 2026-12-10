import LambertDigits.Pairs.Arithmetic.TameMinusExcess
import LambertDigits.Pairs.Arithmetic.SignedMeanInput

/-! # The literal signed mean for the original tame-minus source pairs -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the original
tame-minus mean excess with the positive part omitted. -/
def tameMinusSignedExcess (f : ℕ → ℕ) (Y : ℝ) : ℝ :=
  (∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.words Y (1/2),
    (additiveMinusCollision f ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ)*Y/d)-1/2)) /
      LambertDigits.Arithmetic.Model.PaperArray.M Y (1/2)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the actual
marked signed excess agrees exactly with that of the original minus map. -/
theorem tamePureSignedExcess (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    (R : ℕ) (hR : 1 ≤ R) :
    signedPaperExcess (tamePureData f hf C hC1 hC) 1 R = tameMinusSignedExcess f := by
  funext Y
  unfold signedPaperExcess tameMinusSignedExcess
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single 1]
  · rw [tamePureCollision f hf C hC1 hC R hR,
      tamePureCollisionConstant f hf C hC1 hC R hR 1,if_pos rfl]
  · intro γ hmem hγ
    rw [tamePureCollisionZero f hf C hC1 hC R hR hγ,
      tamePureCollisionConstant f hf C hC1 hC R hR γ,if_neg hγ]
    simp
  · intro hnot
    have hpow : 1 < (2 : ℕ)^R := one_lt_pow₀ (by norm_num) (by omega)
    exact (hnot (by simpa [LambertDigits.NumberFields.Galois.PartiallyActiveData.unitClasses] using hpow)).elim

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tamePureSignedExcess
