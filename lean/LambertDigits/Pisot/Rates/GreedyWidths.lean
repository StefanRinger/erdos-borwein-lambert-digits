import LambertDigits.Pisot.Rates.WidthSum
import LambertDigits.Rates.Pisot.DigitFiberCount

/-! # Exact widths over a fixed literal greedy word

These are real lifts of the original orbit. Integer signs preserve the
quotient, and both signs have the same coordinate width.
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Rates.Pisot
open scoped Classical

namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false

theorem remainder_difference_of_word_eq {β x : ℝ} (hβ : IsPisot β)
    (hx : x∈Set.Ico (0:ℝ) 1) (r n m : ℕ)
    (hw : greedyWord β x r n=greedyWord β x r m) :
    (betaMap β)^[n] x-(betaMap β)^[m] x=
      (β^r)⁻¹*((betaMap β)^[n+r] x-(betaMap β)^[m+r] x) := by
  have hb : 0<β := zero_lt_one.trans hβ.1
  have hn : (betaMap β)^[n] x∈greedyCylinder β r (greedyWord β x r n) := by
    refine ⟨betaMap_iterate_mem_Ico β hx n,?_⟩
    simpa only [greedyWord_iterate,Nat.zero_add]
  have hm : (betaMap β)^[m] x∈greedyCylinder β r (greedyWord β x r n) := by
    refine ⟨betaMap_iterate_mem_Ico β hx m,?_⟩
    simpa only [greedyWord_iterate,Nat.zero_add] using hw.symm
  have hfn := betaMap_iterate_eq_on_greedyCylinder hb r _ hn
  have hfm := betaMap_iterate_eq_on_greedyCylinder hb r _ hm
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  rw [show (betaMap β)^[n] ((betaMap β)^[r] x)=(betaMap β)^[r] ((betaMap β)^[n] x) by
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm]]
  rw [show (betaMap β)^[m] ((betaMap β)^[r] x)=(betaMap β)^[r] ((betaMap β)^[m] x) by
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm]]
  rw [hfn,hfm]
  field_simp
  ring

theorem remainder_difference_le_of_word_eq {β x : ℝ} (hβ : IsPisot β)
    (hx : x∈Set.Ico (0:ℝ) 1) (r n m : ℕ)
    (hw : greedyWord β x r n=greedyWord β x r m) :
    |(betaMap β)^[n] x-(betaMap β)^[m] x| ≤ (β^r)⁻¹ := by
  have hb : 0<β := zero_lt_one.trans hβ.1
  have hn := betaMap_iterate_mem_Ico β hx (n+r)
  have hm := betaMap_iterate_mem_Ico β hx (m+r)
  have hd : |(betaMap β)^[n+r] x-(betaMap β)^[m+r] x|≤1 := by
    apply abs_le.mpr
    constructor <;> linarith [hn.1,hn.2,hm.1,hm.2]
  rw [remainder_difference_of_word_eq hβ hx r n m hw,abs_mul,
    abs_inv,abs_of_pos (pow_pos hb r)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (pow_nonneg hb.le r))

theorem greedyOrbitLift_iterate_coordinate {β : ℝ} (hβ : IsPisot β)
    (x : ℝ) (n k : ℕ) (i : Fin (pisotDegree β)) :
    ((pisotRealEquiv hβ^k) (greedyOrbitLift hβ x n)) i=
      ((betaMap β)^[n] x)*β^(k+i.val)+
        ((pisotRealEquiv hβ^k) (greedyStablePast hβ x n)) i := by
  simp only [greedyOrbitLift,map_add,map_smul,pisotRealEquiv_powerVector,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,powerVector,pow_add]

theorem greedyOrbitLift_coordinate_width {β x : ℝ} (hβ : IsPisot β)
    (hx : x∈Set.Ico (0:ℝ) 1) (r n m k : ℕ) (i : Fin (pisotDegree β))
    (hw : greedyWord β x r n=greedyWord β x r m) :
    |realMatrixOrbit (companionMatrix (minpoly ℤ β)) (greedyOrbitLift hβ x n) k i-
      realMatrixOrbit (companionMatrix (minpoly ℤ β)) (greedyOrbitLift hβ x m) k i| ≤
      itineraryCoordinateWidth hβ r k i.val := by
  have hb : 0<β := zero_lt_one.trans hβ.1
  have hx' : x∈Set.Icc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  rw [realMatrixOrbit_eq_integerEquiv _ (pisot_companionMatrix_det_ne_zero hβ),
    realMatrixOrbit_eq_integerEquiv _ (pisot_companionMatrix_det_ne_zero hβ)]
  change |((pisotRealEquiv hβ^k) (greedyOrbitLift hβ x n)) i-
    ((pisotRealEquiv hβ^k) (greedyOrbitLift hβ x m)) i|≤_
  rw [greedyOrbitLift_iterate_coordinate,greedyOrbitLift_iterate_coordinate]
  have hn := greedyStablePast_iterate_coordinate_le hβ hx' n k i
  have hm := greedyStablePast_iterate_coordinate_le hβ hx' m k i
  have he :
      ((betaMap β)^[n] x)*β^(k+i.val)+((pisotRealEquiv hβ^k) (greedyStablePast hβ x n)) i-
      (((betaMap β)^[m] x)*β^(k+i.val)+((pisotRealEquiv hβ^k) (greedyStablePast hβ x m)) i)=
      ((betaMap β)^[n] x-(betaMap β)^[m] x)*β^(k+i.val)+
        (((pisotRealEquiv hβ^k) (greedyStablePast hβ x n)) i-
          ((pisotRealEquiv hβ^k) (greedyStablePast hβ x m)) i) := by ring
  rw [he]
  calc
    _ ≤ |((betaMap β)^[n] x-(betaMap β)^[m] x)*β^(k+i.val)|+
        |((pisotRealEquiv hβ^k) (greedyStablePast hβ x n)) i-
          ((pisotRealEquiv hβ^k) (greedyStablePast hβ x m)) i| := abs_add_le _ _
    _ ≤ (β^r)⁻¹*β^(k+i.val)+
        (|((pisotRealEquiv hβ^k) (greedyStablePast hβ x n)) i|+
          |((pisotRealEquiv hβ^k) (greedyStablePast hβ x m)) i|) := by
      apply add_le_add
      · rw [abs_mul,abs_of_pos (pow_pos hb _)]
        exact mul_le_mul_of_nonneg_right (remainder_difference_le_of_word_eq hβ hx r n m hw)
          (pow_nonneg hb.le _)
      · exact abs_sub _ _
    _ ≤ (β^r)⁻¹*β^(k+i.val)+
        ((pisotDegree β-1:ℕ)*β*conjugateRadius hβ^(k+i.val)/(1-conjugateRadius hβ)+
          (pisotDegree β-1:ℕ)*β*conjugateRadius hβ^(k+i.val)/(1-conjugateRadius hβ)) :=
      add_le_add le_rfl (add_le_add hn hm)
    _ = _ := by unfold itineraryCoordinateWidth; ring

theorem signed_greedyOrbitLift_coordinate_width {β x ε : ℝ} (hβ : IsPisot β)
    (hx : x∈Set.Ico (0:ℝ) 1) (hε : |ε|≤1) (r n m k : ℕ) (i : Fin (pisotDegree β))
    (hw : greedyWord β x r n=greedyWord β x r m) :
    |realMatrixOrbit (companionMatrix (minpoly ℤ β)) (ε • greedyOrbitLift hβ x n) k i-
      realMatrixOrbit (companionMatrix (minpoly ℤ β)) (ε • greedyOrbitLift hβ x m) k i| ≤
      itineraryCoordinateWidth hβ r k i.val := by
  simp only [realMatrixOrbit,map_smul,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul]
  exact (mul_le_mul hε (greedyOrbitLift_coordinate_width hβ hx r n m k i hw)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem torusQuotient_integer_smul {q : ℕ} (ε : ℤ) (z : Fin q→ℝ) :
    torusQuotient ((ε:ℝ) • z)=ε • torusQuotient z := by
  funext i
  change (((ε:ℝ)*z i : ℝ) : UnitAddCircle)=ε • (z i : UnitAddCircle)
  rw [← zsmul_eq_mul,AddCircle.coe_zsmul]

theorem signed_greedyOrbitLift_quotient {β x : ℝ} (hβ : IsPisot β)
    (hx : x∈Set.Icc (0:ℝ) 1) (ε : ℤ) (n : ℕ) :
    torusQuotient ((ε:ℝ) • greedyOrbitLift hβ x n)=
      torusPowerOrbit β ((ε:ℝ)*x) (pisotDegree β) n := by
  rw [torusQuotient_integer_smul,greedyOrbitLift_quotient hβ hx]
  funext i
  change ε • ((β^(n+i.val)*x : ℝ) : UnitAddCircle)=_
  rw [← AddCircle.coe_zsmul]
  change ((ε • (β^(n+i.val)*x) : ℝ) : UnitAddCircle)=
    ((β^(n+i.val)*((ε:ℝ)*x) : ℝ) : UnitAddCircle)
  congr 1
  rw [zsmul_eq_mul]
  ring

#print axioms remainder_difference_of_word_eq
#print axioms remainder_difference_le_of_word_eq
#print axioms greedyOrbitLift_iterate_coordinate
#print axioms greedyOrbitLift_coordinate_width
#print axioms signed_greedyOrbitLift_coordinate_width
#print axioms torusQuotient_integer_smul
#print axioms signed_greedyOrbitLift_quotient

end LambertDigits.Pisot.Rates
