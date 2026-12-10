import LambertDigits.Additive.ColoredPhaseRestorationLists

/-! # Exact phase restoration on the actual arithmetic good event -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal inner void proportion, normalized by the unchanged phase count. -/
def arithmeticPhaseInnerMean (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) : ℝ :=
  (∑ dx ∈ phaseCells ds x₀ ell a g b,
    if arithmeticInnerVoid w (coverIndex dx.1 n) L dx.2 then (1 : ℝ) else 0) /
      (phaseCellCount ds x₀ ell g : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full true-source empty proportion is exactly the actual inner void mean. -/
theorem fullArithmeticPhaseVoidMean (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g)
    (hcover : ∀ d ∈ ds, ∀ j ∈ Icc 1 L, sourceShift d a j ∈ T) :
    emptyProportion (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True)) =
      arithmeticPhaseInnerMean w ds x₀ ell L a n g b := by
  unfold emptyProportion arithmeticPhaseInnerMean
  congr 1
  simp only [emptyCells,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have he (c : Fin (phaseCellCount ds x₀ ell g)) :=
    fullArithmeticPhaseVoidIff w ds T x₀ ell L hg hx hphase a n b hcover c
  simp only [emptyCells,mem_filter,mem_univ,true_and] at he
  simp_rw [he]
  calc
    _ = ∑ dx : {dx // dx ∈ phaseCells ds x₀ ell a g b},
        if arithmeticInnerVoid w (coverIndex dx.val.1 n) L dx.val.2 then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (phaseCellCode ds x₀ ell hg hx hphase a b).symm _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort (phaseCells ds x₀ ell a g b)
      (fun dx : ℕ × ℕ => if arithmeticInnerVoid w (coverIndex dx.1 n) L dx.2 then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The initial-class phase cells are the actual source phase cells whenever the
common modulus fixes each ceiling residue modulo the phase modulus. -/
theorem phaseCellsAtSource (ds : Finset ℕ) (x₀ ell Q n a g : ℕ) (b : Fin g)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hgQ : ∀ d ∈ ds, g ∣ Q/d) (hna : Nat.ModEq Q n a) :
    phaseCells ds x₀ ell n g b = phaseCells ds x₀ ell a g b := by
  ext dx
  rcases dx with ⟨d,x⟩
  rw [memPhaseCells,memPhaseCells]
  by_cases hd : d ∈ ds
  · have hc := (LambertDigits.Binary.FiniteEncoding.ceiling_source_modEq
      (hpos d hd) (hdQ d hd) hna 0).of_dvd (hgQ d hd)
    simp only [Nat.add_zero] at hc
    rw [show (coverIndex d n+x)%g = (coverIndex d a+x)%g from hc.add_right x]
  · simp only [hd,false_and]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original class phase normalization equals the literal phase at the
actual arithmetic source, without changing its inner sources. -/
theorem arithmeticPhaseInnerMeanAtSource (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L Q n a g : ℕ) (b : Fin g)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hgQ : ∀ d ∈ ds, g ∣ Q/d) (hna : Nat.ModEq Q n a) :
    arithmeticPhaseInnerMean w ds x₀ ell L a n g b =
      arithmeticPhaseInnerMean w ds x₀ ell L n n g b := by
  unfold arithmeticPhaseInnerMean
  rw [phaseCellsAtSource ds x₀ ell Q n a g b hpos hdQ hgQ hna]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The precise weighted prime decomposition identifies every true source
list with its genuine coupled model list on the literal local good event. -/
theorem arithmeticPhaseTargetsEqModel {w : ℕ → ℕ} (hw : additive w)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) (read : ℕ → Prop)
    (z : Offset T × Fin (C+1) → ℕ) (t : Offset T)
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hna : Nat.ModEq Q n a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : coloredArithmeticGood w C cap Q cutoff upper n t.val)
    (hmodel : weightedPrimeCounts w T primes n t = collapseColors C T z t) :
    arithmeticPhaseTargets w ds x₀ ell L a n g b read t.val =
      coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read (n,z) t := by
  have himage : ((shiftIncidences ds L a t.val).image fun dj =>
      (dj.1,dj.2+w (coverIndex dj.1 n+dj.2))) =
      ((shiftIncidences ds L a t.val).image fun dj =>
      (dj.1,dj.2+(collapseColors C T z t+cappedWeightedPrimeRest w C cap upper n t.val)+
        coloredSmallShift w Q a dj.1 t.val)) := by
    apply image_congr
    intro dj hdj
    have hj := mem_filter.mp hdj
    have hinc := mem_product.mp hj.1
    have hv := coloredSourceDecomposition hw C cap Q cutoff n a dj.1 dj.2 upper T primes t
      hQ (hpos dj.1 hinc.1) (mem_Icc.mp hinc.2).1 (hdQ dj.1 hinc.1) hna hj.2 honly
      hgood.1 hgood.2.1 hupper hwindow hgood.2.2
    dsimp only
    congr 1
    rw [hv,hmodel]
    unfold coloredSmallShift coloredSmallPart
    omega
  unfold arithmeticPhaseTargets coloredModelPhaseTargets coloredPhaseTargets rawTargetList
  by_cases hr : read t.val
  · simp only [if_pos hr]
    rw [himage]
    ext dx
    simp only [mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩
    · intro h
      exact ⟨h.1.1,h.2⟩
  · simp only [if_neg hr,filter_empty]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The complete actual phase path at the one genuine coloured coupled sample. -/
def coloredModelPhasePath (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C+1) → ℕ)) (i : Fin T.card) :
    Finset (Fin (phaseCellCount ds x₀ ell g)) :=
  encodePhaseCells ds x₀ ell hg hx hphase a b
    (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz (coloredOffsetEquiv T i))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The whole model phase path equals the original arithmetic path off the
common arithmetic exception and the one full-vector coupling error. -/
theorem coloredModelPhasePathEqArithmetic {w : ℕ → ℕ} (hw : additive w)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C+1) → ℕ))
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : ∀ t : Offset T, coloredArithmeticGood w C cap Q cutoff upper nz.1 t.val)
    (hmodel : weightedPrimeCounts w T primes nz.1 = collapseColors C T nz.2) :
    coloredModelPhasePath w C cap upper ds T x₀ ell L Q hg hx hphase a b read nz =
      arithmeticPhasePath w ds T x₀ ell L hg hx hphase a nz.1 b read := by
  funext i
  unfold coloredModelPhasePath arithmeticPhasePath
  rw [arithmeticPhaseTargetsEqModel hw C cap Q cutoff upper ds T primes x₀ ell L a nz.1 g b
    read nz.2 (coloredOffsetEquiv T i) hQ hpos hdQ hna honly hupper hwindow
    (hgood _) (congrFun hmodel _)]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The field's void proportion is exactly the original class mean of its true
coupled phase paths, with no independent-rest replacement. -/
theorem coloredPhaseFieldVoidMean (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds T primes : Finset ℕ) (hC : ∀ p ∈ primes, w p ≤ C)
    (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop) :
    (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).empty =
      (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
        emptyProportion (coloredModelPhasePath w C cap upper ds T x₀ ell L Q hg hx hphase a.val b (read a) nz)) := by
  rw [ReadField.empty_eq_weighted,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [coloredPhaseFieldInitialWeight,one_div]
  congr 1
  change (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).expectation a emptyProportion = _
  exact coloredPhaseFieldExpectation w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read a emptyProportion

end LambertDigits.Additive
