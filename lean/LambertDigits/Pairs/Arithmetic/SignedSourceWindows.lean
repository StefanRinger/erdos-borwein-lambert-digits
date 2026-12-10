import LambertDigits.Pairs.Arithmetic.SignedModelWindows

/-! # Original joint source windows from the signed mean criterion -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits LambertDigits.NumberFields.Galois
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveField LambertDigits.NumberFields.Galois.PartiallyActiveUWindowTransfer
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), restoration of
all actual joint source windows under the genuine aggregate pair mean. -/
theorem actualSourceWindowsOfMeanLimit {r:ℕ} (hr:0<r) (C R:ℕ) (hR:0<R)
    (hC:(d.initialExponent:ℝ)+d.C≤C) (htC:2*t≤C)
    {l:Filter ℝ} (hl:l≤atTop) (hmean : Tendsto (fun Y => ∑ γ : Fin ((c ^ r) ^ R),
      d.collisionMean r R γ.val (1 / 2) Y) l
      (𝓝 (∑ γ : Fin ((c ^ r) ^ R), d.collisionConstant r R γ.val)))
    (F:∀ Y,ReadField (Fin (Q Y)) (cellCount r C Y (1/2)*((c^r)^R)) (k C Y))
    (hmodel:∀ᶠ Y in l,∃K:∀s:Fin (Q Y),ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      F Y=PartiallyActiveUField.field d r C R Y (1/2) (goodClass C Y) K)
    (W:ℕ) (hW:0<W) (theta:ℝ→Fin (W*((c^r)^R))→ℝ) :
    Tendsto (fun Y=>sourceError d r C R Y (1/2) W (theta Y)) l (𝓝 0) := by
  have hC':d.C≤(C:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) d.initialExponent]
  have hC1:1≤C := by have ht:=d.one_le_t; omega
  have hrest:=restorationError_tendsto d r C R hr hC hC1 (by norm_num : (0:ℝ)<1/2)
    le_rfl hl F hmodel W hW theta
  have hkernel:=finiteWindowsOfMeanLimit d hr C R hR hC' htC hl hmean F hmodel W hW theta
  apply squeeze_zero' (Eventually.of_forall (fun Y=>sourceError_nonneg d r C R Y (1/2) W _)) _
    (by simpa only [zero_add] using hrest.add hkernel)
  filter_upwards [hmodel] with Y hF
  obtain ⟨K,hK⟩:=hF
  apply sourceError_le d r C R Y (1/2) (F Y) _ W (theta Y)
  intro s
  rw [hK]
  rfl

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the original
source windows from the actual aggregate collision mean, with no coupling input. -/
theorem jointSourceWindowsOfMeanLimit {r:ℕ} (hr:0<r) (C R:ℕ) (hR:0<R)
    (hC:(d.initialExponent:ℝ)+d.C≤C) (htC:2*t≤C)
    {l:Filter ℝ} (hl:l≤atTop) (hmean : Tendsto (fun Y => ∑ γ : Fin ((c ^ r) ^ R),
      d.collisionMean r R γ.val (1 / 2) Y) l
      (𝓝 (∑ γ : Fin ((c ^ r) ^ R), d.collisionConstant r R γ.val)))
    (W:ℕ) (hW:0<W) (theta:ℝ→Fin (W*((c^r)^R))→ℝ) :
    Tendsto (fun Y=>sourceError d r C R Y (1/2) W (theta Y)) l (𝓝 0) :=
  actualSourceWindowsOfMeanLimit d hr C R hR hC htC hl hmean
    (fun Y=>PartiallyActiveUField.modelFamily d r C R Y (1/2))
    ((PartiallyActiveUField.modelFamily_eventually d r C R (1/2)).filter_mono hl) W hW theta

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the signed
original mean excess with limsup at most zero suffices on exactly the
chosen filter of real scales. No positive-excess conclusion is assumed. -/
theorem jointSourceWindowsOfSignedMeanUpper {r : ℕ} (hr : 0 < r)
    (C R : ℕ) (hR : 0 < R)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (htC : 2 * t ≤ C)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hupper : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) l ≤ 0)
    (W : ℕ) (hW : 0 < W) (theta : ℝ → Fin (W * ((c ^ r) ^ R)) → ℝ) :
    Tendsto (fun Y => sourceError d r C R Y (1 / 2) W (theta Y)) l (𝓝 0) :=
  jointSourceWindowsOfMeanLimit d hr C R hR hC htC hl
    (collisionSumTendstoOfSignedMeanUpper d r R hr hR hl hupper) W hW theta

#print axioms jointSourceWindowsOfSignedMeanUpper
end LambertDigits.Pairs.Arithmetic
