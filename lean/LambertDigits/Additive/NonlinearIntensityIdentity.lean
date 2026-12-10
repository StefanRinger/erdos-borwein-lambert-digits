import LambertDigits.Additive.NonlinearFieldLaw

/-! # The actual nonlinear intensity in the original complete coupling -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the unchanged cell code preserves the total actual nonlinear incidence count. -/
theorem nonlinearModelPathTotal (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q a : ℕ) (read : ℕ → Prop)
    (nz : ℕ×(Offset T×Fin 2→ℕ)) :
    (∑c : Fin (ds.card*(ell-x₀)),ReadField.hits
      (nonlinearModelPath transform cap upper ds T x₀ ell L Q a read nz) c)=
      ∑t : Offset T,(nonlinearModelTargets transform cap upper ds T x₀ ell L Q a read nz t).card := by
  rw [ReadField.sum_hits_eq_sum_card]
  calc
    _ = ∑i : Fin T.card,(nonlinearModelTargets transform cap upper ds T x₀ ell L Q a read nz
        (coloredOffsetEquiv T i)).card := by
      apply sum_congr rfl
      intro i hi
      exact card_encode_list (nonlinearRawTargetsSubset _ _ _ _ _ _ _ _ _ _)
    _ = _ := Fintype.sum_equiv (coloredOffsetEquiv T) _ _ (fun _ => rfl)

section Field
variable (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
    (hC : ∀p∈P,omega p≤1) (x₀ ell L Q : ℕ) (hQ : 0<Q) {N ξ : ℝ}
    (K : ∀a : Fin Q,ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a)
    (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
each original class's total target expectation is the true coupled count. -/
theorem nonlinearFieldTotalExpectation (a : Fin Q) :
    (∑c : Fin (ds.card*(ell-x₀)),
      (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read).expectation a
        (fun x => (ReadField.hits x c : ℝ)))=
      (K a).law.mean (fun nz =>
        ((∑t : Offset T,(nonlinearModelTargets transform cap upper ds T x₀ ell L Q a.val (read a) nz t).card) : ℝ)) := by
  calc
    _ = (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read).expectation a
        (fun x => ((∑c,ReadField.hits x c) : ℝ)) := by
      unfold ReadField.expectation
      simp only [Nat.cast_sum,mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [nonlinearFieldExpectation]
      congr 1
      funext nz
      exact_mod_cast nonlinearModelPathTotal transform cap upper ds T x₀ ell L Q a.val (read a) nz

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the genuine nonlinear field intensity retains its original uniform class
weights and its full original target-cell normalization. -/
theorem nonlinearIntensityEq :
    (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read).b=
      (∑a : Fin Q,(Q : ℝ)⁻¹*(K a).law.mean (fun nz =>
        ((∑t : Offset T,(nonlinearModelTargets transform cap upper ds T x₀ ell L Q a.val (read a) nz t).card) : ℝ)))/
        (ds.card*(ell-x₀) : ℕ) := by
  unfold ReadField.b
  simp_rw [nonlinearFieldTotalExpectation,nonlinearOmegaFieldInitialWeight]

end Field
end LambertDigits.Additive
#print axioms LambertDigits.Additive.nonlinearIntensityEq
