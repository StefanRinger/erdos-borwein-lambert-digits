import LambertDigits.Additive.Model.PlusArray
import LambertDigits.Additive.Model.TamePrimeParts
import LambertDigits.Arithmetic.Model.ArrayParameter

/-! # The plus array with the actual model height f(A_t/d)

Additivity and the concrete local bound suffice for the codegree.
The assumption f(p)=1 is needed only for the later arithmetic comparison
identity. Lists, cells, and deletion rules are exactly the existing
general constructions from LambertDigits.Arithmetic.Model.Array.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

/-- All deterministic geometry conditions for general tame f.
No completed f-codegree is assumed as input. -/
theorem geometry_tame_array {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {S : Type} [Fintype S] {ds full : Finset ℕ} {D x₀ ell L k m₁ B₁ : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D) (hsub : ds ⊆ full)
    (sWert : S → ℕ) (gut : S → Prop) (A : S → ℕ → ℕ)
    (hA : ∀ s v, A s v ≠ 0)
    (hdA : ∀ s d, d ∈ ds → ∀ v, d ∣ sWert s + v → d ∣ A s v)
    (F : ReadField S (ds.card * (ell - x₀)) k)
    (hzul : ∀ s i, F.admissible s i =
      admissibleLists ds x₀ ell L (sWert s) (modelKappa f (A s))
        (arithRetained (gut s) full D (sWert s) m₁ B₁ (A s)) i.val) :
    Geometry F (ds.card * L) (2 * (C * B₁) + 1) m₁
      (fun s i => listsMultiplicity ds L (sWert s)
        (arithRetained (gut s) full D (sWert s) m₁ B₁ (A s)) i.val) := by
  refine geometry_plus_array hpos hsub (by omega) sWert
    (fun s => modelKappa f (A s))
    (fun s => arithRetained (gut s) full D (sWert s) m₁ B₁ (A s))
    (fun _ _ ht => ht.2.1) ?_ F hzul
  intro s t t' y y' htt'
  exact tame_hypothetical_codegree hf hC hpos hbound (A s) (hA s) (hdA s) htt'

/-- The unmarked void theorem requires only this upper intensity.
The right-hand side counts the actual incidences and actual cells. -/
theorem intensity_tame_array_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {S : Type} [Fintype S] {ds full : Finset ℕ} {D x₀ ell L k m₁ B₁ : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D) (hsub : ds ⊆ full)
    (sWert : S → ℕ) (gut : S → Prop) (A : S → ℕ → ℕ)
    (hA : ∀ s v, A s v ≠ 0)
    (hdA : ∀ s d, d ∈ ds → ∀ v, d ∣ sWert s + v → d ∣ A s v)
    (F : ReadField S (ds.card * (ell - x₀)) k)
    (hzul : ∀ s i, F.admissible s i =
      admissibleLists ds x₀ ell L (sWert s) (modelKappa f (A s))
        (arithRetained (gut s) full D (sWert s) m₁ B₁ (A s)) i.val) :
    F.b ≤ ((ds.card * L : ℕ) : ℝ) / (ds.card * (ell - x₀) : ℕ) :=
  ReadField.b_le_incidences
    (geometry_tame_array hf hC hpos hbound hsub sWert gut A hA hdA F hzul)

/-- Antipinning holds for every function and requires no additivity. -/
theorem tame_list_one_read_value (f : ℕ → ℕ) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s t y y' : ℕ}
    (A : ℕ → ℕ) (retained : ℕ → Prop) {a : Fin (ds.card * (ell - x₀))}
    (hy : a ∈ targetList ds x₀ ell L s (modelKappa f A) retained t y)
    (hy' : a ∈ targetList ds x₀ ell L s (modelKappa f A) retained t y') : y = y' :=
  target_list_one_read_value hpos hy hy'

/-- On a class with an actual Omega cap, κ≤C*w. -/
theorem model_kappa_le_cap {f : ℕ → ℕ} (hf : additive f) {C w d t : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (A : ℕ → ℕ) (hA : A t ≠ 0) (hdA : d ∣ A t)
    (hcap : ArithmeticFunction.cardFactors (A t) ≤ w) :
    modelKappa f A d t ≤ C * w :=
  (model_kappa_le hf hC A hA hdA).trans (Nat.mul_le_mul_left C hcap)

/-- The model height for omega agrees exactly with the existing one. -/
theorem model_kappa_omega_eq (Y : ℝ) (s : Fin (PaperParameter.Q Y)) :
    modelKappa LambertDigits.Arithmetic.Model.omega (PaperParameter.smallPartial Y s) =
      PaperArray.kappa Y s := rfl

#print axioms geometry_tame_array
#print axioms intensity_tame_array_le
#print axioms tame_list_one_read_value
#print axioms model_kappa_le_cap
#print axioms model_kappa_omega_eq

end LambertDigits.Additive.Model
