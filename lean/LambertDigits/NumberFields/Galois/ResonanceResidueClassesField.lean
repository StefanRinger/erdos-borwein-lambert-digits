import LambertDigits.NumberFields.Galois.PartiallyActiveMarksField
import LambertDigits.NumberFields.Galois.ResonanceReadFirstMoment
import LambertDigits.NumberFields.Galois.ResonanceResidueClassTargets

/-! # The joint first moment of the full residue classes

The constant identity holds on every path actually read. All marks remain
in the same field. The only local hypothesis is divisibility of the proxy
exponent by t; the slope r is arbitrary.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois.ResidueClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField

variable {c t : ℕ} (d : PartiallyActiveData c t)

def target (r C L : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (a : Fin (cellCount r C Y η * L)) : ℝ :=
  let bg := finProdFinEquiv.symm a
  let dz := ((cellsEncoding (words Y η)
    (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y)).symm bg.1).val
  ResidueClassTargets.target r t L (coverIndex dz.1 s.val) dz.2 bg.2

theorem target_bounds (r C L : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (a : Fin (cellCount r C Y η * L)) :
    0 ≤ target (t := t) r C L Y η s a ∧
      target (t := t) r C L Y η s a ≤ (t : ℝ) / (r * L) :=
  ResidueClassTargets.target_bounds _ _ _ _ _ _

/-- The original quotient residue is known before the active count is read. -/
theorem target_on_read (r C L : ℕ) (hL : 0 < L) (htL : t ∣ L)
    (hdiv : ∀ n : ℕ, t ∣ d.exponent n) (Y η : ℝ)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ)
    (a : Fin (cellCount r C Y η * L))
    (ha : a ∈ ((PartiallyActiveMarkField.data d r C Y η good K).marked
      (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)).A s i y) :
    target (t := t) r C L Y η s a = (t : ℝ) / (r * L) := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  let dz := ((cellsEncoding (words Y η)
    (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y)).symm b).val
  have hraw : dz ∈ PureLists.rawList r t (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val (kappa d Y s)
      (retained Y good s) i.val y := (mem_encode_list_iff _ _).mp hb
  obtain ⟨_, hd, _, _, j, _, _, hu, hland⟩ := PureLists.mem_rawList_iff.mp hraw
  have hp : 0 < dz.1 := dilations_pos hd
  have hs := fixed_shifts hp (hdQ dz.1 hp (dilations_le hd))
    (Nat.ModEq.refl s.val) j
  have hmark : (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η s i b).val =
      (coverIndex dz.1 s.val + j) % L := by
    change ((s.val + i.val) / dz.1) % L = _
    rw [← hu, ← hs, Nat.mul_div_cancel_left _ hp]
  simpa only [target, marksCellLift, Equiv.symm_apply_apply] using
    (ResidueClassTargets.target_landing _ htL (hdiv _) hmark hland)

/-- No marginal argument: this is `LambertDigits.Arithmetic.Model.ReadField.fTarget` of one joint finite-mark field.
-/
theorem f_target_eq_hits (r C L : ℕ) (hL : 0 < L) (htL : t ∣ L)
    (hdiv : ∀ n : ℕ, t ∣ d.exponent n) (Y η : ℝ)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    (PartiallyActiveMarkField.field d r C Y η good K
      (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)).fTarget
        (target (t := t) r C L Y η) =
      ((t : ℝ) / (r * L)) * ∑ s, (PartiallyActiveField.field d r C Y η good K).π s *
        (PartiallyActiveField.field d r C Y η good K).expectation s hitsSum :=
  (PartiallyActiveMarkField.data d r C Y η good K).marked_f_target_eq_const_original_hits
    (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)
    (target (t := t) r C L Y η) ((t : ℝ) / (r * L))
    (target_on_read d r C L hL htL hdiv Y η hdQ good K)

#print axioms target_on_read
#print axioms f_target_eq_hits
end LambertDigits.NumberFields.Galois.ResidueClassField
