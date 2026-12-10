import LambertDigits.Additive.Model.TameParameters
import LambertDigits.Additive.Model.TameArray
import LambertDigits.Additive.Model.TameComparisonIdentity

/-!
# Good initial classes for the C-dependent candidates

The class retains nonsaturation and the Omega cap, now over all t in
the enlarged candidate set. No probability estimate is assumed or
established in this file.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

def goodClass (C : ℕ) (Y : ℝ) (s : Fin (Q Y)) : Prop :=
  (∀ t ∈ TameParameters.candidates C Y, ∀ p ∈ (P Y).primesLE,
    ¬p ^ exponentQ Y p ∣ s.val + t) ∧
  (∀ t ∈ TameParameters.candidates C Y,
    ArithmeticFunction.cardFactors (smallPartial Y s t) ≤ w Y)

@[simp] theorem good_class_one (Y : ℝ) (s : Fin (Q Y)) :
    goodClass 1 Y s = LambertDigits.Arithmetic.Model.PaperArray.goodClass Y s := by
  unfold goodClass LambertDigits.Arithmetic.Model.PaperArray.goodClass
  rw [TameParameters.candidates_one]

/-- Nonsaturation holds at every actual source of the same residue class. -/
theorem nonsaturation_on_source (C : ℕ) (Y : ℝ) (s : Fin (Q Y)) (n t : ℕ)
    (hn : n % Q Y = s.val) (hs : goodClass C Y s)
    (ht : t ∈ TameParameters.candidates C Y) :
    ∀ p : ℕ, p.Prime → p ≤ P Y → ¬p ^ exponentQ Y p ∣ n + t := by
  intro p hp hpP hpn
  have hpQ : p ^ exponentQ Y p ∣ Q Y :=
    primePower_dvd_Q (Nat.mem_primesLE.mpr ⟨hpP, hp⟩)
  have hnmod : Nat.ModEq (Q Y) n s.val := by
    change n % Q Y = s.val % Q Y
    rw [Nat.mod_eq_of_lt s.isLt, hn]
  have hmod : Nat.ModEq (p ^ exponentQ Y p) (n + t) (s.val + t) :=
    Nat.ModEq.add_right t (Nat.ModEq.of_dvd hpQ hnmod)
  have hps : p ^ exponentQ Y p ∣ s.val + t :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpn))
  exact hs.1 t ht p (Nat.mem_primesLE.mpr ⟨hpP, hp⟩) hps

/-- On every good class, the concrete model height satisfies the paper cap C*w. -/
theorem model_kappa_le_on_good_class {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y : ℝ) (s : Fin (Q Y)) {d t : ℕ}
    (hs : goodClass C Y s) (ht : t ∈ TameParameters.candidates C Y)
    (hdQ : d ∣ Q Y) (hdt : d ∣ s.val + t) :
    modelKappa f (smallPartial Y s) d t ≤ C * w Y :=
  model_kappa_le_cap hf hC (smallPartial Y s) (small_partial_pos Y s t).ne'
    (dvd_small_partial Y s d t hdQ hdt) (hs.2 t ht)

/-- The new good class supplies nonsaturation for the actual source identity. -/
theorem function_of_source_on_good_class {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y : ℝ) (s : Fin (Q Y)) (n d j t : ℕ)
    (hs : goodClass C Y s) (ht : t ∈ TameParameters.candidates C Y)
    (hn : n % Q Y = s.val) (hd : 0 < d) (hj : 1 ≤ j)
    (hdt : sourceShift d s.val j = t) (hdQ : d ∣ Q Y) (hdP : d ≤ P Y)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsquare : ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + t) :
    f (coverIndex d n + j) = modelKappa f (smallPartial Y s) d t +
      meanCount Y n t + remainderCount Y n t :=
  tame_function_of_source hf Y s n d j t hn hd hj hdt hdQ hdP hcover hPU hrest
    (nonsaturation_on_source C Y s n t hn hs ht) hsquare

#print axioms good_class_one
#print axioms nonsaturation_on_source
#print axioms model_kappa_le_on_good_class
#print axioms function_of_source_on_good_class

end LambertDigits.Additive.Model.TameModel
