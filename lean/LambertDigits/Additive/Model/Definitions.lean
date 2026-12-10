import LambertDigits.Arithmetic.Model.Density
import LambertDigits.Binary.Exceptions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Companion

/-! # Theorem: definitions and elementary adapters

All sources start at 1. The value of an additive function at 0 is
irrelevant. The class condition holds on positive arguments, as in
`LambertDigits.Averages.IsArithmeticAdditive`.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

def additive (w : ℕ → ℕ) : Prop :=
  ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → w (m * n) = w m + w n

structure Class (w : ℕ → ℕ) : Prop where
  additive : additive w
  prime : ∀ p : ℕ, p.Prime → w p = 1

def tame (w : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ C * v

def shift (w : ℕ → ℕ) (n : ℕ) : ℕ := n + w n

def H (w : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((Icc 1 m).filter fun n => shift w n = m).card

def V (w : ℕ → ℕ) (x : ℝ) : ℕ :=
  LambertDigits.Arithmetic.Model.prefixCount (fun m => H w m = 0) x

def Vdyadic (w : ℕ → ℕ) (Y : ℝ) : ℕ :=
  LambertDigits.Arithmetic.Model.dyadicCount (fun m => H w m = 0) Y

def Mtwo (w : ℕ → ℕ) (x : ℝ) : ℕ :=
  LambertDigits.Arithmetic.Model.prefixCount (fun m => 2 ≤ H w m) x

def logFrequency (w : ℕ → ℕ) (k : ℕ) (X : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊X⌋₊, if H w n = k then (1 : ℝ) / n else 0) / Real.log X

def repeatedSources (w : ℕ → ℕ) (x : ℝ) : ℕ :=
  LambertDigits.Arithmetic.Model.prefixCount
    (fun n => ∃ n' : ℕ, 1 ≤ n' ∧ n' < n ∧ shift w n' = shift w n) x

def G (w : ℕ → ℕ) (N : ℕ) : ℕ :=
  (((Icc 1 N) ×ˢ (Icc 1 N)).filter
    fun p => p.1 ≠ p.2 ∧ shift w p.1 = shift w p.2).card

abbrev Wild (P k n : ℕ) : Prop := LambertDigits.Binary.badType P k n

abbrev Delta (P k : ℕ) : ℝ := LambertDigits.Binary.badTypeError P k

def truncation (w : ℕ → ℕ) (P k n : ℕ) : ℕ :=
  n.factorization.sum (fun p v => if p ≤ P then w (p ^ min v k) else 1)

def intersectionConstant (w : ℕ → ℕ) (P k : ℕ) : ℕ :=
  max 1 ((P.primesLE ×ˢ range (k + 1)).sup (fun pj => w (pj.1 ^ pj.2)))

def dyadicLowerBound (w : ℕ → ℕ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
    ∀ Y : ℝ, Y0 ≤ Y → (d - ε) * Y ≤ (Vdyadic w Y : ℝ)

def globalLowerBound (w : ℕ → ℕ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → (d - ε) * x ≤ (V w x : ℝ)

theorem source_le_height (w : ℕ → ℕ) (n : ℕ) : n ≤ shift w n :=
  Nat.le_add_right _ _

theorem height_pos (w : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ shift w n := hn.trans (source_le_height w n)

theorem H_eq_zero_iff (w : ℕ → ℕ) (m : ℕ) :
    H w m = 0 ↔ ∀ n : ℕ, 1 ≤ n → shift w n ≠ m := by
  simp only [H, card_eq_zero, filter_eq_empty_iff, mem_Icc]
  constructor
  · intro h n hn heq
    exact h ⟨hn, heq ▸ source_le_height w n⟩ heq
  · intro h n hn
    exact h n hn.1

theorem H_ne_zero_iff (w : ℕ → ℕ) (m : ℕ) :
    H w m ≠ 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ shift w n = m := by
  simp only [ne_eq, H_eq_zero_iff, not_forall, not_not, exists_prop]

theorem H_omega_eq_Hplus : H LambertDigits.Arithmetic.Model.omega = LambertDigits.Arithmetic.Model.Hplus := rfl

theorem shift_omega_eq_h_plus :
    shift LambertDigits.Arithmetic.Model.omega = LambertDigits.Arithmetic.Model.hPlus := rfl

theorem Vdyadic_omega_eq : Vdyadic LambertDigits.Arithmetic.Model.omega = LambertDigits.Arithmetic.Model.Vdyadic := rfl

theorem V_omega_eq : V LambertDigits.Arithmetic.Model.omega = LambertDigits.Arithmetic.Model.V := rfl

theorem Mtwo_omega_eq : Mtwo LambertDigits.Arithmetic.Model.omega = LambertDigits.Arithmetic.Model.Mtwo := rfl

theorem prefixCount_nonimage (w : ℕ → ℕ) (x : ℝ) :
    LambertDigits.Arithmetic.Model.prefixCount (fun m => m ∈ (LambertDigits.Arithmetic.Model.positiveImage (shift w))ᶜ) x =
      V w x := by
  have hp : (fun m => m ∈ (LambertDigits.Arithmetic.Model.positiveImage (shift w))ᶜ) =
      (fun m => H w m = 0) := by
    funext m
    apply propext
    simp only [Set.mem_compl_iff, LambertDigits.Arithmetic.Model.positiveImage, Set.mem_ofPred_eq,
      not_exists, not_and, H_eq_zero_iff]
  rw [hp]
  rfl

theorem global_of_dyadic (w : ℕ → ℕ) (d : ℝ)
    (h : dyadicLowerBound w d) : globalLowerBound w d := by
  apply LambertDigits.Arithmetic.Model.global_lower_of_dyadic_increment (fun x => (V w x : ℝ)) d
    (fun x => Nat.cast_nonneg (V w x))
  intro ε hε
  obtain ⟨Y0, hY0, hlocal⟩ := h ε hε
  refine ⟨Y0, hY0, ?_⟩
  intro Y hY
  have hYpos : 0 ≤ Y := by linarith
  have hc : (V w Y : ℝ) + (Vdyadic w Y : ℝ) = (V w (2 * Y) : ℝ) := by
    exact_mod_cast LambertDigits.Arithmetic.Model.prefixCount_add_dyadicCount (fun m => H w m = 0) Y hYpos
  have hv := hlocal Y hY
  linarith

theorem lowerDensity_of_global (w : ℕ → ℕ) (d : ℝ)
    (h : globalLowerBound w d) :
    d ≤ LambertDigits.Arithmetic.Model.lowerNaturalDensity (LambertDigits.Arithmetic.Model.positiveImage (shift w))ᶜ := by
  apply LambertDigits.Arithmetic.Model.lower_density_ge_of_prefix
  simpa only [prefixCount_nonimage, globalLowerBound] using h

end LambertDigits.Additive.Model
