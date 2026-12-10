import LambertDigits.Arithmetic.Model.Undilation

/-!
# Literal counting functions for `n - ω(n)`

This data module stays below `Assumptions`.  The elementary proof that every
positive source of height `m` lies in `[1,2m]` is in `MinusElementary`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

def hMinus (n : ℕ) : ℕ := n - omega n

def Hminus (m : ℕ) : ℕ :=
  ((Icc 1 (2 * m)).filter fun n => hMinus n = m).card

def Vminus (x : ℝ) : ℕ := prefixCount (fun m => Hminus m = 0) x

def VdyadicMinus (Y : ℝ) : ℕ := dyadicCount (fun m => Hminus m = 0) Y

def MtwoMinus (x : ℝ) : ℕ := prefixCount (fun m => 2 ≤ Hminus m) x

def Fminus (x : ℝ) : ℕ :=
  (((Icc 1 ⌊x⌋₊) ×ˢ (Icc 1 ⌊x⌋₊)).filter
    fun p => p.1 < p.2 ∧ hMinus p.1 = hMinus p.2).card

def emptyMinusIndicator (m : ℕ) : ℝ := if Hminus m = 0 then 1 else 0

theorem empty_minus_indicator_abs_le (m : ℕ) : |emptyMinusIndicator m| ≤ 1 := by
  unfold emptyMinusIndicator
  split_ifs <;> norm_num

theorem dyadic_mean_empty_minus_indicator (Y : ℝ) :
    dyadicMean emptyMinusIndicator Y = (VdyadicMinus Y : ℝ) / Y := by
  classical
  simp [dyadicMean, intervalSum, emptyMinusIndicator, VdyadicMinus, dyadicCount,
    Finset.sum_boole]
  congr 1
  norm_cast
  congr 1
  ext m
  simp

theorem Fminus_mono {x y : ℝ} (hxy : x ≤ y) : Fminus x ≤ Fminus y := by
  apply card_le_card
  intro p hp
  simp only [Fminus, mem_filter, mem_product, mem_Icc] at hp ⊢
  have hf := Nat.floor_mono hxy
  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hf⟩, ⟨hp.1.2.1, hp.1.2.2.trans hf⟩⟩, hp.2⟩

#print axioms dyadic_mean_empty_minus_indicator

end LambertDigits.Arithmetic.Model
