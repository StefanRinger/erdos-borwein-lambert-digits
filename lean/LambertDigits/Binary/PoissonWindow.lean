import LambertDigits.Binary.PoissonCircleGeneral
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Finite column windows converge to the actual Poisson circle law

For a finite mark alphabet the boxes (-J,J] exhaust every Poisson
coordinate. Absolute summability of the Fourier exponent, already proved
from the circle moment, gives the complete characteristic limit.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology NNReal

namespace LambertDigits.Binary

def poissonColumnWindow (β : Type*) [Fintype β] (J : ℕ) : Finset (ℤ × β) :=
  (Ioc (-(J : ℤ)) (J : ℤ)) ×ˢ univ

theorem poissonColumnWindow_tendsto (β : Type*) [Fintype β] :
    Tendsto (poissonColumnWindow β) atTop atTop := by
  classical
  apply Monotone.tendsto_atTop_finset
  · intro J K hJK i hi
    simp only [poissonColumnWindow, mem_product, mem_Ioc, mem_univ, and_true] at hi ⊢
    have hJKZ : (J : ℤ) ≤ K := by exact_mod_cast hJK
    exact ⟨lt_of_le_of_lt (neg_le_neg hJKZ) hi.1, hi.2.trans hJKZ⟩
  · intro i
    refine ⟨i.1.natAbs + 1, ?_⟩
    simp only [poissonColumnWindow, mem_product, mem_Ioc, mem_univ, and_true]
    have hleft : -i.1 ≤ ((-i.1).natAbs : ℤ) := Int.le_natAbs
    simp only [Int.natAbs_neg] at hleft
    have hright : i.1 ≤ (i.1.natAbs : ℤ) := Int.le_natAbs
    simp only [Nat.cast_add, Nat.cast_one]
    omega

theorem poissonColumnWindow_fourier_tendsto {β : Type*} [Fintype β]
    (rate : ℤ × β → ℝ≥0) (jump : ℤ × β → ℝ)
    (hm : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖)) (h : ℤ) :
    Tendsto (fun J : ℕ => Complex.exp (∑ i ∈ poissonColumnWindow β J,
      (rate i : ℂ) * (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * jump i) - 1))) atTop
      (𝓝 (LambertDigits.Digits.Laws.circleFourier (poissonCircleLaw rate jump) h)) := by
  rw [poissonCircleLaw_fourier rate jump hm h]
  exact Complex.continuous_exp.tendsto _ |>.comp
    ((poissonCircleFourierTerm_summable rate jump hm h).hasSum.comp
      (poissonColumnWindow_tendsto β))

#print axioms poissonColumnWindow_tendsto
#print axioms poissonColumnWindow_fourier_tendsto

end LambertDigits.Binary
