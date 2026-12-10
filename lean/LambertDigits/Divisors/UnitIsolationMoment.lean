import LambertDigits.Divisors.UnitIsolation
import LambertDigits.Divisors.UnitTail
import LambertDigits.Divisors.BilateralMean

/-! # The off-center moment of the coupled finite-unit difference

The center is excluded before the sharp unit-law tail estimate is used.
Consequently the bound contains |h|, with no factor b, in the second
comparison of  `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- The actual twisted divisor cutoff at a finite unit translate. -/
def unitCutoffValue (c : ℕ → ℤ) (χ : ℤ → ℤ) (Q T b : ℕ)
    (u : (ZMod Q)ˣ) (h : ℤ) : ℤ :=
  let n : ℤ := (((b : ZMod Q) * (u : ZMod Q)).val : ℤ) + h
  χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n

/-- The sharp unit-law tail estimate persists after the bounded periodic twist. -/
theorem finite_units_twisted_tail_moment_sharp {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c))
    (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 < J) (hχ : ∀ n : ℤ, |(χ n : ℝ)| ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) [NeZero Q] (R T b : ℕ) (h : ℤ),
      1 ≤ R → R ≤ T → 0 < b → (∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q) →
      LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
        |((unitCutoffValue c χ Q T b u h - unitCutoffValue c χ Q R b u h : ℤ) : ℝ)| ^ (α/4)) ≤
        C * (if h = 0 then (b : ℝ) else (h.natAbs : ℝ)) *
          (R : ℝ) ^ (-(1 : ℝ)/2) := by
  obtain ⟨C, hC, htail⟩ := finite_units_residueTail_moment_bound hα hα1 hc hS
  refine ⟨J ^ (α/4) * C, by positivity, ?_⟩
  intro Q hQ R T b h hR hRT hb hperiod
  have hη : 0 < α / 4 := by positivity
  have hpoint (u : (ZMod Q)ˣ) :
      |((unitCutoffValue c χ Q T b u h - unitCutoffValue c χ Q R b u h : ℤ) : ℝ)| ^ (α/4) ≤
        J ^ (α/4) *
          (residueTail c R T Q ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q))) ^ (α/4) := by
    dsimp [unitCutoffValue]
    rw [← mul_sub, Int.cast_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul
      (Real.rpow_le_rpow (abs_nonneg _) (hχ _) hη.le)
      (Real.rpow_le_rpow (abs_nonneg _)
        (abs_periodicCutoff_sub_le_residueTail c hRT hperiod ((b : ZMod Q) * (u : ZMod Q)) h) hη.le)
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hJ.le _)
  have hm := LambertDigits.Thin.finiteMean_mono univ (fun u hu => hpoint u)
  rw [finiteMean_const_mul] at hm
  have ht := htail Q R T b h hR hb
    (fun a ha => hperiod a (by have := (mem_Ioc.mp ha).1; omega) (mem_Ioc.mp ha).2)
  exact hm.trans ((mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hJ.le _)).trans_eq (by ring))

/-- The paired finite-unit difference has a uniform off-center moment,
with the lower cutoff b−1 and no surviving factor of the central index b. -/
theorem coupled_units_offcenter_moment_bound {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c))
    (hinf : (Function.support c).Infinite)
    (χ : ℤ → ℤ) {d : ℕ} (hχperiod : Function.Periodic χ (d : ℤ))
    {J : ℝ} (hJ : 0 < J) (hχ : ∀ n : ℤ, |(χ n : ℝ)| ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H Q T : ℕ) [NeZero Q], 1 ≤ H →
      LambertDigits.Thin.residualMinimum c H ≤ T →
      ∀ hMQ : Nat.lcm d (LambertDigits.Thin.supportLcm c H) ∣ Q,
      (∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q) →
      ∀ v : (ZMod Q)ˣ,
      (∀ u : (ZMod Q)ˣ,
        ZMod.castHom hMQ (ZMod (Nat.lcm d (LambertDigits.Thin.supportLcm c H)))
          ((LambertDigits.Thin.residualMinimum c H : ZMod Q) * (u : ZMod Q)) =
        ZMod.castHom hMQ (ZMod (Nat.lcm d (LambertDigits.Thin.supportLcm c H)))
          ((Nat.gcd (LambertDigits.Thin.residualMinimum c H) (Nat.lcm d (LambertDigits.Thin.supportLcm c H)) : ZMod Q) *
            ((v*u : (ZMod Q)ˣ) : ZMod Q))) →
      ∀ h : ℤ, h ≠ 0 →
      LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
        |((unitCutoffValue c χ Q T (LambertDigits.Thin.residualMinimum c H) u h -
          unitCutoffValue c χ Q T
            (Nat.gcd (LambertDigits.Thin.residualMinimum c H) (Nat.lcm d (LambertDigits.Thin.supportLcm c H)))
            (v*u) h : ℤ) : ℝ)| ^ (α/4)) ≤
        C * (h.natAbs : ℝ) * ((LambertDigits.Thin.residualMinimum c H-1 : ℕ) : ℝ) ^ (-(1 : ℝ)/2) := by
  obtain ⟨C, hC, htail⟩ := finite_units_twisted_tail_moment_sharp hα hα1 hc hS χ hJ hχ
  refine ⟨2 * C, by positivity, ?_⟩
  intro H Q T hQ hH hbT hMQ hperiod v hcouple h hh
  let b := LambertDigits.Thin.residualMinimum c H
  let M := Nat.lcm d (LambertDigits.Thin.supportLcm c H)
  let l := Nat.gcd b M
  let R := b-1
  have hb : 0 < b := LambertDigits.Thin.residualMinimum_pos hinf H
  have hl : 0 < l := Nat.gcd_pos_of_pos_left M hb
  have hR : 1 ≤ R := by
    have hHb := LambertDigits.Thin.residualMinimum_gt hinf H
    dsimp [R, b]
    omega
  have hRT : R ≤ T := (Nat.sub_le b 1).trans hbT
  have hη : 0 < α/4 := by positivity
  have hη1 : α/4 ≤ 1 := by linarith
  have hlow (u : (ZMod Q)ˣ) :
      unitCutoffValue c χ Q R b u h = unitCutoffValue c χ Q R l (v*u) h :=
    residual_lower_twisted_cutoffs_agree hinf H χ hχperiod hMQ _ _ (hcouple u) h
  have hpoint (u : (ZMod Q)ˣ) :
      |((unitCutoffValue c χ Q T b u h - unitCutoffValue c χ Q T l (v*u) h : ℤ) : ℝ)| ^ (α/4) ≤
        |((unitCutoffValue c χ Q T b u h - unitCutoffValue c χ Q R b u h : ℤ) : ℝ)| ^ (α/4) +
        |((unitCutoffValue c χ Q T l (v*u) h - unitCutoffValue c χ Q R l (v*u) h : ℤ) : ℝ)| ^ (α/4) := by
    have he : (unitCutoffValue c χ Q T b u h - unitCutoffValue c χ Q T l (v*u) h : ℤ) =
        (unitCutoffValue c χ Q T b u h - unitCutoffValue c χ Q R b u h) -
        (unitCutoffValue c χ Q T l (v*u) h - unitCutoffValue c χ Q R l (v*u) h) := by
      rw [hlow u]
      ring
    rw [he, Int.cast_sub]
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hη.le).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hη.le hη1)
  have hm := LambertDigits.Thin.finiteMean_mono univ (fun u hu => hpoint u)
  rw [LambertDigits.Thin.finiteMean_add] at hm
  have hperm := finiteMean_units_mul v (fun w : (ZMod Q)ˣ =>
    |((unitCutoffValue c χ Q T l w h - unitCutoffValue c χ Q R l w h : ℤ) : ℝ)| ^ (α/4))
  rw [hperm] at hm
  have hbnd := htail Q R T b h hR hRT hb hperiod
  have hlnd := htail Q R T l h hR hRT hl hperiod
  simp only [if_neg hh] at hbnd hlnd
  exact hm.trans ((add_le_add hbnd hlnd).trans_eq (by dsimp [R, b]; ring))

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.finite_units_twisted_tail_moment_sharp
#print axioms LambertDigits.Divisors.coupled_units_offcenter_moment_bound
