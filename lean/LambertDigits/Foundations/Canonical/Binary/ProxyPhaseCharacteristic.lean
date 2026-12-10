import LambertDigits.Binary.ProxyCharacterData
import LambertDigits.Binary.ProxyArithmetic
import LambertDigits.Poisson.Hits.WindowCharacteristic
import LambertDigits.Foundations.Canonical.Poisson_Hits.PositionsWindow

/-!
# Phase-preserving characteristic functions of finite proxy marks

The S-W angle convention is converted to the circle character e(x) by the
factor 2*pi. The target law retains the initial height phase throughout.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyPhaseCharacteristic
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Digits.Laws
open ProxyMarkTargets ProxyArithmetic
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

def windowTheta {R : ℕ} (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (j : Fin (R * size (q := q) d sites k₀)) : ℝ :=
  2 * Real.pi * θ (finProdFinEquiv.symm j).1
    ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm (finProdFinEquiv.symm j).2)

theorem sum_coordinates {E : Type*} [AddCommMonoid E] (R : ℕ)
    (f : Fin R → FiniteProxyLabel d sites k₀ q → E) :
    (∑ j : Fin (R * size (q := q) d sites k₀), f (finProdFinEquiv.symm j).1
      ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm (finProdFinEquiv.symm j).2)) =
      ∑ j : Fin R, ∑ γ : FiniteProxyLabel d sites k₀ q, f j γ := by
  calc
    _ = ∑ z : Fin R × Fin (size (q := q) d sites k₀),
        f z.1 ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm z.2) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro j _
      exact Fintype.sum_equiv (Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm
        _ _ (fun _ => rfl)

theorem vectorTest_coordinates {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (counts : Fin R → FiniteProxyLabel d sites k₀ q → ℕ) :
    windowVectorTest (windowTheta d sites k₀ θ) (fun j =>
      counts (finProdFinEquiv.symm j).1
        ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm (finProdFinEquiv.symm j).2)) =
      phaseChar (∑ j, ∑ γ, θ j γ * (counts j γ : ℝ)) := by
  unfold windowVectorTest windowTheta expI phaseChar
  have hs := sum_coordinates d sites k₀ R (fun j γ => θ j γ * (counts j γ : ℝ))
  have he : (∑ j : Fin (R * size (q := q) d sites k₀),
      (2 * Real.pi * θ (finProdFinEquiv.symm j).1
        ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm (finProdFinEquiv.symm j).2)) *
      (counts (finProdFinEquiv.symm j).1
        ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm (finProdFinEquiv.symm j).2) : ℝ)) =
      2 * Real.pi * (∑ j, ∑ γ, θ j γ * (counts j γ : ℝ)) := by
    simp_rw [mul_assoc]
    simp_rw [← mul_sum]
    rw [hs]
  rw [he]
  congr 1
  ring

theorem cell_target_at_window (Y η : ℝ) (R : ℕ) (s : Fin (Q Y))
    (v : {v // v ∈ windowStarts (words Y η) (x0 Y) (ell Y) R})
    (j : Fin R) (γ : Fin (size (q := q) d sites k₀)) :
    target d sites k₀ hq Y η s
      (windowWithMarks (encodedWindow (words Y η) (x0 Y) (ell Y) R v)
        (finProdFinEquiv (j, γ))) =
      if ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm γ).2.val =
          (coverIndex v.val.1 s.val + v.val.2 + j.val + 1) % q then
        (q : ℝ) * finiteProxyDensity d sites k₀ q
          ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm γ) else 0 := by
  simp only [target, cellLabel, window_with_marks_pair, Equiv.symm_apply_apply,
    marksCellProjection, cellPhase, heightCell, encodedWindow, windowCell,
    Fin.ext_iff, Nat.add_assoc]

theorem poissonKernel_window (Y η : ℝ) (R : ℕ) (s : Fin (Q Y))
    (F : LambertDigits.Probability.ReadField (Fin (Q Y)) (J Y η * size (q := q) d sites k₀) (k Y))
    (v : {v // v ∈ windowStarts (words Y η) (x0 Y) (ell Y) R})
    (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) :
    F.poissonKernel s
      (windowWithMarks (encodedWindow (words Y η) (x0 Y) (ell Y) R v))
      (target d sites k₀ hq Y η) (windowTheta d sites k₀ θ) =
      rectangleLimit d sites k₀ θ (coverIndex v.val.1 s.val + v.val.2) := by
  unfold LambertDigits.Probability.ReadField.poissonKernel rectangleLimit
  congr 1
  calc
    _ = ∑ z : Fin R × Fin (size (q := q) d sites k₀),
        (target d sites k₀ hq Y η s
          (windowWithMarks (encodedWindow (words Y η) (x0 Y) (ell Y) R v)
            (finProdFinEquiv z)) : ℂ) *
        (Complex.exp (Complex.I * (windowTheta d sites k₀ θ (finProdFinEquiv z) : ℂ)) - 1) :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro j _
      rw [show (∑ γ : Fin (size (q := q) d sites k₀), _) =
          ∑ γ : FiniteProxyLabel d sites k₀ q,
            (target d sites k₀ hq Y η s
              (windowWithMarks (encodedWindow (words Y η) (x0 Y) (ell Y) R v)
                (finProdFinEquiv (j, (Fintype.equivFin _) γ))) : ℂ) *
            (Complex.exp (Complex.I * (windowTheta d sites k₀ θ
              (finProdFinEquiv (j, (Fintype.equivFin _) γ)) : ℂ)) - 1) from
        (Fintype.sum_equiv (Fintype.equivFin (FiniteProxyLabel d sites k₀ q))
          _ _ (fun _ => rfl)).symm]
      apply sum_congr rfl
      intro γ _
      rw [cell_target_at_window]
      simp only [Equiv.symm_apply_apply, windowTheta, phaseChar]
      split_ifs <;> push_cast <;> rfl

/-- Jensen with a fixed phase indicator; no phase averaging occurs in the
limit on the left. All absolute errors remain before the last word mean. -/
theorem phase_jensen {S D X : Type*} [Fintype S] [Fintype D] [Fintype X]
    {q : ℕ} (hq : 0 < q) (hX : 0 < Fintype.card X)
    (p : S → ℝ) (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (phase : S → D → X → Fin q) (chars : S → D → X → ℂ) (z : Fin q → ℂ)
    (ψ : Fin q)
    (hphase : ∀ v x, (∑ s, p s * (if phase s v x = ψ then 1 else 0)) = 1 / (q : ℝ)) :
    (∑ v : D, ‖(∑ s, (p s : ℂ) *
      ((∑ x : X, if phase s v x = ψ then chars s v x else 0) / (Fintype.card X : ℂ))) -
        z ψ / (q : ℂ)‖) / (Fintype.card D : ℝ) ≤
      ∑ s, p s * ((∑ v : D, ∑ x : X, ‖chars s v x - z (phase s v x)‖) /
        ((Fintype.card D : ℝ) * Fintype.card X)) := by
  let f := fun s v x => if phase s v x = ψ then chars s v x - z ψ else 0
  have he (v : D) :
      (∑ s, (p s : ℂ) * ((∑ x : X, f s v x) / (Fintype.card X : ℂ))) =
      (∑ s, (p s : ℂ) *
        ((∑ x : X, if phase s v x = ψ then chars s v x else 0) / (Fintype.card X : ℂ))) -
        z ψ / (q : ℂ) := by
    have hp (x : X) :
        (∑ s, (p s : ℂ) * (if phase s v x = ψ then z ψ else 0)) = z ψ / (q : ℂ) := by
      calc
        _ = ((∑ s, p s * (if phase s v x = ψ then 1 else 0) : ℝ) : ℂ) * z ψ := by
          push_cast
          rw [sum_mul]
          apply sum_congr rfl
          intro s _
          split_ifs <;> simp
        _ = _ := by rw [hphase]; push_cast; ring
    have hpoint (s : S) (x : X) : f s v x =
        (if phase s v x = ψ then chars s v x else 0) -
          (if phase s v x = ψ then z ψ else 0) := by
      dsimp only [f]
      split_ifs <;> simp
    simp_rw [hpoint, sum_sub_distrib, sub_div, mul_sub, sum_sub_distrib]
    congr 1
    simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    simp_rw [hp]
    have hXN : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    simp [hXN]
  have hj := absolute_dilation_mean_le_classes_mean hX p hp0 hp1 f (fun _ => 0)
  simp only [sub_zero, he] at hj
  apply hj.trans
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (hp0 s)
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply sum_le_sum
  intro v _
  apply sum_le_sum
  intro x _
  dsimp only [f]
  split_ifs with h
  · rw [h]
  · simp

#print axioms vectorTest_coordinates
#print axioms poissonKernel_window
#print axioms phase_jensen

end LambertDigits.Binary.ProxyPhaseCharacteristic
