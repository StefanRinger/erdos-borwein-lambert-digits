import LambertDigits.Certificates.PureExcessDirectTargets
import LambertDigits.Certificates.PureExcessCellMean

/-! Uniform square-moment estimate for the original physical cells. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectTargets
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding PureDirectModel

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)

def squareMass : ℝ := (t : ℝ)/r *
  ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
    (finiteProxyDensity d sites k₀ (phasePeriod r t) γ)^2

theorem sum_physicalCell (r : ℕ) (Y η : ℝ) (f : ℕ×ℕ → ℝ) :
    (∑ v : Fin (cellCount r Y η), f (physicalCell Y η v)) =
      ∑ v ∈ words Y η, ∑ z ∈ Ioc (r*x0 Y) (r*ell Y), f (v,z) := by
  calc
    _ = ∑ z : cells (words Y η) (r*x0 Y) (r*ell Y), f z.val :=
      Fintype.sum_equiv (cellsEncoding (words Y η) (r*x0 Y) (r*ell Y)).symm
        _ _ (fun _ => rfl)
    _ = ∑ z ∈ cells (words Y η) (r*x0 Y) (r*ell Y), f z := sum_coe_sort _ _
    _ = _ := by rw [cells,sum_product]

theorem sum_target_square (Y η : ℝ) (s : Fin (Q Y)) :
    (∑ v : Fin (cellCount r Y η*size (r := r) (t := t) d sites k₀),
      (target d sites k₀ Y η s v)^2) =
    ∑ v ∈ words Y η, ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
      ∑ z ∈ Ioc (r*x0 Y) (r*ell Y),
        if Int.ModEq (t : ℤ) ((r : ℤ)*coverIndex v s.val+z) ((r : ℤ)*γ.2.val)
        then ((t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ)^2 else 0 := by
  have hfirst : (∑ v : Fin (cellCount r Y η*size (r := r) (t := t) d sites k₀),
      (target d sites k₀ Y η s v)^2) =
      ∑ v : Fin (cellCount r Y η), ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
        (if Int.ModEq (t : ℤ)
          ((r : ℤ)*coverIndex (physicalCell Y η v).1 s.val+(physicalCell Y η v).2)
          ((r : ℤ)*γ.2.val)
        then (t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ else 0)^2 := by
    calc
      _ = ∑ z : Fin (cellCount r Y η) × Fin (size (r := r) (t := t) d sites k₀),
          (target d sites k₀ Y η s (finProdFinEquiv z))^2 :=
        (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro v _
        exact Fintype.sum_equiv
          (Fintype.equivFin (FiniteProxyLabel d sites k₀ (phasePeriod r t))).symm
          _ _ (fun _ => by simp only [target,cellLabel,marksCellProjection,
            Equiv.symm_apply_apply])
  rw [hfirst]
  simp only [ite_pow,zero_pow (by decide : 2 ≠ 0)]
  rw [sum_physicalCell r Y η (fun c =>
    ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
      if Int.ModEq (t : ℤ) ((r : ℤ)*coverIndex c.1 s.val+c.2) ((r : ℤ)*γ.2.val)
      then ((t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ)^2 else 0)]
  apply sum_congr rfl
  intro v hv
  rw [sum_comm]

/-- A boundary error of at most 2t for each word and finite mark, uniformly
in the initial residue. No rescaling of the outer parameter occurs. -/
theorem target_square_sum_error (hr : 0 < r) (ht : 0 < t)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (Y η : ℝ) (hmargin : x0 Y ≤ ell Y)
    (s : Fin (Q Y)) :
    |(∑ v : Fin (cellCount r Y η*size (r := r) (t := t) d sites k₀),
        (target d sites k₀ Y η s v)^2) -
      (J Y η : ℝ)*squareMass (r := r) (t := t) d sites k₀| ≤
      (M Y η : ℝ)*size (r := r) (t := t) d sites k₀*(2*t) := by
  let F : ℕ → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ := fun v γ =>
    ∑ z ∈ Ioc (r*x0 Y) (r*ell Y),
      if Int.ModEq (t : ℤ) ((r : ℤ)*coverIndex v s.val+z) ((r : ℤ)*γ.2.val)
      then ((t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ)^2 else 0
  let C : FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ := fun γ =>
    (((r*ell Y : ℕ) : ℝ)-(r*x0 Y : ℕ))/t *
      ((t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ)^2
  have hpoint (v : ℕ) (γ : FiniteProxyLabel d sites k₀ (phasePeriod r t)) :
      |F v γ-C γ| ≤ 2*t := by
    have he (z : ℕ) :
        Int.ModEq (t : ℤ) ((r : ℤ)*coverIndex v s.val+z) ((r : ℤ)*γ.2.val) ↔
        Int.ModEq (t : ℤ) z ((r : ℤ)*γ.2.val-(r : ℤ)*coverIndex v s.val) := by
      rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
      congr 1
      ring
    dsimp [F,C]
    simp_rw [he]
    exact weighted_congruence_Ioc_error ht (Nat.mul_le_mul_left r hmargin) _ _
      (rate_bounds d sites k₀ hr ht hprime γ).1 (rate_bounds d sites k₀ hr ht hprime γ).2
  have hsum : |(∑ v ∈ words Y η, ∑ γ, F v γ) -
      ∑ v ∈ words Y η, ∑ γ, C γ| ≤
        (M Y η : ℝ)*size (r := r) (t := t) d sites k₀*(2*t) := by
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ v ∈ words Y η, |∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t), (F v γ-C γ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ words Y η, ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t), |F v γ-C γ| :=
        sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _v ∈ words Y η,
          ∑ _γ : FiniteProxyLabel d sites k₀ (phasePeriod r t), (2*(t : ℝ)) :=
        sum_le_sum (fun v _ => sum_le_sum (fun γ _ => hpoint v γ))
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,size,M]; ring
  have hmain : (∑ _v ∈ words Y η, ∑ γ, C γ) =
      (J Y η : ℝ)*squareMass (r := r) (t := t) d sites k₀ := by
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [C,← mul_sum,sum_const,nsmul_eq_mul]
    simp_rw [mul_pow,← mul_sum]
    unfold squareMass J M
    simp only [Nat.cast_mul,Nat.cast_sub hmargin]
    push_cast
    field_simp <;> ring
  rw [hmain] at hsum
  rw [sum_target_square]
  exact hsum

end LambertDigits.Certificates.PureDirectTargets

#print axioms LambertDigits.Certificates.PureDirectTargets.target_square_sum_error
