import LambertDigits.Certificates.NaturalDirectIntegerWindow
import LambertDigits.Certificates.NaturalData

/-! Exact return from physical columns to the original subcells and phases. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Certificates.PureDirectNatural
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Digits.Laws
open LambertDigits.Binary PureDirectModel PureDirectTargets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem physical_count_eq_proxyCount {c r t : ℕ}
    (d : GeneralLocalData (c^t)) (sites : Finset ℕ) (k : ℕ) (hr : 0 < r)
    (m : ℕ) (j : ℤ) (ρ : Fin r) (γ : FiniteProxyLabel d sites k (phasePeriod r t)) :
    PureDirectWindows.allCount d sites k ((r : ℤ)*((m : ℤ)+j)-ρ.val) γ =
      finiteProxyCount d sites k m j ρ γ := by
  have hr1 : 1 ≤ r := by omega
  have hc (n : ℕ) : (r : ℤ)*n-(t : ℤ)*LambertDigits.Digits.Laws.omega n=(r : ℤ)*((m : ℤ)+j)-ρ.val ↔
      proxyHeight r t n=(m : ℤ)+j ∧ proxySubcell r t n=ρ.val := by
    calc
      _ ↔ columnCoordinateEquiv hr1 (purePhysicalCell hr1 t n) =
          columnCoordinateEquiv hr1 ((m : ℤ)+j,ρ) := by
        rw [purePhysicalCell_coordinate,columnCoordinateEquiv_apply]
        constructor <;> intro h <;> nlinarith
      _ ↔ purePhysicalCell hr1 t n=((m : ℤ)+j,ρ) :=
        (columnCoordinateEquiv hr1).injective.eq_iff
      _ ↔ _ := by simp only [purePhysicalCell,Prod.mk.injEq,Fin.ext_iff]
  unfold PureDirectWindows.allCount finiteProxyCount
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro n
  simp only [hc,and_assoc]

theorem finiteProxyHittingAllScales_of_rectangles {c r t : ℕ}
    (d : GeneralLocalData (c^t)) (sites : Finset ℕ) (k : ℕ)
    (hr : 0 < r) (hq : 0 < phasePeriod r t)
    (hrect : ∀ R : ℕ, 0 < R →
      ∀ θ : Fin (r*R) → FiniteProxyLabel d sites k (phasePeriod r t) → ℝ,
      ∀ ψ : Fin (phasePeriod r t),
        Tendsto (scaleMean (phaseTest d sites k θ ψ.val)) atTop
          (𝓝 (rectangleLimit d sites k θ ψ.val/(phasePeriod r t : ℂ)))) :
    FiniteProxyHittingAllScales (r:=r) d sites k := by
  intro ψ hψ J θ
  let e := (Fintype.equivFin (J × Fin r)).symm
  let ρ : Fin (Fintype.card (J × Fin r)) → ℤ :=
    fun i => (r : ℤ)*(e i).1.val-(e i).2.val
  let θ' : Fin (Fintype.card (J × Fin r)) →
      FiniteProxyLabel d sites k (phasePeriod r t) → ℝ := fun i => θ (e i).1 (e i).2
  have hρ : Function.Injective ρ := by
    intro i j hij
    have hr1 : 1 ≤ r := by omega
    have hp : ((e i).1.val,(e i).2)=((e j).1.val,(e j).2) := by
      apply (columnCoordinateEquiv hr1).injective
      rw [columnCoordinateEquiv_apply,columnCoordinateEquiv_apply]
      dsimp only [ρ] at hij
      nlinarith
    apply e.injective
    have h₁ : (e i).1.val=(e j).1.val := congrArg (fun z : ℤ × Fin r => z.1) hp
    have h₂ : (e i).2=(e j).2 := congrArg (fun z : ℤ × Fin r => z.2) hp
    exact Prod.ext (Subtype.ext h₁) h₂
  have hc (m : ℕ) (z : J × Fin r) (γ : FiniteProxyLabel d sites k (phasePeriod r t)) :
      PureDirectWindows.allCount d sites k
          ((r : ℤ)*m+((r : ℤ)*z.1.val-z.2.val)) γ =
        finiteProxyCount d sites k m z.1.val z.2 γ := by
    convert physical_count_eq_proxyCount d sites k hr m z.1.val z.2 γ using 1 <;> ring
  have harg (m : ℕ) : finiteProxyWindowArgument d sites k J θ m =
      ∑ i, ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
        θ' i γ * (PureDirectWindows.allCount d sites k ((r : ℤ)*m+ρ i) γ : ℝ) := by
    unfold finiteProxyWindowArgument
    symm
    calc
      _ = ∑ z : J × Fin r, ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
          θ z.1 z.2 γ * (PureDirectWindows.allCount d sites k
            ((r : ℤ)*m+((r : ℤ)*z.1.val-z.2.val)) γ : ℝ) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro σ _
        apply sum_congr rfl
        intro γ _
        rw [hc m (j,σ) γ]
  have hcond (j : J) (σ : Fin r) (γ : FiniteProxyLabel d sites k (phasePeriod r t)) :
      Int.ModEq (t : ℤ) ((σ.val : ℤ)-(r : ℤ)*((ψ : ℤ)+j.val)) (-(r : ℤ)*γ.2.val) ↔
        Int.ModEq (t : ℤ) ((r : ℤ)*ψ+((r : ℤ)*j.val-σ.val)) ((r : ℤ)*γ.2.val) := by
    constructor <;> intro h
    · convert h.neg using 1 <;> ring
    · convert h.neg using 1 <;> ring
  have hrate (j : J) (σ : Fin r) (γ : FiniteProxyLabel d sites k (phasePeriod r t)) :
      (finiteProxyRate d sites k ψ j.val σ γ : ℂ) =
        if Int.ModEq (t : ℤ) ((r : ℤ)*ψ+((r : ℤ)*j.val-σ.val)) ((r : ℤ)*γ.2.val)
          then ((t : ℝ)/r*finiteProxyDensity d sites k (phasePeriod r t) γ : ℂ) else 0 := by
    unfold finiteProxyRate
    simp only [hcond]
    split_ifs
    · simp only [Real.coe_toNNReal _ (mul_nonneg
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (finiteProxyDensity_nonneg _ _ _ _ _)),
        Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
    · rfl
  have hlimit : integerLimit d sites k ρ θ' ψ = finiteProxyWindowLimit d sites k ψ J θ := by
    unfold integerLimit finiteProxyWindowLimit
    congr 1
    calc
      _ = ∑ z : J × Fin r, ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
          (if Int.ModEq (t : ℤ) ((r : ℤ)*ψ+((r : ℤ)*z.1.val-z.2.val)) ((r : ℤ)*γ.2.val)
            then ((t : ℝ)/r*finiteProxyDensity d sites k (phasePeriod r t) γ : ℂ) else 0)*
              (phaseChar (θ z.1 z.2 γ)-1) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [hrate]
  have hmean (Y : ℝ) : finiteProxyWindowMean d sites k ψ J θ Y =
      (phasePeriod r t : ℂ)*scaleMean (integerPhaseTest d sites k ρ θ' ψ) Y := by
    unfold finiteProxyWindowMean scaleMean integerPhaseTest integerTest phasePositions
    rw [sum_filter]
    simp only [harg,ite_mul,zero_mul]
    ring
  have hh := (integer_phase_scale_tendsto d sites k hr hq hrect ρ hρ θ' ⟨ψ,hψ⟩).const_mul
    (phasePeriod r t : ℂ)
  have hqC : (phasePeriod r t : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hcancel : (phasePeriod r t : ℂ)*
      (integerLimit d sites k ρ θ' ψ/(phasePeriod r t : ℂ)) =
        integerLimit d sites k ρ θ' ψ := by field_simp
  rw [hcancel,hlimit] at hh
  simpa only [← hmean] using hh

/-- The final finite-window adapter has exactly the actual restored physical
source errors as input; no extra collision or circle-limit condition occurs. -/
theorem finiteProxyHittingAllScales_of_sourceError {c r t : ℕ}
    (d : GeneralLocalData (c^t)) (sites : Finset ℕ) (k : ℕ)
    (hr : 0 < r) (ht : 0 < t) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (hsource : ∀ R : ℕ, 0 < R →
      ∀ θ : Fin (R*size (r:=r) (t:=t) d sites k) → ℝ,
        Tendsto (fun Y => PureDirectWindows.sourceError d sites k Y R θ) atTop (𝓝 0)) :
    FiniteProxyHittingAllScales (r:=r) d sites k := by
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  apply finiteProxyHittingAllScales_of_rectangles d sites k hr hq
  intro R hR θ ψ
  exact rectangle_phase_all_scales d sites k hr hq hprime R hR θ
    (hsource (r*R) (Nat.mul_pos hr hR) (windowTheta d sites k θ)) ψ

end LambertDigits.Certificates.PureDirectNatural

#print axioms LambertDigits.Certificates.PureDirectNatural.physical_count_eq_proxyCount
#print axioms LambertDigits.Certificates.PureDirectNatural.finiteProxyHittingAllScales_of_sourceError
