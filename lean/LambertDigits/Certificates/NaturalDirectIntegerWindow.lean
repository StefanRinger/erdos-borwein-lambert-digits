import LambertDigits.Certificates.NaturalDirectUndilation
import LambertDigits.Binary.ProxyIntegerWindow

/-! Signed physical offsets with the original height phase. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectNatural
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Digits.Laws
open LambertDigits.Binary PureDirectModel PureDirectTargets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)

def integerTest {v : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) (m : ℕ) : ℂ :=
  phaseChar (∑ j, ∑ γ, θ j γ *
    (PureDirectWindows.allCount d sites k₀ ((r : ℤ)*m+ρ j) γ : ℝ))

def integerPhaseTest {v : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) (ψ m : ℕ) : ℂ :=
  if m % phasePeriod r t = ψ then integerTest d sites k₀ ρ θ m else 0

def integerLimit {v : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) (ψ : ℕ) : ℂ :=
  Complex.exp (∑ j, ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
    (if Int.ModEq (t : ℤ) ((r : ℤ)*ψ+ρ j) ((r : ℤ)*γ.2.val)
      then ((t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ : ℂ) else 0)*
        (phaseChar (θ j γ)-1))

abbrev liftTheta {v R : ℕ} (e : Fin v ↪ Fin R)
    (θ : Fin v → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) :=
  ProxyIntegerWindow.liftTheta d sites k₀ e θ

/-- A shift by a whole number of original heights fits any finite pattern
inside a physical rectangle whose width is a multiple of r. -/
theorem exists_scaled_shift_embedding (hr : 0 < r) {v : ℕ}
    (ρ : Fin v → ℤ) (hρ : Function.Injective ρ) :
    ∃ s R : ℕ, 0 < R ∧ ∃ e : Fin v ↪ Fin (r*R),
      ∀ i, (r : ℤ)*s+ρ i = ((e i).val : ℤ)+1 := by
  obtain ⟨s,R,hR,e,he⟩ := exists_shifted_window_embedding ρ hρ
  let e' : Fin v ↪ Fin (r*(R+s+1)) :=
    ⟨fun i => ⟨(e i).val+(r-1)*s,by
      have hi := (e i).isLt
      have hs : (r-1)*s ≤ r*s := Nat.mul_le_mul_right s (Nat.sub_le r 1)
      have hRR : R ≤ r*R := Nat.le_mul_of_pos_left R hr
      nlinarith⟩,
      by intro i j hij; apply e.injective; apply Fin.ext
         have hh := congrArg Fin.val hij
         dsimp only at hh
         omega⟩
  refine ⟨s,R+s+1,by omega,e',?_⟩
  intro i
  have hh := he i
  have hr1 : 1 ≤ r := by omega
  change (r : ℤ)*s+ρ i = (((e i).val+(r-1)*s : ℕ) : ℤ)+1
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hr1,Nat.cast_one]
  nlinarith

theorem rectangleTest_lift {v R : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (s : ℕ) (e : Fin v ↪ Fin R)
    (he : ∀ i, (r : ℤ)*s+ρ i = ((e i).val : ℤ)+1) (m : ℕ) :
    rectangleTest d sites k₀ (liftTheta d sites k₀ e θ) m =
      integerTest d sites k₀ ρ θ (m+s) := by
  unfold rectangleTest integerTest liftTheta ProxyIntegerWindow.liftTheta
  congr 1
  rw [sum_comm]
  simp_rw [sum_selection_parameter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro γ _
  congr 2
  congr 1
  have hh := he i
  push_cast
  nlinarith

theorem rectangleLimit_lift {v R : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (s : ℕ) (e : Fin v ↪ Fin R)
    (he : ∀ i, (r : ℤ)*s+ρ i = ((e i).val : ℤ)+1)
    (ψ χ : Fin (phasePeriod r t))
    (hphase : ∀ m : ℕ, (m+s) % phasePeriod r t = ψ.val ↔
      m % phasePeriod r t = χ.val) :
    rectangleLimit d sites k₀ (liftTheta d sites k₀ e θ) χ.val =
      integerLimit d sites k₀ ρ θ ψ.val := by
  have hc : Nat.ModEq (phasePeriod r t) (χ.val+s) ψ.val := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ψ.isLt] using
      (hphase χ.val).mpr (Nat.mod_eq_of_lt χ.isLt)
  have hcond (i : Fin v) (γ : FiniteProxyLabel d sites k₀ (phasePeriod r t)) :
      Int.ModEq (t : ℤ) ((r : ℤ)*χ.val+(e i).val+1) ((r : ℤ)*γ.2.val) ↔
        Int.ModEq (t : ℤ) ((r : ℤ)*ψ.val+ρ i) ((r : ℤ)*γ.2.val) := by
    have hg : Int.ModEq (t : ℤ) ((r : ℤ)*χ.val+(e i).val+1)
        ((r : ℤ)*ψ.val+ρ i) := by
      have hh := (phasePeriod_modEq_scaled hc).add_right (ρ i)
      convert hh using 1
      have hh' := he i
      push_cast
      nlinarith
    exact ⟨fun h => hg.symm.trans h, fun h => hg.trans h⟩
  unfold rectangleLimit integerLimit
  congr 1
  calc
    _ = ∑ j ∈ univ.image e, ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
        (if Int.ModEq (t : ℤ) ((r : ℤ)*χ.val+j.val+1) ((r : ℤ)*γ.2.val)
          then ((t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ : ℂ) else 0)*
            (phaseChar (liftTheta d sites k₀ e θ j γ)-1) := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      have hz (γ : FiniteProxyLabel d sites k₀ (phasePeriod r t)) :
          liftTheta d sites k₀ e θ j γ = 0 :=
        selection_parameter_outside e (fun i => θ i γ) j hj
      simp only [hz,phaseChar_zero,sub_self,mul_zero,sum_const_zero]
    _ = _ := by
      rw [sum_image e.injective.injOn]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro γ _
      simp only [liftTheta,ProxyIntegerWindow.liftTheta,selection_parameter_image,hcond]

/-- Finite signed physical offsets, with their original natural-height phase. -/
theorem integer_phase_scale_tendsto (hr : 0 < r) (hq : 0 < phasePeriod r t)
    (hrect : ∀ R : ℕ, 0 < R →
      ∀ θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ,
      ∀ ψ : Fin (phasePeriod r t),
        Tendsto (scaleMean (phaseTest d sites k₀ θ ψ.val)) atTop
          (𝓝 (rectangleLimit d sites k₀ θ ψ.val/(phasePeriod r t : ℂ))))
    {v : ℕ} (ρ : Fin v → ℤ) (hρ : Function.Injective ρ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (ψ : Fin (phasePeriod r t)) :
    Tendsto (scaleMean (integerPhaseTest d sites k₀ ρ θ ψ.val)) atTop
      (𝓝 (integerLimit d sites k₀ ρ θ ψ.val/(phasePeriod r t : ℂ))) := by
  obtain ⟨s,R,hR,e,he⟩ := exists_scaled_shift_embedding hr ρ hρ
  obtain ⟨χ,hphase⟩ := ProxyIntegerWindow.exists_phase_before_shift hq s ψ
  have hn (m : ℕ) : ‖integerPhaseTest d sites k₀ ρ θ ψ.val m‖ ≤ 1 := by
    unfold integerPhaseTest integerTest
    split_ifs <;> simp
  apply scales_limit_of_shift _ hn le_rfl s
  have hf : (fun m => integerPhaseTest d sites k₀ ρ θ ψ.val (m+s)) =
      phaseTest d sites k₀ (liftTheta d sites k₀ e θ) χ.val := by
    funext m
    unfold integerPhaseTest phaseTest
    simp only [hphase m,rectangleTest_lift d sites k₀ ρ θ s e he m]
  rw [hf,← rectangleLimit_lift d sites k₀ ρ θ s e he ψ χ hphase]
  exact hrect R hR (liftTheta d sites k₀ e θ) χ

end LambertDigits.Certificates.PureDirectNatural

#print axioms LambertDigits.Certificates.PureDirectNatural.integer_phase_scale_tendsto
