import LambertDigits.Certificates.PureExcessWindowData
import LambertDigits.Foundations.Canonical.Binary.ProxyPhaseJensen

/-!
# Rectangle tests at the original natural height

Physical columns are r*n-t*omega(n), while the test is based at r*m.
Only the physical window width and its deterministic start coordinates are
multiplied by r; sources and the dilation parameter remain unchanged.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectNatural
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Digits.Laws
open LambertDigits.Binary PureDirectModel PureDirectTargets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)

abbrev windowTheta {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) :=
  ProxyPhaseCharacteristic.windowTheta d sites k₀ θ

def rectangleTest {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) (m : ℕ) : ℂ :=
  phaseChar (∑ j, ∑ γ, θ j γ *
    (PureDirectWindows.allCount d sites k₀ ((r : ℤ)*m+j.val+1) γ : ℝ))

def phaseTest {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) (ψ m : ℕ) : ℂ :=
  if m % phasePeriod r t = ψ then rectangleTest d sites k₀ θ m else 0

theorem phaseTest_norm_le {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) (ψ m : ℕ) :
    ‖phaseTest d sites k₀ θ ψ m‖ ≤ 1 := by
  unfold phaseTest rectangleTest
  split_ifs <;> simp

def rectangleLimit {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) (ψ : ℕ) : ℂ :=
  Complex.exp (∑ j, ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
    (if Int.ModEq (t : ℤ) ((r : ℤ)*ψ+j.val+1) ((r : ℤ)*γ.2.val)
      then ((t : ℝ)/r * finiteProxyDensity d sites k₀ (phasePeriod r t) γ : ℂ) else 0) *
        (phaseChar (θ j γ)-1))

theorem rectangleLimit_congr {R m n : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (h : Nat.ModEq (phasePeriod r t) m n) :
    rectangleLimit d sites k₀ θ m = rectangleLimit d sites k₀ θ n := by
  unfold rectangleLimit
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro γ _
  have hh := ((phasePeriod_modEq_scaled h).add_right (j.val : ℤ)).add_right 1
  have he : Int.ModEq (t : ℤ) ((r : ℤ)*m+j.val+1) ((r : ℤ)*γ.2.val) ↔
      Int.ModEq (t : ℤ) ((r : ℤ)*n+j.val+1) ((r : ℤ)*γ.2.val) :=
    ⟨fun h => hh.symm.trans h, fun h => hh.trans h⟩
  simp only [he]

theorem rectangleLimit_mod {R : ℕ}
    (θ : Fin R → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ) (ψ : ℕ) :
    rectangleLimit d sites k₀ θ (ψ % phasePeriod r t) = rectangleLimit d sites k₀ θ ψ :=
  rectangleLimit_congr d sites k₀ θ (Nat.mod_modEq _ _)

/-- Original-height starts embed in the physical starts by multiplication by r. -/
def scaledStart (hr : 0 < r) (Y : ℝ) (R : ℕ)
    (x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}) :
    {z // z ∈ Ioc (r*x0 Y) (r*ell Y-r*R)} :=
  ⟨r*x.val, by
    obtain ⟨hx₀,hx₁⟩ := mem_Ioc.mp x.property
    apply mem_Ioc.mpr
    rw [← Nat.mul_sub_left_distrib]
    exact ⟨Nat.mul_lt_mul_of_pos_left hx₀ hr,Nat.mul_le_mul_left r hx₁⟩⟩

theorem scaledStart_injective (hr : 0 < r) (Y : ℝ) (R : ℕ) :
    Function.Injective (scaledStart hr Y R) := by
  intro x y h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  dsimp only [scaledStart] at hh
  exact Nat.eq_of_mul_eq_mul_left hr hh

theorem physicalStartCard (Y : ℝ) (R : ℕ) :
    (r*ell Y-r*R-r*x0 Y) = r*(ell Y-R-x0 Y) := by
  simp only [Nat.mul_sub_left_distrib]

/-- Literal full rectangle at a start selected from the original height grid. -/
theorem fullCellTest_scaled_window (hr : 0 < r) (Y η : ℝ) {R : ℕ}
    (θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (n : ℕ) (v : {v // v ∈ words Y η})
    (x : {x // x ∈ Ioc (x0 Y) (ell Y-R)}) :
    windowVectorTest (windowTheta d sites k₀ θ) (fun j =>
      PureDirectWindows.fullCellCount d sites k₀ Y η n
        (windowWithMarks (windowFromPair (words Y η) (r*x0 Y) (r*ell Y) (r*R)
          v (scaledStart hr Y R x)) j)) =
      rectangleTest d sites k₀ θ (coverIndex v.val n+x.val) := by
  have hc (j : Fin (r*R*size (r:=r) (t:=t) d sites k₀)) :=
    PureDirectWindows.fullCellCount_at_window d sites k₀ Y η n
      ⟨(v.val,(scaledStart hr Y R x).val),mem_product.mpr
        ⟨v.property,(scaledStart hr Y R x).property⟩⟩ j
  simp only [windowFromPair] at hc ⊢
  simp_rw [hc]
  dsimp only [windowTheta]
  rw [ProxyPhaseCharacteristic.vectorTest_coordinates d sites k₀ θ
    (fun j γ => PureDirectWindows.allCount d sites k₀
      ((r : ℤ)*coverIndex v.val n+(scaledStart hr Y R x).val+j.val+1) γ)]
  unfold rectangleTest
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro γ _
  congr 2
  congr 1
  simp only [scaledStart,Nat.cast_mul,Nat.cast_add]
  ring

end LambertDigits.Certificates.PureDirectNatural

#print axioms LambertDigits.Certificates.PureDirectNatural.fullCellTest_scaled_window
