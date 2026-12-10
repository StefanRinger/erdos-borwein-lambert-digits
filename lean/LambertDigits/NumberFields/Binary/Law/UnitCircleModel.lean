import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.CircleModel
import LambertDigits.NumberFields.Galois.CAPCircleCoordinates
import LambertDigits.Binary.PoissonWindow

/-! # The original pure circle model in physical height coordinates -/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter MeasureTheory
open scoped BigOperators Topology NNReal Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.UnitCircle
open LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

abbrev Index := ℤ × ℤ

def rate (r ψ : ℕ) (i : Index) : ℝ≥0 :=
  Real.toNNReal ((t : ℝ) / r * d.markDensity r i.2 (-(r : ℤ) * ψ - i.1))

def jump (c : ℕ) (i : Index) : ℝ := (i.2 : ℝ) * (c : ℝ) ^ (-i.1)

def toPure {r : ℕ} (hr : 0 < r) : Index ≃ PureAllIndex r :=
  (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)).trans
    ((Equiv.prodCongr (columnCoordinateEquiv hr).symm (Equiv.refl ℤ)).trans
      (Equiv.prodAssoc ℤ (Fin r) ℤ))

theorem toPure_unit {r : ℕ} (hr : 0 < r) (i : Index) : (toPure hr i).2.2 = i.2 := rfl

theorem toPure_coordinate {r : ℕ} (hr : 0 < r) (i : Index) :
    ((toPure hr i).2.1.val : ℤ) - (r : ℤ) * (toPure hr i).1 = -i.1 := by
  have hh := (columnCoordinateEquiv hr).apply_symm_apply (-i.1)
  rw [columnCoordinateEquiv_apply] at hh
  exact hh

theorem rate_eq_pure {r : ℕ} (hr : 0 < r) (ψ : ℕ) (i : Index) :
    rate d r ψ i = pureAllRate d.fullyActiveData ψ (toPure hr i) := by
  unfold rate pureAllRate
  rw [d.fully_active_mark_density, toPure_unit]
  congr 3
  have hh := toPure_coordinate hr i
  linarith

include d in
theorem jump_eq_pure {r : ℕ} (hr : 0 < r) (i : Index) :
    jump c i = pureAllJump c r (toPure hr i) := by
  rw [pureAllJump, toPure_unit, mul_assoc, baseJump_eq_coordinate d.two_le_c,
    toPure_coordinate]
  rfl

theorem rate_coe (r ψ : ℕ) (i : Index) :
    (rate d r ψ i : ℝ) =
      (t : ℝ) / r * d.markDensity r i.2 (-(r : ℤ) * ψ - i.1) := by
  apply Real.coe_toNNReal
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (LambertDigits.Resonance.ZeroBlocks.supportDensity_nonneg _)

theorem budget_summable {r : ℕ} (hr : 0 < r) (ψ : ℕ) :
    Summable (fun i : Index => (rate d r ψ i : ℝ) * ‖(jump c i : UnitAddCircle)‖) := by
  have hh := (pureAll_circle_budget_summable d.fullyActiveData d.two_le_c hr d.one_le_t ψ).comp_injective
    (toPure hr).injective
  simpa only [Function.comp_def, ← rate_eq_pure d hr ψ, ← jump_eq_pure d hr] using hh

theorem law_eq_circleMeasure {r : ℕ} (hr : 0 < r) (ψ : ℕ) :
    poissonCircleLaw (rate d r ψ) (jump c) = d.circleMeasure r ψ := by
  have hh := poissonCircleLaw_reindex (pureAllRate d.fullyActiveData ψ)
    (pureAllJump c r) (toPure hr)
    (pureAll_circle_budget_summable d.fullyActiveData d.two_le_c hr d.one_le_t ψ)
  have hrfun : pureAllRate d.fullyActiveData ψ ∘ toPure hr = rate d r ψ := by
    funext i
    exact (rate_eq_pure d hr ψ i).symm
  have hjfun : pureAllJump c r ∘ toPure hr = jump c := by
    funext i
    exact (jump_eq_pure d hr i).symm
  rw [hrfun, hjfun, pureAllLaw_eq_pureCircleMeasure d.fullyActiveData d.two_le_c hr d.one_le_t,
    ← d.circle_measure_eq_fully_active] at hh
  exact hh

def fullWindowExponent (r ψ : ℕ) (h : ℤ) (J : ℕ) : ℂ :=
  ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑' u : ℤ,
    (rate d r ψ (j,u) : ℂ) * (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * jump c (j,u)) - 1)

theorem physicalWindow_tendsto :
    Tendsto (fun J : ℕ => Ioc (-(J : ℤ)) (J : ℤ)) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro J K hJK j hj
    simp only [mem_Ioc] at hj ⊢
    have hJKZ : (J : ℤ) ≤ K := by exact_mod_cast hJK
    omega
  · intro j
    refine ⟨j.natAbs + 1, ?_⟩
    simp only [mem_Ioc, Nat.cast_add, Nat.cast_one]
    have h₁ : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
    have h₂ : -j ≤ (j.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -j))
    omega

theorem fullWindowExp_tendsto {r : ℕ} (hr : 0 < r) (ψ : ℕ) (h : ℤ) :
    Tendsto (fun J : ℕ => Complex.exp (fullWindowExponent d r ψ h J)) atTop
      (𝓝 (LambertDigits.Digits.Laws.circleFourier (d.circleMeasure r ψ) h)) := by
  rw [← law_eq_circleMeasure d hr ψ,
    poissonCircleLaw_fourier (rate d r ψ) (jump c) (budget_summable d hr ψ) h]
  have hs := poissonCircleFourierTerm_summable (rate d r ψ) (jump c) (budget_summable d hr ψ) h
  have hh := hs.prod.hasSum.comp physicalWindow_tendsto
  rw [← hs.tsum_prod] at hh
  exact Complex.continuous_exp.tendsto _ |>.comp hh

end LambertDigits.NumberFields.Binary.Law.UnitCircle
