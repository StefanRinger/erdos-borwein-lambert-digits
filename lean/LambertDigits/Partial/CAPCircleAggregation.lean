

import LambertDigits.NumberFields.Galois.CAPCircleCoordinates
import LambertDigits.NumberFields.Galois.CAPMarksDensity
import LambertDigits.Partial.PeriodicSourceWeights

/-! # The finite CAP Poisson marks give the actual circle model -/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology NNReal Classical

namespace LambertDigits.NumberFields.Galois.CAPCircle
open LambertDigits.Binary
variable {c t r L : ℕ}

def groupLabel (U : Fin L → ℤ) (i : pureIndex r L) : LambertDigits.Binary.PureAllIndex r :=
  (i.1, i.2.1, U i.2.2)

def groupFiberEquiv (U : Fin L → ℤ) (i : LambertDigits.Binary.PureAllIndex r) :
    (groupLabel U ⁻¹' {i}) ≃ {ξ : Fin L // U ξ = i.2.2} where
  toFun z := ⟨z.1.2.2, congrArg (fun j : LambertDigits.Binary.PureAllIndex r => j.2.2) z.property⟩
  invFun ξ := ⟨(i.1, i.2.1, ξ.1), by change (i.1, i.2.1, U ξ.1) = i; rw [ξ.property]⟩
  left_inv z := by
    apply Subtype.ext
    have h : groupLabel U z.1 = i := z.property
    exact Prod.ext (congrArg Prod.fst h).symm
      (Prod.ext (congrArg (fun j : LambertDigits.Binary.PureAllIndex r => j.2.1) h).symm rfl)
  right_inv ξ := by apply Subtype.ext; rfl

theorem pureRate_coe (ψ : ℕ) (δ : Fin L → ℤ) (i : pureIndex r L) :
    (pureRate t r L ψ δ i : ℝ) =
      if (δ i.2.2 - (r : ℤ) * i.2.2.val) % t =
          ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)) % t
        then (t : ℝ) / r / L else 0 := by
  have hn : 0 ≤ (t : ℝ) / r / L := by positivity
  have hmod : Int.ModEq (t : ℤ)
      ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1))
      (δ i.2.2 - (r : ℤ) * i.2.2.val) ↔
      (δ i.2.2 - (r : ℤ) * i.2.2.val) % t =
        ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)) % t := eq_comm
  simp only [pureRate, hmod]
  split_ifs <;> simp only [Real.coe_toNNReal _ hn, NNReal.coe_zero]

theorem pureAllRate_eq_finite_fiber (d : PartiallyActiveData c t) (U δ : Fin L → ℤ)
    (hmarks : ∀ u φ : ℤ, d.markDensity r u φ = (1 / (L : ℝ)) *
      ∑ ξ : Fin L, if U ξ = u ∧ (δ ξ - (r : ℤ) * ξ.val) % t = φ % t
        then (1 : ℝ) else 0)
    (ψ : ℕ) (i : LambertDigits.Binary.PureAllIndex r) :
    (LambertDigits.Binary.pureAllRate d.fullyActiveData ψ i : ℝ) =
      ∑' z : groupLabel U ⁻¹' {i}, (pureRate t r L ψ δ z.1 : ℝ) := by
  let φ := (i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)
  have hn : 0 ≤ (t : ℝ) / r * d.markDensity r i.2.2 φ := by
    rw [hmarks]
    positivity
  rw [LambertDigits.Binary.pureAllRate, d.fully_active_mark_density, Real.coe_toNNReal _ hn, hmarks]
  symm
  calc
    _ = ∑' ξ : {ξ : Fin L // U ξ = i.2.2},
        (pureRate t r L ψ δ (i.1, i.2.1, ξ.1) : ℝ) :=
      ((groupFiberEquiv U i).symm.tsum_eq
        (fun z : groupLabel U ⁻¹' {i} => (pureRate t r L ψ δ z.1 : ℝ))).symm
    _ = ∑' ξ : {ξ : Fin L // U ξ = i.2.2},
        if (δ ξ.1 - (r : ℤ) * ξ.1.val) % t = φ % t then (t : ℝ) / r / L else 0 := by
      apply tsum_congr
      intro ξ
      exact pureRate_coe ψ δ (i.1, i.2.1, ξ.1)
    _ = ∑ ξ : Fin L, if U ξ = i.2.2 ∧ (δ ξ - (r : ℤ) * ξ.val) % t = φ % t
        then (t : ℝ) / r / L else 0 := by
      refine (_root_.tsum_subtype {ξ : Fin L | U ξ = i.2.2}
        (fun ξ : Fin L => if (δ ξ - (r : ℤ) * ξ.val) % t = φ % t
          then (t : ℝ) / r / L else 0)).trans ?_
      rw [tsum_fintype]
      apply sum_congr rfl
      intro ξ hξ
      by_cases hU : U ξ = i.2.2 <;>
        by_cases hP : (δ ξ - (r : ℤ) * ξ.val) % t = φ % t <;>
        simp [Set.indicator, hU, hP]
    _ = _ := by
      rw [← mul_assoc, mul_sum]
      apply sum_congr rfl
      intro ξ hξ
      split_ifs <;> simp [div_eq_mul_inv, mul_assoc]

theorem physicalLaw_eq_circleMeasure (d : PartiallyActiveData c t) (hr : 1 ≤ r)
    (U δ : Fin L → ℤ)
    (hmarks : ∀ u φ : ℤ, d.markDensity r u φ = (1 / (L : ℝ)) *
      ∑ ξ : Fin L, if U ξ = u ∧ (δ ξ - (r : ℤ) * ξ.val) % t = φ % t
        then (1 : ℝ) else 0)
    (hden : ∀ ξ, ∃ b : ℕ, ∃ z : ℤ,
      (c : ℝ) ^ b * ((c : ℝ) ^ δ ξ * (U ξ : ℝ)) = z)
    (ψ : ℕ) :
    poissonCircleLaw (physicalRate t r L ψ)
      (physicalJump c (fun ξ => (c : ℝ) ^ δ ξ * (U ξ : ℝ))) = d.circleMeasure r ψ := by
  let e := physicalToPure hr δ
  let w : Fin L → ℝ := fun ξ => (c : ℝ) ^ δ ξ * (U ξ : ℝ)
  have hm := physical_budget_summable d.two_le_c t r ψ w hden
  have hrate (i : pureIndex r L) : physicalRate t r L ψ (e.symm i) =
      pureRate t r L ψ δ i := by
    simpa only [e, Equiv.apply_symm_apply] using
      physicalRate_eq_pureRate hr ψ δ (e.symm i)
  have hjump (i : pureIndex r L) : physicalJump c w (e.symm i) = pureJump c r U i := by
    simpa only [e, Equiv.apply_symm_apply] using
      physicalJump_eq_pureJump d.two_le_c hr U δ (e.symm i)
  have hpure : Summable (fun i : pureIndex r L =>
      (pureRate t r L ψ δ i : ℝ) * ‖(pureJump c r U i : UnitAddCircle)‖) := by
    apply (hm.comp_injective e.symm.injective).congr
    intro i
    simp only [Function.comp_def, hrate, hjump]
  calc
    _ = poissonCircleLaw (physicalRate t r L ψ ∘ e.symm)
        (physicalJump c w ∘ e.symm) := (poissonCircleLaw_reindex _ _ e.symm hm).symm
    _ = poissonCircleLaw (pureRate t r L ψ δ) (pureJump c r U) := by
      congr 1
      · funext i; exact hrate i
      · funext i; exact hjump i
    _ = poissonCircleLaw (LambertDigits.Binary.pureAllRate d.fullyActiveData ψ)
        (LambertDigits.Binary.pureAllJump c r) :=
      poissonCircleLaw_grouped _ _ _ _ (groupLabel U) hpure
        (fun _ => Or.inr rfl) (pureAllRate_eq_finite_fiber d U δ hmarks ψ)
    _ = _ := by
      rw [LambertDigits.Binary.pureAllLaw_eq_pureCircleMeasure d.fullyActiveData d.two_le_c hr d.one_le_t,
        d.circle_measure_eq_fully_active]

end LambertDigits.NumberFields.Galois.CAPCircle

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary CAPCircle
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem capPhysicalLaw_eq_circleMeasure (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    {r : ℕ} (hr : 1 ≤ r) (L : ℕ) (hL : 0 < L)
    (hperiod : d.cutPeriod sites k ∣ L) (ψ : ℕ) :
    poissonCircleLaw (CAPCircle.physicalRate t r L ψ)
      (CAPCircle.physicalJump c (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val)) =
        (d.cut sites k hk).circleMeasure r ψ := by
  obtain ⟨b, hb⟩ := d.exists_capSourceWeight_denominator sites hprime k hk
  apply CAPCircle.physicalLaw_eq_circleMeasure (d.cut sites k hk) hr
    (fun ξ : Fin L => d.periodicCutUnit sites k hk ξ.val)
    (fun ξ : Fin L => d.periodicCutCorrection sites k hk ξ.val)
  · exact d.cut_markDensity_eq_periodic_sum sites hprime k hk r L hL hperiod
  · intro ξ
    exact ⟨b, hb ξ.val⟩

theorem capPhysicalWindow_fourier_tendsto (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    {r : ℕ} (hr : 1 ≤ r) (L : ℕ) (hL : 0 < L)
    (hperiod : d.cutPeriod sites k ∣ L) (ψ : ℕ) (h : ℤ) :
    Tendsto (fun J : ℕ => Complex.exp (∑ i ∈ LambertDigits.Binary.poissonColumnWindow (Fin L) J,
      (CAPCircle.physicalRate t r L ψ i : ℂ) *
        (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * CAPCircle.physicalJump c
          (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) i) - 1))) atTop
      (𝓝 (LambertDigits.Digits.Laws.circleFourier ((d.cut sites k hk).circleMeasure r ψ) h)) := by
  rw [← d.capPhysicalLaw_eq_circleMeasure sites hprime k hk hr L hL hperiod ψ]
  apply LambertDigits.Binary.poissonColumnWindow_fourier_tendsto
  apply CAPCircle.physical_budget_summable d.two_le_c
  obtain ⟨b, hb⟩ := d.exists_capSourceWeight_denominator sites hprime k hk
  intro ξ
  exact ⟨b, hb ξ.val⟩

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.CAPCircle.physicalLaw_eq_circleMeasure
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.capPhysicalLaw_eq_circleMeasure
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.capPhysicalWindow_fourier_tendsto
