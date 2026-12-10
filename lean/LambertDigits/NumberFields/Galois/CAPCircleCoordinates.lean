import LambertDigits.Binary.PureModel
import LambertDigits.Binary.PoissonWindow

/-! # Physical CAP windows and the exact bilateral change of coordinates -/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology NNReal Classical

namespace LambertDigits.NumberFields.Galois.CAPCircle
open LambertDigits.Binary

abbrev physicalIndex (L : ℕ) := ℤ × Fin L
abbrev pureIndex (r L : ℕ) := ℤ × Fin r × Fin L

def physicalRate (t r L ψ : ℕ) (i : physicalIndex L) : ℝ≥0 :=
  if Int.ModEq (t : ℤ) (i.1 + (r : ℤ) * ψ) ((r : ℤ) * i.2.val) then
    Real.toNNReal ((t : ℝ) / r / L) else 0

def physicalJump (c : ℕ) {L : ℕ} (w : Fin L → ℝ) (i : physicalIndex L) : ℝ :=
  w i.2 * (c : ℝ) ^ (-i.1)

def pureRate (t r L ψ : ℕ) (δ : Fin L → ℤ) (i : pureIndex r L) : ℝ≥0 :=
  if Int.ModEq (t : ℤ) ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1))
      (δ i.2.2 - (r : ℤ) * i.2.2.val) then Real.toNNReal ((t : ℝ) / r / L) else 0

def pureJump (c r : ℕ) {L : ℕ} (U : Fin L → ℤ) (i : pureIndex r L) : ℝ :=
  (U i.2.2 : ℝ) * (c : ℝ) ^ i.2.1.val * ((c ^ r : ℕ) : ℝ) ^ (-i.1)

def signedShift {L : ℕ} (δ : Fin L → ℤ) : physicalIndex L ≃ physicalIndex L where
  toFun i := (δ i.2 - i.1, i.2)
  invFun i := (δ i.2 - i.1, i.2)
  left_inv i := by simp
  right_inv i := by simp

def physicalToPure {r L : ℕ} (hr : 1 ≤ r) (δ : Fin L → ℤ) :
    physicalIndex L ≃ pureIndex r L :=
  (signedShift δ).trans ((Equiv.prodCongr (columnCoordinateEquiv hr).symm
    (Equiv.refl (Fin L))).trans (Equiv.prodAssoc ℤ (Fin r) (Fin L)))

theorem physicalToPure_label {r L : ℕ} (hr : 1 ≤ r) (δ : Fin L → ℤ)
    (i : physicalIndex L) : (physicalToPure hr δ i).2.2 = i.2 := rfl

theorem physicalToPure_coordinate {r L : ℕ} (hr : 1 ≤ r) (δ : Fin L → ℤ)
    (i : physicalIndex L) :
    ((physicalToPure hr δ i).2.1.val : ℤ) - (r : ℤ) * (physicalToPure hr δ i).1 =
      δ i.2 - i.1 := by
  have h := (columnCoordinateEquiv hr).apply_symm_apply (δ i.2 - i.1)
  rw [columnCoordinateEquiv_apply] at h
  exact h

theorem physicalRate_eq_pureRate {t r L : ℕ} (hr : 1 ≤ r) (ψ : ℕ)
    (δ : Fin L → ℤ) (i : physicalIndex L) :
    physicalRate t r L ψ i = pureRate t r L ψ δ (physicalToPure hr δ i) := by
  have hcoord := physicalToPure_coordinate hr δ i
  have hdiff :
      (δ i.2 - (r : ℤ) * i.2.val) -
        (((physicalToPure hr δ i).2.1.val : ℤ) -
          (r : ℤ) * ((ψ : ℤ) + (physicalToPure hr δ i).1)) =
      -(((r : ℤ) * i.2.val) - (i.1 + (r : ℤ) * ψ)) := by nlinarith
  have hmod : Int.ModEq (t : ℤ)
      (((physicalToPure hr δ i).2.1.val : ℤ) -
          (r : ℤ) * ((ψ : ℤ) + (physicalToPure hr δ i).1))
      (δ i.2 - (r : ℤ) * i.2.val) ↔
      Int.ModEq (t : ℤ) (i.1 + (r : ℤ) * ψ) ((r : ℤ) * i.2.val) := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, hdiff, dvd_neg]
  simp only [physicalRate, pureRate, physicalToPure_label, hmod]

theorem physicalJump_eq_pureJump {c r L : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r)
    (U δ : Fin L → ℤ) (i : physicalIndex L) :
    physicalJump c (fun ξ => (c : ℝ) ^ δ ξ * (U ξ : ℝ)) i =
      pureJump c r U (physicalToPure hr δ i) := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  rw [pureJump, physicalToPure_label, mul_assoc, baseJump_eq_coordinate hc,
    physicalToPure_coordinate]
  simp only [physicalJump, sub_eq_add_neg, zpow_add₀ hc0]
  ring

theorem physicalRate_le (t r L ψ : ℕ) (i : physicalIndex L) :
    (physicalRate t r L ψ i : ℝ) ≤ (t : ℝ) / r / L := by
  have h : 0 ≤ (t : ℝ) / r / L := by positivity
  unfold physicalRate
  split_ifs
  · rw [Real.coe_toNNReal _ h]
  · exact h

theorem physical_budget_summable {c L : ℕ} (hc : 2 ≤ c)
    (t r ψ : ℕ) (w : Fin L → ℝ)
    (hden : ∀ ξ, ∃ b : ℕ, ∃ z : ℤ, (c : ℝ) ^ b * w ξ = z) :
    Summable (fun i : physicalIndex L =>
      (physicalRate t r L ψ i : ℝ) * ‖(physicalJump c w i : UnitAddCircle)‖) := by
  have hs (ξ : Fin L) : Summable (fun j : ℤ =>
      ‖(physicalJump c w (j, ξ) : UnitAddCircle)‖) := by
    obtain ⟨b, z, hz⟩ := hden ξ
    obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (by omega : 1 < c) : (1 : ℝ) < c)).eventually_ge_atTop |w ξ|).exists
    convert (circleOrbitNorm_summable hc ⟨z, hz⟩ hM).comp_injective
      (Equiv.neg ℤ).injective using 1 <;>
      first | rfl | simp [Function.comp_def, circleOrbitNorm, physicalJump, mul_comm]
  have hall : Summable (fun i : Fin L × ℤ =>
      ‖(physicalJump c w (i.2, i.1) : UnitAddCircle)‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    exact ⟨hs, (hasSum_fintype _).summable⟩
  have hbase : Summable (fun i : physicalIndex L =>
      ‖(physicalJump c w i : UnitAddCircle)‖) := by
    convert hall.comp_injective (Equiv.prodComm ℤ (Fin L)).injective using 1 <;> rfl
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    (hbase.mul_left ((t : ℝ) / r / L))
  intro i
  exact mul_le_mul_of_nonneg_right (physicalRate_le t r L ψ i) (norm_nonneg _)

end LambertDigits.NumberFields.Galois.CAPCircle

#print axioms LambertDigits.NumberFields.Galois.CAPCircle.physicalRate_eq_pureRate
#print axioms LambertDigits.NumberFields.Galois.CAPCircle.physicalJump_eq_pureJump
#print axioms LambertDigits.NumberFields.Galois.CAPCircle.physical_budget_summable
