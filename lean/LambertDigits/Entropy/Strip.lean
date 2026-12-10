import LambertDigits.Pisot.Transfer.GeneralProjection
import LambertDigits.Pisot.Transfer.WeakTorusMean

/-!
# The finite independently shifted strip partition

The existing `unitStripIndex` construction is used with K=1.
The new estimate retains exponential decay of the stable part.
Every norm on real vectors is the existing maximum norm.
-/

noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Finset Filter MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology

namespace LambertDigits.Entropy

variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- The existing canonical circle lift in each coordinate. -/
def torusUnitLift (x : UnitAddTorus (Fin q)) : LambertDigits.Pisot.Transfer.UnitLiftCube q :=
  ⟨fun i => LambertDigits.Digits.Laws.circleRep (x i), fun i => LambertDigits.Digits.Laws.circleRep_mem (x i)⟩

theorem torusQuotient_torusUnitLift (x : UnitAddTorus (Fin q)) :
    LambertDigits.Pisot.Geometry.torusQuotient (torusUnitLift x).val = x := by
  funext i
  exact LambertDigits.Digits.Laws.coe_circleRep (x i)

theorem measurable_torusUnitLift_val :
    Measurable (fun x : UnitAddTorus (Fin q) => (torusUnitLift x).val) := by
  exact Measurable.of_eval (fun i =>
    LambertDigits.Digits.Laws.measurable_circleRep.comp (measurable_pi_apply i))

def stripAlphabetSize (D : PisotSpectralData A β) (r : ℕ) : ℕ :=
  LambertDigits.Pisot.Transfer.unitStripCount 1 ‖D.coordinate.toContinuousLinearMap‖ β r

/-- Strips are shifted by t in addition to the original cube placement.
That original cube placement is deliberately absent here. -/
def stripLabel (D : PisotSpectralData A β) (hβ : 1 < β) (r : ℕ)
    (t x : UnitAddTorus (Fin q)) : Fin (stripAlphabetSize D r) :=
  LambertDigits.Pisot.Transfer.unitStripIndex 1 ‖D.coordinate.toContinuousLinearMap‖ β r
    (le_trans zero_le_one hβ.le) D.coordinate
    (LambertDigits.Pisot.Transfer.linear_coordinate_bound_on_unitCube D.coordinate) (torusUnitLift (x - t))

theorem stripAlphabetSize_pos (D : PisotSpectralData A β) (r : ℕ) :
    0 < stripAlphabetSize D r := by
  unfold stripAlphabetSize LambertDigits.Pisot.Transfer.unitStripCount
  omega

theorem stripLabel_sub (D : PisotSpectralData A β) (hβ : 1 < β)
    (r : ℕ) (t x : UnitAddTorus (Fin q)) :
    stripLabel D hβ r t x = stripLabel D hβ r 0 (x - t) := by
  apply Fin.ext
  simp only [stripLabel, sub_zero]

theorem measurable_stripLabel (D : PisotSpectralData A β) (hβ : 1 < β) (r : ℕ) :
    Measurable (fun p : UnitAddTorus (Fin q) × UnitAddTorus (Fin q) =>
      stripLabel D hβ r p.1 p.2) := by
  have hU : Measurable (fun p : UnitAddTorus (Fin q) × UnitAddTorus (Fin q) =>
      (torusUnitLift (p.2 - p.1)).val) :=
    measurable_torusUnitLift_val.comp (measurable_snd.sub measurable_fst)
  have hL : Measurable (fun p : UnitAddTorus (Fin q) × UnitAddTorus (Fin q) =>
      D.coordinate (torusUnitLift (p.2 - p.1)).val) :=
    D.coordinate.toContinuousLinearMap.continuous.measurable.comp hU
  have hfloor : Measurable
      (fun p : UnitAddTorus (Fin q) × UnitAddTorus (Fin q) =>
        ⌊(1 : ℝ) * β ^ r * (D.coordinate (torusUnitLift (p.2 - p.1)).val +
          ‖D.coordinate.toContinuousLinearMap‖)⌋₊) :=
    (measurable_const.mul (hL.add_const _)).nat_floor
  apply measurable_to_countable'
  intro a
  have hset :
      {p : UnitAddTorus (Fin q) × UnitAddTorus (Fin q) | stripLabel D hβ r p.1 p.2 = a} =
      {p | ⌊(1 : ℝ) * β ^ r * (D.coordinate (torusUnitLift (p.2 - p.1)).val +
        ‖D.coordinate.toContinuousLinearMap‖)⌋₊ = a.val} := by
    ext p
    simpa only [Set.mem_setOf_eq, stripLabel, LambertDigits.Pisot.Transfer.unitStripIndex, Nat.cast_one]
      using (Fin.ext_iff (a := stripLabel D hβ r p.1 p.2) (b := a))
  change MeasurableSet {p : UnitAddTorus (Fin q) × UnitAddTorus (Fin q) |
    stripLabel D hβ r p.1 p.2 = a}
  rw [hset]
  exact measurableSet_eq_fun hfloor measurable_const

theorem measurable_stripLabel_point (D : PisotSpectralData A β) (hβ : 1 < β)
    (r : ℕ) (t : UnitAddTorus (Fin q)) :
    Measurable (stripLabel D hβ r t) := by
  have ht : Measurable (fun x : UnitAddTorus (Fin q) => (t, x)) :=
    measurable_const.prodMk measurable_id
  have hh := (measurable_stripLabel D hβ r).comp ht
  exact hh

theorem stripAlphabetSize_le (D : PisotSpectralData A β) (hβ : 1 < β) (r : ℕ) :
    (stripAlphabetSize D r : ℝ) ≤
      (2 * ‖D.coordinate.toContinuousLinearMap‖ + 1) * β ^ r := by
  have hβ0 : 0 ≤ β := le_trans zero_le_one hβ.le
  have hfloor := Nat.floor_le
    (show 0 ≤ 2 * (1 : ℝ) * ‖D.coordinate.toContinuousLinearMap‖ * β ^ r by positivity)
  have hpow : 1 ≤ β ^ r := one_le_pow₀ hβ.le
  dsimp [stripAlphabetSize, LambertDigits.Pisot.Transfer.unitStripCount]
  push_cast
  nlinarith

/-- The unabridged version of the existing orbit-difference bound with decay. -/
theorem realMatrixOrbit_split_sub_decay (D : PisotSpectralData A β) (hβ : 0 ≤ β)
    (x y : Fin q → ℝ) (k : ℕ) :
    ‖realMatrixOrbit A x k - realMatrixOrbit A y k‖ ≤
      |D.coordinate x - D.coordinate y| * β ^ k * ‖D.eigenvector‖ +
        D.bound * D.rho ^ k * ‖x - y‖ := by
  have hdiff : realMatrixOrbit A x k - realMatrixOrbit A y k =
      realMatrixOrbit A (x - y) k := (map_sub (realMatrixMap A ^ k) x y).symm
  rw [hdiff, D.orbit_split]
  calc
    _ ≤ ‖β ^ k • D.expandingProjection (x - y)‖ +
        ‖realMatrixOrbit A (D.stableProjection (x - y)) k‖ := norm_add_le _ _
    _ = |D.coordinate x - D.coordinate y| * β ^ k * ‖D.eigenvector‖ +
        ‖realMatrixOrbit A (D.stableProjection (x - y)) k‖ := by
      have hnorm : ‖D.expandingProjection (x - y)‖ =
          |D.coordinate x - D.coordinate y| * ‖D.eigenvector‖ := by
        change ‖D.coordinate (x - y) • D.eigenvector‖ = _
        rw [map_sub, norm_smul, Real.norm_eq_abs]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hβ k), hnorm]
      ring
    _ ≤ _ := add_le_add le_rfl (D.stableProjection_decay (x - y) k)

/-- A real lift of the original point, adapted to the shifted cell. -/
def stripPointLift (t x : UnitAddTorus (Fin q)) : Fin q → ℝ :=
  (torusUnitLift t).val + (torusUnitLift (x - t)).val

theorem torusQuotient_stripPointLift (t x : UnitAddTorus (Fin q)) :
    LambertDigits.Pisot.Geometry.torusQuotient (stripPointLift t x) = x := by
  funext i
  change (((torusUnitLift t).val i + (torusUnitLift (x - t)).val i : ℝ) : UnitAddCircle) = x i
  rw [AddCircle.coe_add]
  change ((LambertDigits.Digits.Laws.circleRep (t i) : ℝ) : UnitAddCircle) +
    ((LambertDigits.Digits.Laws.circleRep (x i - t i) : ℝ) : UnitAddCircle) = x i
  rw [LambertDigits.Digits.Laws.coe_circleRep, LambertDigits.Digits.Laws.coe_circleRep]
  abel

theorem measurable_stripPointLift (t : UnitAddTorus (Fin q)) :
    Measurable (stripPointLift t) :=
  measurable_const.add (measurable_torusUnitLift_val.comp (measurable_id.sub_const t))

theorem stripLabel_coordinate_sub_lt (D : PisotSpectralData A β) (hβ : 1 < β)
    (r : ℕ) (t x y : UnitAddTorus (Fin q))
    (h : stripLabel D hβ r t x = stripLabel D hβ r t y) :
    |D.coordinate (stripPointLift t x) - D.coordinate (stripPointLift t y)| <
      (β ^ r)⁻¹ := by
  have hh := LambertDigits.Pisot.Transfer.unitStripIndex_coordinate_sub_lt 1 (by decide)
    ‖D.coordinate.toContinuousLinearMap‖ β (lt_trans zero_lt_one hβ) r D.coordinate
    (LambertDigits.Pisot.Transfer.linear_coordinate_bound_on_unitCube D.coordinate)
    (torusUnitLift (x - t)) (torusUnitLift (y - t)) h
  simpa only [stripPointLift, map_add, add_sub_add_left_eq_sub,
    Nat.cast_one, one_mul, one_div] using hh

theorem stripPointLift_sub_norm_le (t x y : UnitAddTorus (Fin q)) :
    ‖stripPointLift t x - stripPointLift t y‖ ≤ 1 := by
  have hgrid : LambertDigits.Pisot.Transfer.unitGridIndex 1 (by decide) (torusUnitLift (x - t)) =
      LambertDigits.Pisot.Transfer.unitGridIndex 1 (by decide) (torusUnitLift (y - t)) := Subsingleton.elim _ _
  have hh := LambertDigits.Pisot.Transfer.unitGridIndex_norm_sub_lt 1 (by decide)
    (torusUnitLift (x - t)) (torusUnitLift (y - t)) hgrid
  simpa only [stripPointLift, add_sub_add_left_eq_sub, Nat.cast_one, div_one] using hh.le

/-- The concrete cell-oscillation bound at every time, including k≥r. -/
theorem stripLabel_orbit_dist_le (D : PisotSpectralData A β) (hβ : 1 < β)
    (r : ℕ) (t x y : UnitAddTorus (Fin q))
    (h : stripLabel D hβ r t x = stripLabel D hβ r t y) (k : ℕ) :
    ‖realMatrixOrbit A (stripPointLift t x) k -
        realMatrixOrbit A (stripPointLift t y) k‖ ≤
      (β ^ r)⁻¹ * β ^ k * ‖D.eigenvector‖ + D.bound * D.rho ^ k := by
  calc
    _ ≤ |D.coordinate (stripPointLift t x) - D.coordinate (stripPointLift t y)| *
        β ^ k * ‖D.eigenvector‖ + D.bound * D.rho ^ k *
          ‖stripPointLift t x - stripPointLift t y‖ :=
      realMatrixOrbit_split_sub_decay D (le_trans zero_le_one hβ.le) _ _ k
    _ ≤ (β ^ r)⁻¹ * β ^ k * ‖D.eigenvector‖ + D.bound * D.rho ^ k * 1 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (stripLabel_coordinate_sub_lt D hβ r t x y h).le
            (pow_nonneg (le_trans zero_le_one hβ.le) k)) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (stripPointLift_sub_norm_le t x y)
          (mul_nonneg D.bound_nonneg (pow_nonneg D.rho_pos.le k))
    _ = _ := by ring

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.measurable_stripLabel
#print axioms LambertDigits.Entropy.stripAlphabetSize_le
#print axioms LambertDigits.Entropy.stripLabel_orbit_dist_le
