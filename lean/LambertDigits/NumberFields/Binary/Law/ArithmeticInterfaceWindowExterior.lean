import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowFullSources
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowDeletion
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceExteriorRates

/-! # Exterior costs of the full active proxy vectors

The physical exterior height is projected to ceil(z/r). Each integer
height has at most r physical subcells; this factor cancels against
the actual physical cell count r*J. The previously established
exterior-source mean is therefore reused unchanged.
-/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField

theorem projected_count_le {r x₀ ell : ℕ} (hr : 0 < r)
    (P B : ℕ → Prop) (hmap : ∀ z ∈ Ioc (r * x₀) (r * ell), P z → B (coverIndex r z)) :
    ((Ioc (r * x₀) (r * ell)).filter P).card ≤ r * ((Ioc x₀ ell).filter B).card := by
  let T := ((Ioc x₀ ell).filter B) ×ˢ range r
  have ht : (((Ioc (r * x₀) (r * ell)).filter P).card) ≤ T.card := by
    apply card_le_card_of_injOn (fun z => (coverIndex r z, remainderShift r z))
    · intro z hz
      have hzI := mem_Ioc.mp (mem_filter.mp hz).1
      have hrR : (0 : ℝ) < r := by exact_mod_cast hr
      have hl : x₀ < coverIndex r z := by
        apply Nat.lt_ceil.mpr
        rw [lt_div_iff₀ hrR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hzI.1 : x₀ * r < z)
      have hu : coverIndex r z ≤ ell := by
        apply Nat.ceil_le.mpr
        rw [div_le_iff₀ hrR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hzI.2 : z ≤ ell * r)
      exact mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hl, hu⟩, hmap z (mem_filter.mp hz).1 (mem_filter.mp hz).2⟩,
        mem_range.mpr (remainder_shift_lt hr z)⟩
    · intro z hz z' hz' he
      have hh := congrArg Prod.fst he
      have hρ := congrArg Prod.snd he
      have h1 := mul_cover_index_eq_remainder_shift hr (Nat.ModEq.refl z)
      have h2 := mul_cover_index_eq_remainder_shift hr (Nat.ModEq.refl z')
      change coverIndex r z = coverIndex r z' at hh
      change remainderShift r z = remainderShift r z' at hρ
      rw [hh, hρ] at h1
      omega
  simpa only [T, card_product, card_range, Nat.mul_comm] using ht

variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem outsideHit_projects (r : ℕ) (hr : 0 < r)
    (hU : ∀ q : ℕ, 0 < q → d.unitMark q ≠ 0) {m len z : ℕ} (hz : 0 < z)
    (h : outsideHit d r m len z) :
    PartiallyActiveEmptyField.outerHit d r m len (coverIndex r z) := by
  obtain ⟨q, hq, hnot, hh⟩ := h
  have hm : m < q := by
    have hE : (0 : ℤ) ≤ d.exponent q := by positivity
    have hrI : (0 : ℤ) < r := by exact_mod_cast hr
    have hzI : (0 : ℤ) < z := by exact_mod_cast hz
    unfold physicalHeight at hh
    by_contra hbad
    have hqm : (q : ℤ) ≤ m := by exact_mod_cast Nat.le_of_not_gt hbad
    have hmul := mul_le_mul_of_nonneg_left hqm hrI.le
    linarith
  have hland : z + d.exponent (m + (q - m)) = r * (q - m) := by
    have hqm : m + (q - m) = q := Nat.add_sub_of_le hm.le
    rw [hqm]
    unfold physicalHeight at hh
    have hc : (z : ℤ) + d.exponent q = (r : ℤ) * (q - m : ℕ) := by
      rw [Nat.cast_sub hm.le]
      nlinarith
    exact_mod_cast hc
  have hheight := d.height_of_physical_landing hr hland
  refine ⟨q, hq, hnot, hU q hq, ?_⟩
  simpa only [Nat.add_sub_of_le hm.le] using hheight

theorem outsideCells_ratio_le (r C : ℕ) (hr : 0 < r)
    (hU : ∀ q : ℕ, 0 < q → d.unitMark q ≠ 0) (Y η : ℝ) (n : ℕ) :
    ((outsideCells d r C Y η n).card : ℝ) / cellCount r C Y η ≤
      PartiallyActiveEmptyField.outerCellTest d r C Y η n := by
  have hc : ((outsideCells d r C Y η n).card : ℝ) =
      ∑ a ∈ words Y η, ∑ z ∈ Ioc (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y),
        if outsideHit d r (coverIndex a n) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) z
        then (1 : ℝ) else 0 := by
    simp only [outsideCells, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact PartiallyActiveClassField.sum_physicalCell r C Y η
      (fun az => if outsideHit d r (coverIndex az.1 n)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) az.2 then (1 : ℝ) else 0)
  have hnumer : ((outsideCells d r C Y η n).card : ℝ) ≤
      r * ∑ az ∈ cells (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y),
        if PartiallyActiveEmptyField.outerHit d r (coverIndex az.1 n)
          (LambertDigits.Additive.Model.TameParameters.LPrime C Y) az.2 then (1 : ℝ) else 0 := by
    rw [hc, cells, sum_product, mul_sum]
    apply sum_le_sum
    intro a ha
    have hh := projected_count_le (x₀ := LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell := ell Y) hr
      (outsideHit d r (coverIndex a n) (LambertDigits.Additive.Model.TameParameters.LPrime C Y))
      (PartiallyActiveEmptyField.outerHit d r (coverIndex a n) (LambertDigits.Additive.Model.TameParameters.LPrime C Y))
      (fun z hz hzP => outsideHit_projects d r hr hU
        (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hz).1) hzP)
    have hhR := (Nat.cast_le (α := ℝ)).mpr hh
    simpa only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Nat.cast_mul] using hhR
  apply (div_le_div_of_nonneg_right hnumer (Nat.cast_nonneg _)).trans_eq
  rw [PartiallyActiveClassField.physical_cellCount, Nat.cast_mul,
    mul_div_mul_left _ _ (by exact_mod_cast hr.ne' : (r : ℝ) ≠ 0)]
  rfl

def outsideMean (r C L : ℕ) (hL : 0 < L) (Y η : ℝ) (R : ℕ)
    (Psi : (Fin (R * L) → ℕ) → ℂ) : ℝ :=
  PartiallyActiveEmptyField.sampleMean Y (outsideWindowError d r C L hL Y η R Psi)

theorem outsideMean_le (r C L : ℕ) (hr : 0 < r) (hL : 0 < L)
    (hU : ∀ q : ℕ, 0 < q → d.unitMark q ≠ 0) (Y η : ℝ)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < cellCount r C Y η)
    (hwide : 2 * R ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (Psi : (Fin (R * L) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y) :
    outsideMean d r C L hL Y η R Psi ≤ 4 * R * PartiallyActiveEmptyField.outerMean d r C Y η := by
  have hh := PartiallyActiveEmptyField.sampleMean_mono Y (fun s n hn =>
    (outsideWindowError_le d r C L hL Y η R hR hJ hwide Psi hPsi s n
      (mem_filter.mp hn).2 hdQ hdQL).trans
        (show 4 * (R : ℝ) * (outsideCells d r C Y η n).card / cellCount r C Y η ≤
          4 * R * PartiallyActiveEmptyField.outerCellTest d r C Y η n by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (outsideCells_ratio_le d r C hr hU Y η n) (by positivity)))
  change outsideMean d r C L hL Y η R Psi ≤ _ at hh
  apply hh.trans_eq
  rw [PartiallyActiveEmptyField.sampleMean_source]
  unfold PartiallyActiveEmptyField.outerMean
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  ring

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
