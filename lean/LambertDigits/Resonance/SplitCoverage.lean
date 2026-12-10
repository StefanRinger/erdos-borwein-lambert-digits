import LambertDigits.Resonance.SplitSelection
import LambertDigits.Resonance.CoverageSelection

/-! # Lower estimates before the membership mask and comparison with the selected rows -/

noncomputable section
open Finset Real
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice.SplitPoisson

variable {J R : ℕ} {μ : Fin 2 → ℝ} {P : Grid} {D : Parameters}
  {center : Fin 2 → ℤ}

def hitConstant (t : ℕ) : ℝ := min (fixedRadiusPoissonConstant 4 / (8 * (t : ℝ))) 1

theorem hit_pos {t : ℕ} (ht : 0 < t) : 0 < hitConstant t :=
  lt_min (div_pos (fixedRadiusPoissonConstant_pos 4) (by positivity)) zero_lt_one

structure Fits (P : Grid) (D : Parameters) (μ : Fin 2 → ℝ) (center : Fin 2 → ℤ) : Prop where
  valid : P.Valid
  left : μ 0 = D.a
  right : μ 1 = D.b
  width : (P.L₀ : ℝ) = D.L
  stretch : P.t ≤ P.L₀
  lower : sqrt (μ 0 + μ 1) / 2 ≤ P.H
  upper : (P.H : ℝ) ≤ sqrt (μ 0 + μ 1)
  mean : P.M = P.t * (μ 0 + μ 1 + ((∑ i, center i : ℤ) : ℝ))

def cards (P : Grid) (μ : Fin 2 → ℝ) (center : Fin 2 → ℤ) :=
  modelCard μ P.t P.r P.L₀ (∑ i, center i)

theorem hits (h : Fits P D μ center) (hc : D.c = fixedRadiusPoissonConstant 4) :
    P.Hits μ (cards P μ center) (fun _ => Set.univ) (hitConstant P.t) := by
  intro u j hl hu
  rw [h.mean] at hl hu
  have hm := means_nonneg D h.left h.right
  constructor
  · intro i hi
    have hH : 0 ≤ (P.H : ℝ) := Nat.cast_nonneg _
    refine le_trans ?_ (modelBottom_mass D h.left h.right h.width h.valid.ht h.stretch
      h.valid.hk.le h.upper h.lower hl hu (P.block_le h.valid hi))
    rw [hc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Nat.cast_nonneg _)) hH
  · change hitConstant P.t ≤ weightedEventMass (poissonProductWeight μ) Set.univ
    rw [weightedEventMass_univ, (hasSum_poissonProductWeight hm).tsum_eq]
    exact min_le_right _ _

theorem height_shift (P : Grid) (w : PaperRestRecord 2 R) (j z : ℕ)
    (hw : ∀ i, |((w.outsideClassCount i : ℤ) - center i)| ≤ (P.L₀ : ℤ)) :
    |(cardSize P.t P.r (outsideSum w) j z : ℝ) -
      (cardSize P.t P.r (∑ i, center i) j z : ℝ)| ≤ 2 * (P.t : ℝ) * P.L₀ := by
  have hd : |outsideSum w - ∑ i, center i| ≤ 2 * (P.L₀ : ℤ) := by
    rw [Fin.sum_univ_two, outsideSum]
    obtain ⟨ha, hb⟩ := abs_le.mp (hw 0)
    obtain ⟨hc, hd⟩ := abs_le.mp (hw 1)
    rw [abs_le]; omega
  have hd' : |(outsideSum w : ℝ) - ((∑ i, center i : ℤ) : ℝ)| ≤ 2 * P.L₀ := by
    exact_mod_cast hd
  rw [show (cardSize P.t P.r (outsideSum w) j z : ℝ) -
      (cardSize P.t P.r (∑ i, center i) j z : ℝ) =
      P.t * ((outsideSum w : ℝ) - ((∑ i, center i : ℤ) : ℝ)) by
        unfold cardSize; push_cast; ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _)).trans
  exact le_of_eq (by ring)

theorem model_central (h : Fits P D μ center) {u : ℤ} {i j z : ℕ}
    (hj : P.b u ≤ P.M - (j : ℝ) * P.r ∧ P.M - (j : ℝ) * P.r < P.b u + P.H)
    (hi : i ∈ range P.blocks)
    (hb : some (cardSize P.t P.r (∑ i, center i) j z) ∈
      modelBottom (P.b u) P.k P.t P.L₀ i) :
    |(z : ℝ) - (D.a + D.b)| ≤ 4 * sqrt (D.a + D.b) := by
  let α := (P.t : ℝ) * ((∑ i, center i : ℤ) : ℝ) - (j : ℝ) * P.r
  have hr := P.trimmed_bottom hb (n := cardSize P.t P.r (∑ i, center i) j z)
    (by rw [sub_self, abs_zero]; positivity)
  have he : (cardSize P.t P.r (∑ i, center i) j z : ℝ) = P.t * (z : ℝ) + α := by
    unfold α cardSize
    push_cast
    ring
  rw [he] at hr
  have hs : P.M - (j : ℝ) * P.r = (P.t : ℝ) * (D.a + D.b) + α := by
    rw [h.mean, h.left, h.right]
    dsimp [α]
    ring
  rw [hs] at hj
  have hH := h.upper
  rw [h.left, h.right] at hH
  refine (same_cell h.valid.ht D.hab hH hj.1 hj.2 ?_ ?_).2
  · exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (P.step_pos h.valid).le)).trans hr.1
  · exact (lt_add_of_pos_right _ h.valid.hk).trans
      (realBottom_upper_guard h.valid.hk.le P.width_nonneg (P.blocks_le h.valid) hi hr)

theorem row_dominates (h : Fits P D μ center)
    (s d L : ℕ) (W : Position J → PaperRestRecord 2 R)
    (x : Source (Position J)) :
    (∑ u ∈ P.cells L, P.modelCount u (P.members s d u W center)
      (cards P μ center) (fun _ => Set.univ) x) ≤
      (row P D s d W center (shape D x) L).card := by
  rw [row_card P D s d W center _ h.valid]
  apply sum_le_sum
  intro u _
  apply P.modelCount_le_occupied
  intro j hj n he i hi hb
  change modelCard μ P.t P.r P.L₀ (∑ i, center i) j (vector x j) = some n at he
  rw [modelCard_eq h.left h.right h.width] at he
  change (shape D x j).map _ = some n at he
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp he
  have hw := (P.window_spec J u j).mp (mem_filter.mp (P.members_base hj)).1
  refine ⟨mem_filter.mpr ⟨hj, z, hz, model_central h hw hi hb⟩, ?_⟩
  unfold height
  rw [hz, Option.getD_some]
  exact height_shift P (W j) j z (mem_filter.mp hj).2.2

end LambertDigits.Resonance.Lattice.SplitPoisson
