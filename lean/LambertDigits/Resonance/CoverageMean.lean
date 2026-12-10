import LambertDigits.Resonance.CoverageWindows
import LambertDigits.Resonance.CoverageMask

/-! # Averaging over the arithmetic bases of the lattice cells -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Averages

namespace Grid
variable (P : Grid)

theorem reserve_le (h : P.Valid) (hr : 2 * P.r ≤ P.H) (u : ℤ)
    {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hτ : P.threshold = c / (16 * P.r) * ρ * P.H) :
    4 * P.threshold ≤ ((P.length u : ℝ) * ρ / 2) * c := by
  have hr' : (0 : ℝ) < P.r := Nat.cast_pos.mpr h.hr
  rw [hτ]
  calc
    _ = ((P.H : ℝ) / (2 * P.r)) * (ρ * c) / 2 := by field_simp; ring
    _ ≤ (P.length u : ℝ) * (ρ * c) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (P.length_lower h hr u)
        (mul_pos hρ hc).le) (by norm_num)
    _ = _ := by ring

theorem coverage_mean {D Q d L J : ℕ} {u : ℤ} {c ρ pout : ℝ}
    (h : P.Valid) (hr : 2 * P.r ≤ P.H) (hu : u ∈ P.cells L) (hJ : L ≤ J)
    (hd : 0 < d) (hQ : 0 < Q) (hdiv : d * roughPeriod D ∣ Q)
    (hc : 0 < c) (hρ : 0 < ρ) (hD : roughDensity D = ρ) (hp : 0 ≤ pout)
    (hτ : P.threshold = c / (16 * P.r) * ρ * P.H)
    (V : Fin Q → ℝ) (hV : ∀ s, 0 ≤ V s)
    (hcover : ∀ s : Fin Q, let n : ℝ := (P.base J D s d u).card
      let I : ℝ := P.blocks
      4 * P.threshold ≤ n * c →
      I * (1 - exp (-(n * P.L₀ * c / P.H)) - 4 / (n * c)) -
        (1 + I / P.threshold) * n * pout ≤ V s) :
    (P.blocks : ℝ) * (1 - fullCoverageModelLoss P.r c ρ P.H P.L₀) -
      (1 + (P.blocks : ℝ) / P.threshold) * ((P.length u : ℝ) * ρ) * pout ≤ uniformMean V := by
  let : NeZero Q := ⟨hQ.ne'⟩
  let K : ℝ := P.length u
  let n := fun s : Fin Q => ((P.base J D s d u).card : ℝ)
  have hk := P.length_pos h hr u
  have hK : 0 < K := Nat.cast_pos.mpr hk
  have hn : uniformMean n = K * ρ := by
    dsimp only [n]
    simp_rw [P.base_card h hJ D _ d hu]
    rw [actual_rough_count_mean hd hQ hdiv, hD]
  have hb : uniformMean (fun s => if n s < (3/5 : ℝ) * (K * ρ) then (1 : ℝ) else 0)
      ≤ 7 / (K * ρ) := by
    dsimp only [n]
    simp_rw [P.base_card h hJ D _ d hu]
    have hh := actual_rough_count_three_fifths_probability hd hQ hdiv (P.start u) hk
    rw [hD, mul_assoc] at hh
    exact hh
  have ha := average_coverage_from_shortage n V
    (fun _ => Nat.cast_nonneg _) hV (mul_pos hK hρ) (Nat.cast_nonneg P.blocks)
    hc (Nat.cast_pos.mpr h.hH) (Nat.cast_nonneg P.L₀) h.hτ hp hn hb
    (fun s hs => hcover s ((P.reserve_le h hr u hc hρ hτ).trans
      (mul_le_mul_of_nonneg_right hs hc.le)))
  have hl := full_cell_model_loss_le (Nat.cast_pos.mpr h.hr) hc hρ
    (Nat.cast_pos.mpr h.hH) (Nat.cast_nonneg P.L₀) (P.length_lower h hr u)
  refine le_trans ?_ ha
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  dsimp only [K]
  linarith only [hl]

end Grid
end LambertDigits.Resonance.Lattice
