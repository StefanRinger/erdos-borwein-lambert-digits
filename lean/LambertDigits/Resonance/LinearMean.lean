import LambertDigits.Resonance.LinearGlobal
import LambertDigits.Resonance.LinearSites
import LambertDigits.Resonance.CoverageScore

/-! # Summing the selected counts in the original coupling -/

noncomputable section
open Filter Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Averages

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}
  (C : ModelData d) (Y : ℕ) (P : SelectionParameters 2)

def meanCount : ℝ :=
  ∑ r : C.Dilation Y, ∑ c : ↥(C.actualCellNumbers Y P), cellMean C Y P (r, c)

private theorem sum_row (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (r : C.Dilation Y) :
    (∑ c : ↥(C.actualCellNumbers Y P), cellMean C Y P (r, c)) =
      uniformMean (fun s : Fin (C.Q Y) => ∑' z : ℕ × C.Source Y, C.coupling Y s z *
        (rowCount C Y s (C.remainder Y s z.1) P z.2 r : ℝ)) := by
  unfold cellMean
  rw [← uniformMean_sum]
  congr 1
  funext s
  let f := fun (c : ↥(C.actualCellNumbers Y P)) (z : ℕ × C.Source Y) =>
    cellCount C Y s (C.remainder Y s z.1) P z.2 (r, c)
  have hs (c) (_ : c ∈ univ) : Summable (fun z => C.coupling Y s z * (f c z : ℝ)) := by
    apply coverage_summable_bounded_nat (C.coupling_nonneg Y s hQ hN)
      (C.coupling_hasSum Y s hQ hN).summable _ (C.J Y)
    intro z
    exact (single_le_sum (f := fun i => f i z) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans
      (rowCount_le C Y s (C.remainder Y s z.1) P z.2 r)
  rw [← Summable.tsum_finsetSum hs]
  simp only [rowCount, Nat.cast_sum, mul_sum, f]

theorem meanScore_eq (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) (B : ℕ)
    (θ : ℕ → ℝ) (params : ℕ → SelectionParameters 2)
    (hQ : 0 < (masked d B θ).Q Y) (hN : 2 * (masked d B θ).Q Y ≤ (masked d B θ).scale Y) :
    (paperData d B θ (pivot d B θ params)).meanScore Y =
      meanCount (masked d B θ) Y (params Y) * Real.log (1 / θ Y) := by
  rw [Grid.score_eq (paperData d B θ (pivot d B θ params)) Y hQ hN]
  refine congrArg (· * Real.log (1 / θ Y)) ?_
  apply sum_congr rfl
  intro r _
  refine Eq.trans ?_ (sum_row (masked d B θ) Y (params Y) hQ hN r).symm
  unfold Grid.rowAverage
  congr 1
  funext s
  apply tsum_congr
  intro z
  let M := masked d B θ
  exact congrArg (fun v : Fin (M.J Y + 1) => M.coupling Y s z * ((v : ℕ) : ℝ))
    (congrFun (pivot_eq d B θ Y s (M.remainder Y s z.1) params z.2) r)

theorem meanCount_lower (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) {base cost : ℝ} (hcost : 0 ≤ cost)
    (hcell : ∀ r : C.Dilation Y, ∀ c : ↥(C.actualCellNumbers Y P),
      base - cost * (cellWindowLength P.angle (P.effectiveMean (C.mean Y))
        (P.center P.pivot) P.H c : ℝ) ≤ cellMean C Y P (r, c)) :
    (Fintype.card (C.Dilation Y) : ℝ) *
      ((Fintype.card ↥(C.actualCellNumbers Y P) : ℝ) * base - cost * C.L Y) ≤
      meanCount C Y P := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro r _
  have h := sum_le_sum (s := univ) (fun c _ => hcell r c)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum, ← Nat.cast_sum] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (C.sum_actual_cellWindowLength_le Y P hangle htotal hH)) hcost) _).trans h

end LambertDigits.Resonance.Lattice.Linear
