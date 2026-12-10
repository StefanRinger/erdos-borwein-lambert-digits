import LambertDigits.Resonance.CoverageMean

/-! # Summing the lower count under the original coupling -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Grid
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Averages

variable (P : Grid) {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a}
  (C : ModelData d) (Y : ℕ)

abbrev Count := ℕ → C.Dilation Y → ℤ → ℕ × C.Source Y → ℕ

def cellAverage (f : Count C Y) (r : C.Dilation Y) (u : ℤ) : ℝ :=
  uniformMean (fun s : Fin (C.Q Y) => ∑' z, C.coupling Y s z * (f s r u z : ℝ))

def rowAverage (r : C.Dilation Y) : ℝ :=
  uniformMean (fun s : Fin (C.Q Y) => ∑' z, C.coupling Y s z *
    ((C.pivotCounts Y s (C.remainder Y s z.1) z.2 r : ℕ) : ℝ))

theorem score_eq (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y) :
    C.meanScore Y = (∑ r, rowAverage C Y r) * log (1 / C.theta Y) := by
  let F := fun (r : C.Dilation Y) (s : ℕ) (z : ℕ × C.Source Y) => C.coupling Y s z *
    ((C.pivotCounts Y s (C.remainder Y s z.1) z.2 r : ℕ) : ℝ)
  have hi (s : ℕ) (r : C.Dilation Y) : Summable (F r s) :=
    coverage_summable_bounded_nat (C.coupling_nonneg Y s hQ hN)
      (C.coupling_hasSum Y s hQ hN).summable
      (fun z => (C.pivotCounts Y s (C.remainder Y s z.1) z.2 r : ℕ)) (C.J Y)
      (fun z => Nat.le_of_lt_succ (C.pivotCounts Y s (C.remainder Y s z.1) z.2 r).isLt)
  have he (s : ℕ) : C.expectedScore Y s =
      (∑ r, ∑' z, F r s z) * log (1 / C.theta Y) := by
    unfold ModelData.expectedScore ModelData.score
    simp_rw [← mul_assoc, tsum_mul_right, mul_sum]
    rw [Summable.tsum_finsetSum (fun r _ => hi s r)]
  unfold ModelData.meanScore
  simp_rw [he]
  rw [← sum_mul, mul_div_right_comm, ← uniformMean_fin_eq_range
    (fun s => ∑ r, ∑' z, F r s z) (C.Q Y), uniformMean_sum]
  rfl

theorem rowAverage_le_of_cells (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (f : Count C Y) (r : C.Dilation Y)
    (hb : ∀ s u z, f s r u z ≤ P.blocks)
    (hdom : ∀ s ∈ range (C.Q Y), ∀ z : ℕ × C.Source Y,
      (∑ u ∈ P.cells (C.L Y), f s r u z) ≤
        (C.pivotCounts Y s (C.remainder Y s z.1) z.2 r : ℕ)) :
    (∑ u ∈ P.cells (C.L Y), cellAverage C Y f r u) ≤ rowAverage C Y r := by
  unfold cellAverage rowAverage
  rw [← uniformMean_sum]
  unfold uniformMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro s _
  have hp := C.coupling_nonneg Y s hQ hN
  have hs := (C.coupling_hasSum Y s hQ hN).summable
  have hi (u : ℤ) (_ : u ∈ P.cells (C.L Y)) :
      Summable (fun z => C.coupling Y s z * (f s r u z : ℝ)) :=
    coverage_summable_bounded_nat hp hs _ P.blocks (hb s u)
  rw [← Summable.tsum_finsetSum hi]
  apply Summable.tsum_le_tsum _ (summable_sum hi)
    (coverage_summable_bounded_nat hp hs
      (fun z => (C.pivotCounts Y s (C.remainder Y s z.1) z.2 r : ℕ)) (C.J Y)
      (fun z => Nat.le_of_lt_succ (C.pivotCounts Y s (C.remainder Y s z.1) z.2 r).isLt))
  intro z
  rw [← mul_sum, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hdom s (mem_range.mpr s.isLt) z)) (hp z)

theorem mean_lower (h : P.Valid) (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (f : Count C Y)
    (hb : ∀ s r u z, f s r u z ≤ P.blocks)
    (hdom : ∀ s ∈ range (C.Q Y), ∀ z : ℕ × C.Source Y, ∀ r,
      (∑ u ∈ P.cells (C.L Y), f s r u z) ≤
        (C.pivotCounts Y s (C.remainder Y s z.1) z.2 r : ℕ))
    {base cost : ℝ} (hcost : 0 ≤ cost)
    (hcell : ∀ r, ∀ u ∈ P.cells (C.L Y),
      base - cost * P.length u ≤ cellAverage C Y f r u) :
    (Fintype.card (C.Dilation Y) : ℝ) *
      (((P.cells (C.L Y)).card : ℝ) * base - cost * C.L Y) ≤ ∑ r, rowAverage C Y r := by
  have hlen : (∑ u ∈ P.cells (C.L Y), (P.length u : ℝ)) ≤ C.L Y := by
    exact_mod_cast P.sum_length_le h (C.L Y)
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro r _
  refine le_trans ?_ (P.rowAverage_le_of_cells C Y hQ hN f r
    (fun s => hb s r) (fun s hs z => hdom s hs z r))
  have hs := sum_le_sum (hcell r)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hlen hcost) _).trans hs

end LambertDigits.Resonance.Lattice.Grid
