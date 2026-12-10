/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ProgressionPartition

namespace LambertDigits.Correlation.Construction.ComplexGraph

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset

/-- Paper: as:graph (Lemma E.9), a ceiling-length progression block covers the interval. -/
theorem ceilingProgressionBounds (l N : ℕ) (hl : 0 < l) (hN : 0 < N) (hlN : l ≤ N) :
    let K := (N + l - 1) / l
    0 < K ∧ N ≤ l * K ∧ l * K ≤ 2 * N := by
  dsimp only
  have hm := Nat.mod_lt (N + l - 1) hl
  have he := Nat.mod_add_div (N + l - 1) l
  have hu := Nat.mul_div_le (N + l - 1) l
  have hlo : N ≤ l * ((N + l - 1) / l) := by omega
  have hk : 0 < (N + l - 1) / l := Nat.div_pos (by omega) hl
  exact ⟨hk, hlo, by omega⟩

/-- Paper: as:graph (Lemma E.9), nonnegative moments on an initial subinterval. -/
theorem uniformAverage_enlargement (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    uniformAverage (fun n : Fin N => f n.val) ≤
      ((M : ℝ) / N) * uniformAverage (fun n : Fin M => f n.val) := by
  have hM : 0 < M := hN.trans_le hNM
  have hs : (∑ n ∈ range N, f n) ≤ ∑ n ∈ range M, f n :=
    sum_le_sum_of_subset_of_nonneg (range_mono hNM) (fun n _ _ => hf n)
  simp only [uniformAverage, Fintype.card_fin, Fin.sum_univ_eq_sum_range f]
  calc
    _ ≤ (∑ n ∈ range M, f n) / N :=
      div_le_div_of_nonneg_right hs (Nat.cast_nonneg N)
    _ = _ := by
      have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp

/-- Paper: as:graph (Lemma E.9), all residue-class bounds yield the full interval bound
with an absolute factor two, including a final incomplete progression block. -/
theorem uniformAverage_le_two_of_progressions (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (l N : ℕ) (hl : 0 < l) (hN : 0 < N) (hlN : l ≤ N) (B : ℝ)
    (hbound : ∀ b : Fin l,
      uniformAverage (fun x : Fin ((N + l - 1) / l) => f (b.val + l * x.val)) ≤ B) :
    uniformAverage (fun n : Fin N => f n.val) ≤ 2 * B := by
  let K := (N + l - 1) / l
  have hb := ceilingProgressionBounds l N hl hN hlN
  have hB : 0 ≤ B := by
    apply le_trans _ (hbound ⟨0, hl⟩)
    exact div_nonneg (sum_nonneg (fun x _ => hf _)) (Nat.cast_nonneg _)
  have hfull : uniformAverage (fun n : Fin (l * K) => f n.val) ≤ B :=
    uniformAverage_le_of_progressions f l K hl B hbound
  have hratio : ((l * K : ℕ) : ℝ) / N ≤ 2 := by
    apply (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
    exact_mod_cast hb.2.2
  calc
    _ ≤ (((l * K : ℕ) : ℝ) / N) *
        uniformAverage (fun n : Fin (l * K) => f n.val) :=
      uniformAverage_enlargement f hf N (l * K) hN hb.2.1
    _ ≤ (((l * K : ℕ) : ℝ) / N) * B :=
      mul_le_mul_of_nonneg_left hfull (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right hratio hB

#print axioms ceilingProgressionBounds
#print axioms uniformAverage_enlargement
#print axioms uniformAverage_le_two_of_progressions

end LambertDigits.Correlation.Construction.ComplexGraph
