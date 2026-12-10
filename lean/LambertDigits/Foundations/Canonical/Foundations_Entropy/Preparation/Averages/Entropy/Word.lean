import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Mixture
import Mathlib.Data.Fintype.BigOperators

/-! # The finite word-entropy lemma

Lemma in the finite `Sample` framework. The mean of the first `ℓ` shifted laws is
represented by `uniformExtension ℓ`. For each residue class modulo `r`, length-`r`
blocks together with one initial length-`r` block determine the first `ℓ` letters.
Subadditivity and uniform-mixture concavity give the paper's entropy lower bound.
No stationarity assumption is needed.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The length-`r` word of a sequence beginning at position `m`.
-/
def wordAt {α : Type*} (z : ℕ → α) (m r : ℕ) : Fin r → α := fun j => z (m + j)

/-- The initial block and the blocks whose starts have a fixed residue modulo `r`.
Unused coordinates contain a constant word.
-/
def residueBlocks {B : ℕ} (hB : 0 < B) (ℓ r j : ℕ) (z : ℕ → Fin B) :
    Fin (ℓ + 1) → Fin r → Fin B :=
  Fin.cons (wordAt z 0 r) (fun m : Fin ℓ =>
    if (m : ℕ) % r = j then wordAt z m r else fun _ => ⟨0, hB⟩)

/-- The selected residue blocks determine every letter of the initial `ℓ`-word.
-/
theorem wordAt_eq_of_residueBlocks_eq {B ℓ r j : ℕ} (hB : 0 < B) (hr : 0 < r)
    (hj : j < r) (z y : ℕ → Fin B)
    (h : residueBlocks hB ℓ r j z = residueBlocks hB ℓ r j y) :
    wordAt z 0 ℓ = wordAt y 0 ℓ := by
  funext n
  by_cases hn : (n : ℕ) < j
  · have hnr : (n : ℕ) < r := hn.trans hj
    have hfirst := congrFun (congrFun h 0) ⟨n, hnr⟩
    simpa only [residueBlocks, Fin.cons_zero, wordAt] using hfirst
  · have hjn : j ≤ (n : ℕ) := by omega
    let m := j + r * (((n : ℕ) - j) / r)
    have hdivision := Nat.div_add_mod ((n : ℕ) - j) r
    have hcover : m + ((n : ℕ) - j) % r = n := by dsimp only [m]; omega
    have hmℓ : m < ℓ := by have hnℓ := n.isLt; omega
    have hmres : m % r = j := by
      dsimp only [m]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hrem : ((n : ℕ) - j) % r < r := Nat.mod_lt _ hr
    have hblock := congrFun (congrFun h (Fin.succ ⟨m, hmℓ⟩)) ⟨_, hrem⟩
    simpa only [residueBlocks, Fin.cons_succ, if_pos hmres, wordAt, hcover,
      Nat.zero_add] using hblock

namespace Sample

variable {ι : Type*} (S : LambertDigits.Averages.Sample ι)

/-- A length-`r` word over `B` symbols has entropy at most `r log₂ B`.
-/
theorem wordEntropy_le_log {B : ℕ} (z : ι → ℕ → Fin B) (m r : ℕ) :
    S.H (fun i => wordAt (z i) m r) ≤ r * logb 2 B := by
  have h := S.H_le_logb_card (fun i => wordAt (z i) m r) univ (fun _ _ => mem_univ _)
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, logb_pow] using h

/-- An inactive residue coordinate has zero entropy; an active one is the corresponding
word entropy.
-/
theorem H_residueBlocks_succ {B ℓ r j : ℕ} (hB : 0 < B)
    (z : ι → ℕ → Fin B) (m : Fin ℓ) :
    S.H (fun i => residueBlocks hB ℓ r j (z i) m.succ) =
      if (m : ℕ) % r = j then S.H (fun i => wordAt (z i) m r) else 0 := by
  by_cases hm : (m : ℕ) % r = j
  · simp only [residueBlocks, Fin.cons_succ, if_pos hm]
  · simp only [residueBlocks, Fin.cons_succ, if_neg hm]
    exact S.H_const _

/-- Summing the active residue coordinates is summing word entropies over the corresponding
residue class of starting positions.
-/
theorem sum_H_residueBlocks_succ {B ℓ r j : ℕ} (hB : 0 < B) (z : ι → ℕ → Fin B) :
    ∑ m : Fin ℓ, S.H (fun i => residueBlocks hB ℓ r j (z i) m.succ) =
      ∑ m ∈ range ℓ with m % r = j, S.H (fun i => wordAt (z i) m r) := by
  rw [sum_filter]
  calc ∑ m : Fin ℓ, S.H (fun i => residueBlocks hB ℓ r j (z i) m.succ)
      = ∑ m : Fin ℓ, if (m : ℕ) % r = j then S.H (fun i => wordAt (z i) m r) else 0 :=
        sum_congr rfl fun m _ => S.H_residueBlocks_succ hB z m
    _ = ∑ m ∈ range ℓ, if m % r = j then S.H (fun i => wordAt (z i) m r) else 0 :=
        Fin.sum_univ_eq_sum_range
          (fun m => if m % r = j then S.H (fun i => wordAt (z i) m r) else 0) ℓ

/-- For each offset, residue blocks and the initial block cover the initial word.
-/
theorem wordEntropy_le_sum_congruence {B ℓ r j : ℕ} (hB : 0 < B) (hr : 0 < r)
    (hj : j < r) (z : ι → ℕ → Fin B) :
    S.H (fun i => wordAt (z i) 0 ℓ) ≤ r * logb 2 B +
      ∑ m ∈ range ℓ with m % r = j, S.H (fun i => wordAt (z i) m r) := by
  have hdet := S.H_le_sum_of_determined (fun i => wordAt (z i) 0 ℓ)
    (fun i => residueBlocks hB ℓ r j (z i))
    (fun i _ k _ h => wordAt_eq_of_residueBlocks_eq hB hr hj (z k) (z i) h)
  rw [Fin.sum_univ_succ, S.sum_H_residueBlocks_succ hB z] at hdet
  exact hdet.trans (add_le_add (S.wordEntropy_le_log z 0 r) le_rfl)

/-- Averaging the offset bounds controls the long-word entropy by the sum of all
short-word entropies.
-/
theorem mul_wordEntropy_le_sum {B ℓ r : ℕ} (hB : 0 < B) (hr : 0 < r)
    (z : ι → ℕ → Fin B) :
    (r : ℝ) * S.H (fun i => wordAt (z i) 0 ℓ) ≤
      ∑ m ∈ range ℓ, S.H (fun i => wordAt (z i) m r) + (r : ℝ) ^ 2 * logb 2 B := by
  have hsum := sum_le_sum (fun j (hj : j ∈ range r) =>
    S.wordEntropy_le_sum_congruence (ℓ := ℓ) hB hr (mem_range.mp hj) z)
  have hfib : ∑ j ∈ range r, ∑ m ∈ range ℓ with m % r = j,
      S.H (fun i => wordAt (z i) m r) = ∑ m ∈ range ℓ, S.H (fun i => wordAt (z i) m r) :=
    sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m hr)) _
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hfib] at hsum
  nlinarith

/-- Averaging the first `ℓ` shifted laws yields the finite-word entropy inequality
with the sharper boundary error `r² log₂ B / ℓ`.
-/
theorem wordEntropy_ge_uniformShift {B ℓ r : ℕ} (hB : 0 < B) (hr : 0 < r) (hrℓ : r ≤ ℓ)
    (z : ι → ℕ → Fin B) :
    (S.uniformExtension ℓ (hr.trans_le hrℓ)).H (fun p => wordAt (z p.1) p.2 r) ≥
      (r : ℝ) / ℓ * S.H (fun i => wordAt (z i) 0 ℓ) -
        (r : ℝ) ^ 2 * logb 2 B / ℓ := by
  have hℓ : 0 < ℓ := hr.trans_le hrℓ
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsum := S.mul_wordEntropy_le_sum (ℓ := ℓ) hB hr z
  have hmix := S.H_uniformExtension_ge_average hℓ
    (fun p : ι × Fin ℓ => wordAt (z p.1) p.2 r)
  have hsum_eq : ∑ j : Fin ℓ, S.H (fun i => wordAt (z i) j r) =
      ∑ m ∈ range ℓ, S.H (fun i => wordAt (z i) m r) :=
    Fin.sum_univ_eq_sum_range (fun m => S.H (fun i => wordAt (z i) m r)) ℓ
  rw [hsum_eq, div_le_iff₀ hℓr] at hmix
  rw [show (r : ℝ) / ℓ * S.H (fun i => wordAt (z i) 0 ℓ) -
      (r : ℝ) ^ 2 * logb 2 B / ℓ =
      ((r : ℝ) * S.H (fun i => wordAt (z i) 0 ℓ) - (r : ℝ) ^ 2 * logb 2 B) / ℓ by ring]
  rw [ge_iff_le, div_le_iff₀ hℓr]
  nlinarith

/-- **Lemma**, finite-word form. The sample `uniformExtension ℓ` represents
`(1/ℓ) ∑_{j<ℓ} σ_*^j ρ`, exactly as in `uniformExtension_law`; its observed `r`-word is
`wordAt z j r`. The sharper boundary estimate above implies the paper's displayed
error `2r² log₂ B / ℓ` without any stationarity assumption.
-/
theorem lemma_2_4_wordEntropy {B ℓ r : ℕ} (hB : 2 ≤ B) (hr : 0 < r) (hrℓ : r ≤ ℓ)
    (z : ι → ℕ → Fin B) :
    (S.uniformExtension ℓ (hr.trans_le hrℓ)).H (fun p => wordAt (z p.1) p.2 r) ≥
      (r : ℝ) / ℓ * S.H (fun i => wordAt (z i) 0 ℓ) -
        2 * (r : ℝ) ^ 2 * logb 2 B / ℓ := by
  have h := S.wordEntropy_ge_uniformShift (by omega : 0 < B) hr hrℓ z
  have hlog : 0 ≤ logb 2 (B : ℝ) := by
    unfold logb
    exact div_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))) log_two_pos'.le
  have herr : 0 ≤ (r : ℝ) ^ 2 * logb 2 B / ℓ :=
    div_nonneg (mul_nonneg (sq_nonneg _) hlog) (Nat.cast_nonneg _)
  have hdouble : (r : ℝ) ^ 2 * logb 2 B / ℓ ≤ 2 * (r : ℝ) ^ 2 * logb 2 B / ℓ := by
    calc (r : ℝ) ^ 2 * logb 2 B / ℓ
        ≤ (r : ℝ) ^ 2 * logb 2 B / ℓ + (r : ℝ) ^ 2 * logb 2 B / ℓ :=
          le_add_of_nonneg_right herr
      _ = 2 * (r : ℝ) ^ 2 * logb 2 B / ℓ := by ring
  exact (sub_le_sub_left hdouble _).trans h

end Sample

end LambertDigits.Averages
