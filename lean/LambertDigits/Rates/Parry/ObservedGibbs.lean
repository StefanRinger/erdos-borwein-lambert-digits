import LambertDigits.Rates.Parry.GibbsPaths
import LambertDigits.Rates.Parry.MarkovCylinders

/-! # Gibbs lower bounds for the actual recursive observed weights

A positive terminal weight contains a positive literal state path. This
keeps the original finite path weights and loses no unproved coding input.
-/
noncomputable section
open Finset Matrix
open scoped Classical
namespace LambertDigits.Rates.Parry
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- Appending a state multiplies the genuine path weight by its final edge. -/
theorem matrixPathWeight_snoc (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (n : ℕ) (x : Fin (n+1) → ι) (j : ι) :
    matrixPathWeight P π (n+1) (Fin.snoc x j) =
      matrixPathWeight P π n x * P (x (Fin.last n)) j := by
  unfold matrixPathWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_apply_zero,Fin.snoc_castSucc,Fin.snoc_last,
    ← Fin.castSucc_succ,Fin.succ_last]
  ring

/-- A positive recursive observed weight contains a positive literal path
whose weight does not exceed it. -/
theorem exists_path_le_observedWeight {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (label : ι → A) (w : ℕ → A) (n : ℕ) (i : ι)
    (hi : 0 < observedWeights P π label w n i) :
    ∃ x : Fin (n+1) → ι, x (Fin.last n)=i ∧ 0 < matrixPathWeight P π n x ∧
      matrixPathWeight P π n x ≤ observedWeights P π label w n i := by
  induction n generalizing i with
  | zero =>
    refine ⟨fun _=>i,rfl,?_,?_⟩
    · simpa only [matrixPathWeight,Fin.prod_univ_zero,mul_one,observedWeights] using hi
    · simp [matrixPathWeight,observedWeights]
  | succ n ih =>
    have hnon (j : ι) : 0 ≤
        (if label j=w n then observedWeights P π label w n j else 0)*P j i :=
      mul_nonneg (by split_ifs; exact observedWeights_nonneg hP hπ label w n j; exact le_rfl)
        (nonneg_of_mem_rowStochastic hP)
    change 0 < ∑ j, (if label j=w n then observedWeights P π label w n j else 0)*P j i at hi
    obtain ⟨j,hj,hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _=>hnon j)).mp hi
    have hlab : label j=w n := by
      by_contra hn
      simp only [if_neg hn,zero_mul,lt_self_iff_false] at hpos
    rw [if_pos hlab] at hpos
    have hweight := observedWeights_nonneg hP hπ label w n j
    have hedge := nonneg_of_mem_rowStochastic hP (i:=j) (j:=i)
    have hwp : 0 < observedWeights P π label w n j := by
      rcases mul_pos_iff.mp hpos with h | h
      · exact h.1
      · linarith [h.1]
    have hep : 0 < P j i := by
      rcases mul_pos_iff.mp hpos with h | h
      · exact h.2
      · linarith [h.2]
    obtain ⟨x,hxlast,hxpos,hxle⟩ := ih j hwp
    refine ⟨Fin.snoc x i,by simp,?_,?_⟩
    · rw [matrixPathWeight_snoc,hxlast]
      exact mul_pos hxpos hep
    · rw [matrixPathWeight_snoc,hxlast]
      calc
        _ ≤ observedWeights P π label w n j*P j i := mul_le_mul_of_nonneg_right hxle hedge
        _ ≤ ∑ k, (if label k=w n then observedWeights P π label w n k else 0)*P k i := by
          simpa only [if_pos hlab] using Finset.single_le_sum (fun k _=>hnon k) (Finset.mem_univ j)

/-- every positive observed word has the
uniform Gibbs lower bound of its genuine interval kernel. -/
theorem observedWeights_gibbs [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) {π length : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hL : ∀ i, 0 < length i) {β : ℝ} (hβ : 0 < β)
    (hbranch : ∀ i j, P i j=0 ∨ P i j=length j/(β*length i))
    (label : ι → A) (w : ℕ → A) (n : ℕ)
    (hw : 0 < ∑ i, observedWeights P π label w n i) :
    pathGibbsCoefficient π length / β^n ≤ ∑ i, observedWeights P π label w n i := by
  have hnon := observedWeights_nonneg hP (fun i=>(hπ i).le) label w n
  obtain ⟨i,hi,hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _=>hnon i)).mp hw
  obtain ⟨x,hxlast,hxpos,hxle⟩ := exists_path_le_observedWeight hP (fun i=>(hπ i).le)
    label w n i hpos
  exact (matrixPathWeight_gibbs hβ hπ hL hbranch n x hxpos).trans
    (hxle.trans (Finset.single_le_sum (fun i _=>hnon i) (Finset.mem_univ i)))

#print axioms observedWeights_gibbs
end LambertDigits.Rates.Parry
