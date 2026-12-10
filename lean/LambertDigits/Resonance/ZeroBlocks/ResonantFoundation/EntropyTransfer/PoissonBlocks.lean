import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PoissonCells.PoissonSwap
import Mathlib.Algebra.BigOperators.Fin

/-!
# Actual Poisson masses conditioned on a finite block

No asymptotic local limit theorem is needed. The exact consecutive-mass
ratio and the elementary logarithm bound give a uniform likelihood ratio
throughout a block lying in `[mu-H,mu+H]`, with explicit exponent
`M*H/(mu-H)`. Normalization produces the genuine finite conditional law.
-/

namespace LambertDigits.Digits.Foundation.Pivot

open Finset LambertDigits.Digits.Foundation.PoissonCells

noncomputable section

lemma poisson_log_step {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    Real.log (poissonWeight μ (n + 1)) - Real.log (poissonWeight μ n) =
      Real.log μ - Real.log ((n : ℝ) + 1) := by
  rw [poissonWeight_succ, Real.log_div (mul_ne_zero (poissonWeight_pos hμ n).ne' hμ.ne')
    (by positivity), Real.log_mul (poissonWeight_pos hμ n).ne' hμ.ne']
  ring

theorem poisson_block_log_bound {μ H : ℝ} (hH : 0 ≤ H) (hgap : H < μ)
    (A M : ℕ) (hlo : μ - H ≤ A) (hhi : (A : ℝ) + M ≤ μ + H)
    (i j : Fin M) :
    |Real.log (poissonWeight μ (A + i.val)) - Real.log (poissonWeight μ (A + j.val))| ≤
      (M : ℝ) * H / (μ - H) := by
  have hμ : 0 < μ := hH.trans_lt hgap
  have hm : 0 < μ - H := sub_pos.mpr hgap
  let K : ℝ := H / (μ - H)
  have hK : 0 ≤ K := div_nonneg hH hm.le
  have hstep (n : ℕ) (hn : A ≤ n) (hnM : n + 1 ≤ A + M) :
      |Real.log (poissonWeight μ (n + 1)) - Real.log (poissonWeight μ n)| ≤ K := by
    rw [poisson_log_step hμ]
    have hn' : (A : ℝ) ≤ n := by exact_mod_cast hn
    have hnM' : (n : ℝ) + 1 ≤ (A : ℝ) + M := by exact_mod_cast hnM
    have hfar : |μ - ((n : ℝ) + 1)| ≤ H := by
      rw [abs_le]
      constructor <;> linarith
    exact (abs_log_sub_log_le hm (by linarith) (by linarith)).trans
      (div_le_div_of_nonneg_right hfar hm.le)
  have hchain : ∀ n d : ℕ, A ≤ n → n + d ≤ A + M →
      |Real.log (poissonWeight μ (n + d)) - Real.log (poissonWeight μ n)| ≤ (d : ℝ) * K := by
    intro n d
    induction d with
    | zero => intro hn htop; simp
    | succ d ih =>
      intro hn htop
      calc
        _ ≤ |Real.log (poissonWeight μ (n + d + 1)) - Real.log (poissonWeight μ (n + d))| +
            |Real.log (poissonWeight μ (n + d)) - Real.log (poissonWeight μ n)| := by
          rw [Nat.add_succ, Nat.succ_eq_add_one]
          exact abs_sub_le _ _ _
        _ ≤ K + (d : ℝ) * K := add_le_add (hstep (n + d) (by omega) (by omega))
          (ih hn (by omega))
        _ = ((d + 1 : ℕ) : ℝ) * K := by push_cast; ring
  have hordered (i j : Fin M) (hij : i.val ≤ j.val) :
      |Real.log (poissonWeight μ (A + i.val)) - Real.log (poissonWeight μ (A + j.val))| ≤
        (M : ℝ) * H / (μ - H) := by
    have hh := hchain (A + i.val) (j.val - i.val) (by omega) (by omega)
    have heq : A + i.val + (j.val - i.val) = A + j.val := by omega
    rw [heq] at hh
    have hd : ((j.val - i.val : ℕ) : ℝ) ≤ M := by exact_mod_cast (show j.val - i.val ≤ M by omega)
    calc
      _ = |Real.log (poissonWeight μ (A + j.val)) - Real.log (poissonWeight μ (A + i.val))| :=
        abs_sub_comm _ _
      _ ≤ ((j.val - i.val : ℕ) : ℝ) * K := hh
      _ ≤ (M : ℝ) * K := mul_le_mul_of_nonneg_right hd hK
      _ = _ := by dsimp [K]; ring
  rcases le_total i.val j.val with hij | hji
  · exact hordered i j hij
  · rw [abs_sub_comm]
    exact hordered j i hji

theorem poisson_block_weight_le_exp {μ H : ℝ} (hH : 0 ≤ H) (hgap : H < μ)
    (A M : ℕ) (hlo : μ - H ≤ A) (hhi : (A : ℝ) + M ≤ μ + H)
    (i j : Fin M) :
    poissonWeight μ (A + i.val) ≤ Real.exp ((M : ℝ) * H / (μ - H)) *
      poissonWeight μ (A + j.val) := by
  have hμ : 0 < μ := hH.trans_lt hgap
  have hl := (le_abs_self _).trans (poisson_block_log_bound hH hgap A M hlo hhi i j)
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_sub, Real.exp_log (poissonWeight_pos hμ _),
    Real.exp_log (poissonWeight_pos hμ _)] at he
  exact (div_le_iff₀ (poissonWeight_pos hμ _)).mp he

def blockPoissonNormalizer (μ : ℝ) (A M : ℕ) : ℝ :=
  ∑ i : Fin M, poissonWeight μ (A + i.val)

theorem blockPoissonNormalizer_pos {μ : ℝ} (hμ : 0 < μ) (A : ℕ) {M : ℕ} (hM : 0 < M) :
    0 < blockPoissonNormalizer μ A M := by
  let i : Fin M := ⟨0, hM⟩
  unfold blockPoissonNormalizer
  exact (poissonWeight_pos hμ (A + i.val)).trans_le
    (single_le_sum (fun j _ => (poissonWeight_pos hμ (A + j.val)).le) (mem_univ i))

def blockPoissonWeight (μ : ℝ) (A M : ℕ) (i : Fin M) : ℝ :=
  poissonWeight μ (A + i.val) / blockPoissonNormalizer μ A M

theorem blockPoissonWeight_pos {μ : ℝ} (hμ : 0 < μ) (A : ℕ) {M : ℕ} (hM : 0 < M)
    (i : Fin M) : 0 < blockPoissonWeight μ A M i :=
  div_pos (poissonWeight_pos hμ _) (blockPoissonNormalizer_pos hμ A hM)

theorem sum_blockPoissonWeight {μ : ℝ} (hμ : 0 < μ) (A : ℕ) {M : ℕ} (hM : 0 < M) :
    ∑ i : Fin M, blockPoissonWeight μ A M i = 1 := by
  simp only [blockPoissonWeight, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (blockPoissonNormalizer_pos hμ A hM).ne'

theorem blockPoissonWeight_ratio {μ H : ℝ} (hH : 0 ≤ H) (hgap : H < μ)
    (A : ℕ) {M : ℕ} (hM : 0 < M) (hlo : μ - H ≤ A) (hhi : (A : ℝ) + M ≤ μ + H)
    (i j : Fin M) :
    blockPoissonWeight μ A M i ≤ Real.exp ((M : ℝ) * H / (μ - H)) *
      blockPoissonWeight μ A M j := by
  have hμ : 0 < μ := hH.trans_lt hgap
  have hh := div_le_div_of_nonneg_right (poisson_block_weight_le_exp hH hgap A M hlo hhi i j)
    (blockPoissonNormalizer_pos hμ A hM).le
  simpa only [blockPoissonWeight, mul_div_assoc] using hh

/-- The normalized event is exactly the finite conditional Poisson mass. -/
theorem blockPoisson_event (μ : ℝ) (A M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ univ.filter (fun i : Fin M => P (A + i.val)), blockPoissonWeight μ A M i) =
      (∑ i ∈ univ.filter (fun i : Fin M => P (A + i.val)), poissonWeight μ (A + i.val)) /
        (∑ i : Fin M, poissonWeight μ (A + i.val)) := by
  simp only [blockPoissonWeight, blockPoissonNormalizer, div_eq_mul_inv, sum_mul]

end
end LambertDigits.Digits.Foundation.Pivot
