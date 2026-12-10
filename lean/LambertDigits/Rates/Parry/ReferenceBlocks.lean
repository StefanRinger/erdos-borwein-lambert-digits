import LambertDigits.Rates.Parry.ReferenceEntropy

/-! # Blocks against a mixing Gibbs reference

The deterministic projection is the actual tuple
of gapped blocks. The reference-product domination is exactly the finite
consequence of the stated mixing inequality; the source is arbitrary.
-/
noncomputable section
open Finset Real LambertDigits.Probability LambertDigits.Averages
open scoped Classical
namespace LambertDigits.Rates.Parry

/-- Gibbs cylinder masses and a Shannon lower bound give the exact
natural-log relative entropy budget. -/
theorem gibbs_entropy_budget {Ω : Type*} [Fintype Ω]
    (p μ : Law Ω) {β c ε : ℝ} (hβ : 0 < β) (hc : 0 < c) (ell : ℕ)
    (hg : ∀ w, p.mass w ≠ 0 → c/β^ell ≤ μ.mass w)
    (hH : (ell : ℝ)*logb 2 β-(ell : ℝ)*ε ≤ finiteEntropy p.mass) :
    kl p.mass μ.mass ≤ (ell : ℝ)*ε*log 2+log (1/c) := by
  have hr : 0 < β^ell/c := div_pos (pow_pos hβ ell) hc
  have he : exp (-log (β^ell/c))=c/β^ell := by
    rw [exp_neg,exp_log hr]
    simp only [inv_div]
  have hk := kl_le_gibbs_entropy p μ (h := log (β^ell/c))
    (fun w hw=>by rw [he]; exact hg w hw)
  have hl : log (β^ell/c)=(ell : ℝ)*log β+log (1/c) := by
    rw [log_div (pow_ne_zero ell hβ.ne') hc.ne',log_pow,one_div,log_inv]
    ring
  rw [hl] at hk
  have hH' := mul_le_mul_of_nonneg_left hH (log_pos one_lt_two).le
  have heq : log 2 * ((ell : ℝ)*logb 2 β-(ell : ℝ)*ε) =
      (ell : ℝ)*log β-(ell : ℝ)*ε*log 2 := by
    unfold logb
    field_simp
    <;> ring
  rw [heq] at hH'
  linarith

/-- Exact finite-law estimate. The average marginal
KL is in bits, and the product domination retains the literal `n−1` gaps. -/
theorem reference_blocks_mean_kl_bits {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p μ : Law Ω) {n : ℕ} (hn : 0 < n)
    (f : Ω → (Fin n → α)) (q : Fin n → Law α)
    {β c ε u : ℝ} (hβ : 0 < β) (hc : 0 < c) (hu : 0 ≤ u) (ell : ℕ)
    (hg : ∀ w, p.mass w ≠ 0 → c/β^ell ≤ μ.mass w)
    (hH : (ell : ℝ)*logb 2 β-(ell : ℝ)*ε ≤ finiteEntropy p.mass)
    (hmix : ∀ x, (imageLaw μ f).mass x ≤
      (1+u)^(n-1)*(productLaw q).mass x) :
    ((∑ i, kl (pathMarginal (imageLaw p f).mass i) (q i).mass)/log 2)/(n : ℝ) ≤
      ((ell : ℝ)*ε+logb 2 (1/c))/(n : ℝ)+logb 2 (1+u) := by
  have hb : 0 < 1+u := by linarith
  have hac : absoluteContinuous p.mass μ.mass := by
    intro w hw
    exact ne_of_gt ((div_pos hc (pow_pos hβ ell)).trans_le (hg w hw))
  have hk := blocks_kl_le p μ f q (pow_pos hb (n-1)) hac hmix
  have he := gibbs_entropy_budget p μ hβ hc ell hg hH
  rw [log_pow] at hk
  have hlog : 0 ≤ log (1+u) := log_nonneg (by linarith)
  have hnn : ((n-1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hbound : (∑ i, kl (pathMarginal (imageLaw p f).mass i) (q i).mass) ≤
      (ell : ℝ)*ε*log 2+log (1/c)+(n : ℝ)*log (1+u) := by
    have hmul := mul_le_mul_of_nonneg_right hnn hlog
    linarith
  have h2 : 0 < log (2:ℝ) := log_pos one_lt_two
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hd := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hbound h2.le) hnR.le
  apply hd.trans_eq
  unfold logb
  field_simp
  <;> ring

#print axioms reference_blocks_mean_kl_bits
end LambertDigits.Rates.Parry
