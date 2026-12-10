import LambertDigits.Normality.Divergence.Exponential.GlobalCoverage

/-! the finite global normalization is
independent of the sampling source or coupling. This is the algebraic
sum in the existing GlobalCoverage proof, with its parameters explicit.
-/
noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:coverage (Lemma F.18), summing every true cell
bound and then normalizing once by the actual row count and word length.
-/
theorem finiteCoverageSumNormalized {Row Cell : Type*} [Fintype Row] [Fintype Cell]
    (score : Row → Cell → ℝ) (K : Cell → ℕ) (I E cost step ell : ℝ)
    (hRows : 0 < Fintype.card Row) (hell : 0 < ell) (hstep : 0 ≤ step)
    (hcost : 0 ≤ cost) (hK : (∑ c, (K c : ℝ)) ≤ ell)
    (hcell : ∀ r c, I * (1 - E) - cost * (K c : ℝ) ≤ score r c) :
    ((Fintype.card Cell : ℝ) * I * step / ell) * (1 - E) - cost * step ≤
      (∑ r, ∑ c, score r c) * step / ((Fintype.card Row : ℝ) * ell) := by
  have hr : (0 : ℝ) < Fintype.card Row := by exact_mod_cast hRows
  have hrow (r : Row) :
      (Fintype.card Cell : ℝ) * (I * (1 - E)) - cost * ell ≤ ∑ c, score r c := by
    have hs := sum_le_sum (fun c (_ : c ∈ (univ : Finset Cell)) => hcell r c)
    rw [sum_sub_distrib, sum_const, ← mul_sum] at hs
    simp only [card_univ, nsmul_eq_mul] at hs
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hK hcost) _).trans hs
  have htotal : (Fintype.card Row : ℝ) *
      ((Fintype.card Cell : ℝ) * (I * (1 - E)) - cost * ell) ≤ ∑ r, ∑ c, score r c := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (fun r (_ : r ∈ (univ : Finset Row)) => hrow r)
  have hn := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right htotal hstep) (mul_nonneg hr.le hell.le)
  convert hn using 1 <;> field_simp [hr.ne', hell.ne'] <;> ring

end LambertDigits.Foundations.Analytic
