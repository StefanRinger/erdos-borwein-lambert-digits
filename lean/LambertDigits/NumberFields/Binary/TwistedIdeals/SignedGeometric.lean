import LambertDigits.Applications.Classical.IdealsEulerFactors

/-! # Actual signed generating functions for the ideal exponent vectors -/
noncomputable section
open Finset LambertDigits.Applications.Classical
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals

theorem hasSum_signedWeightedGeometric {h : ℕ} (w : Fin h → ℕ)
    (hw : ∀ i, 0 < w i) {q : ℝ} (hq : |q| < 1) :
    HasSum (fun e : Fin h → ℕ => q ^ (∑ i, w i * e i))
      (∏ i : Fin h, (1 - q ^ w i)⁻¹) := by
  induction h with
  | zero =>
      letI : Unique (Fin 0 → ℕ) :=
        { default := fun _ => 0, uniq := fun e => funext fun i => Fin.elim0 i }
      simpa using (hasSum_fintype (fun _e : Fin 0 → ℕ => (1 : ℝ)))
  | succ h ih =>
      have htail := ih (fun i => w i.succ) (fun i => hw i.succ)
      have hhead := hasSum_geometric_of_norm_lt_one (ξ := q ^ w 0)
        (by simpa only [Real.norm_eq_abs, abs_pow] using
          pow_lt_one₀ (abs_nonneg q) hq (Nat.ne_of_gt (hw 0)))
      have hprod := summable_mul_of_summable_norm hhead.summable.norm htail.summable.norm
      have hterm (e : ℕ × (Fin h → ℕ)) :
          q ^ (∑ i : Fin (h + 1), w i * (Fin.cons e.1 e.2 : Fin (h + 1) → ℕ) i) =
            (q ^ w 0) ^ e.1 * q ^ (∑ i : Fin h, w i.succ * e.2 i) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, pow_add, pow_mul]
      apply (Fin.consEquiv (fun _ : Fin (h + 1) => ℕ)).hasSum_iff.mp
      change HasSum (fun e : ℕ × (Fin h → ℕ) =>
        q ^ (∑ i : Fin (h + 1), w i * (Fin.cons e.1 e.2 : Fin (h + 1) → ℕ) i)) _
      simpa only [Fin.prod_univ_succ] using
        ((hhead.mul htail hprod).congr_fun (fun e => hterm e))

theorem hasSum_signedWeightedExactGenerating {h : ℕ} (w : Fin h → ℕ)
    (hw : ∀ i, 0 < w i) {q : ℝ} (hq : |q| < 1) :
    HasSum (fun v : ℕ => (weightedExactVectorCount w v : ℝ) * q ^ v)
      (∏ i : Fin h, (1 - q ^ w i)⁻¹) := by
  have hSigma : HasSum (fun z : Σ v : ℕ, WeightedVectorsEQ w v => q ^ z.1)
      (∏ i : Fin h, (1 - q ^ w i)⁻¹) := by
    apply ((weightedExactSigmaEquiv w).hasSum_iff.mpr
      (hasSum_signedWeightedGeometric w hw hq)).congr_fun
    intro z
    change q ^ z.1 = q ^ (∑ i, w i * z.2.1 i)
    rw [z.2.2]
  apply hSigma.sigma
  intro v
  letI := weightedVectorsEQ_finite w hw v
  letI : Fintype (WeightedVectorsEQ w v) := Fintype.ofFinite _
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    weightedExactVectorCount, Nat.card_eq_fintype_card] using
      (hasSum_fintype (fun _e : WeightedVectorsEQ w v => q ^ v))

end LambertDigits.NumberFields.Binary.TwistedIdeals
