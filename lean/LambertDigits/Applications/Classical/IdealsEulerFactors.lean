import LambertDigits.Applications.Classical.IdealsDirichlet
import LambertDigits.Applications.Classical.IdealsNormFibers
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The actual local Euler factors of the ideal norm series

The multiple geometric sum is computed over the actual exponent vectors.
The already proved norm-fiber bijection identifies its coefficients with
the actual ideal count. No local Euler formula is assumed.
-/

noncomputable section
open Finset
open scoped BigOperators NumberField Classical
universe u
namespace LambertDigits.Applications.Classical

/-- Absolute geometric summation over all actual finite exponent vectors. -/
theorem hasSum_weightedGeometric {h : ℕ} (w : Fin h → ℕ)
    (hw : ∀ i, 0 < w i) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun e : Fin h → ℕ => q ^ (∑ i, w i * e i))
      (∏ i : Fin h, (1 - q ^ w i)⁻¹) := by
  induction h with
  | zero =>
      letI : Unique (Fin 0 → ℕ) :=
        { default := fun _ => 0, uniq := fun e => funext fun i => Fin.elim0 i }
      simpa using (hasSum_fintype (fun _e : Fin 0 → ℕ => (1 : ℝ)))
  | succ h ih =>
      have htail := ih (fun i => w i.succ) (fun i => hw i.succ)
      have hhead := hasSum_geometric_of_lt_one (pow_nonneg hq0 (w 0))
        (pow_lt_one₀ hq0 hq1 (Nat.ne_of_gt (hw 0)))
      have hprod := hhead.summable.mul_of_nonneg htail.summable
        (fun _ => pow_nonneg (pow_nonneg hq0 _) _)
        (fun _ => pow_nonneg hq0 _)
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

/-- The exact-weight fibers partition all actual exponent vectors. -/
def weightedExactSigmaEquiv {h : ℕ} (w : Fin h → ℕ) :
    (Σ v : ℕ, WeightedVectorsEQ w v) ≃ (Fin h → ℕ) :=
  Equiv.sigmaFiberEquiv (fun e : Fin h → ℕ => ∑ i, w i * e i)

/-- The generating function of the genuinely counted exact-weight fibers. -/
theorem hasSum_weightedExactGenerating {h : ℕ} (w : Fin h → ℕ)
    (hw : ∀ i, 0 < w i) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun v : ℕ => (weightedExactVectorCount w v : ℝ) * q ^ v)
      (∏ i : Fin h, (1 - q ^ w i)⁻¹) := by
  have hSigma : HasSum (fun z : Σ v : ℕ, WeightedVectorsEQ w v => q ^ z.1)
      (∏ i : Fin h, (1 - q ^ w i)⁻¹) := by
    apply ((weightedExactSigmaEquiv w).hasSum_iff.mpr
      (hasSum_weightedGeometric w hw hq0 hq1)).congr_fun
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

variable (K : Type u) [Field K] [NumberField K]

theorem idealNormDirichletTerm_prime_pow (s : ℝ) (p v : ℕ) :
    idealNormDirichletTerm K s (p ^ v) =
      (idealNormCount K (p ^ v) : ℝ) * ((p : ℝ) ^ (-s)) ^ v := by
  simp only [idealNormDirichletTerm, Nat.cast_pow, div_eq_mul_inv]
  rw [← Real.rpow_neg (pow_nonneg (Nat.cast_nonneg p) v) s,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p) v (-s),
    mul_comm (v : ℝ) (-s), Real.rpow_mul_natCast (Nat.cast_nonneg p) (-s) v]

theorem prime_neg_rpow_lt_one {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- Actual local Euler factors, including ramified rational primes. -/
theorem idealEulerFactor_hasSum_product {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    HasSum (fun v : ℕ => idealNormDirichletTerm K s (p ^ v))
      (∏ i : Fin (idealPrimeNumber K p),
        (1 - ((p : ℝ) ^ (-s)) ^ idealPrimeWeights K p i)⁻¹) := by
  apply (hasSum_weightedExactGenerating (idealPrimeWeights K p)
    (idealPrimeWeights_pos K p) (Real.rpow_nonneg (Nat.cast_nonneg p) (-s))
    (prime_neg_rpow_lt_one hs hp)).congr_fun
  intro v
  rw [idealNormDirichletTerm_prime_pow,
    idealNormCount_prime_pow_eq_weightedExactVectorCount K hp]

theorem idealEulerFactor_eq_prod {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    idealEulerFactor K s p = ∏ i : Fin (idealPrimeNumber K p),
      (1 - ((p : ℝ) ^ (-s)) ^ idealPrimeWeights K p i)⁻¹ :=
  (idealEulerFactor_hasSum_product K hs hp).tsum_eq

theorem idealEulerFactor_pos {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    0 < idealEulerFactor K s p := by
  rw [idealEulerFactor_eq_prod K hs hp]
  apply Finset.prod_pos
  intro i _hi
  exact inv_pos.mpr (sub_pos.mpr
    (pow_lt_one₀ (Real.rpow_nonneg (Nat.cast_nonneg p) (-s))
      (prime_neg_rpow_lt_one hs hp) (Nat.ne_of_gt (idealPrimeWeights_pos K p i))))

theorem idealEulerFactor_log_eq_sum {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    Real.log (idealEulerFactor K s p) =
      ∑ i : Fin (idealPrimeNumber K p),
        -Real.log (1 - ((p : ℝ) ^ (-s)) ^ idealPrimeWeights K p i) := by
  rw [idealEulerFactor_eq_prod K hs hp,
    Real.log_prod (fun i _hi => inv_ne_zero (sub_ne_zero.mpr
      (pow_lt_one₀ (Real.rpow_nonneg (Nat.cast_nonneg p) (-s))
        (prime_neg_rpow_lt_one hs hp) (Nat.ne_of_gt (idealPrimeWeights_pos K p i))).ne'))]
  simp only [Real.log_inv]

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.hasSum_weightedGeometric
#print axioms LambertDigits.Applications.Classical.hasSum_weightedExactGenerating
#print axioms LambertDigits.Applications.Classical.idealEulerFactor_eq_prod
#print axioms LambertDigits.Applications.Classical.idealEulerFactor_pos
#print axioms LambertDigits.Applications.Classical.idealEulerFactor_log_eq_sum
