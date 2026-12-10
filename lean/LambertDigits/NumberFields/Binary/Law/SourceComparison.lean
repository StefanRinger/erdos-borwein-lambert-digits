import LambertDigits.NumberFields.Binary.Law.SourceCouplingMean
import LambertDigits.Poisson.Hits.ComplexMean
import LambertDigits.Additive.Model.TameCouplingMean

/-! # Bounded tests of the entire genuine weighted source -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits LambertDigits.NumberFields.Galois
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law.DataSourceModel
variable {c t : ℕ} (d : PartiallyActiveData c t)
set_option backward.isDefEq.respectTransparency false

theorem coupling_threshold (C : ℕ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ s : Fin (Q Y), Nonempty (Coupling d C Y s) :=
  WeightedSourceModel.coupling_threshold d.factors.P₀ d.factors.primeColor C

def arithmeticReadPath (C : ℕ) (Y : ℝ) (mask : Fin (k C Y) → Prop)
    (n : ℕ) (i : Fin (k C Y)) : ℕ :=
  weightedWindowCount (WeightedSourceModel.activePrimes d.factors.P₀ Y)
    d.factors.primeColor Fin.val (n + i.val) +
  WeightedSourceModel.remainderPath d.factors.P₀ d.factors.primeColor Fin.val C Y mask n i

def countError (C : ℕ) (Y : ℝ)
    (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ)) : Prop :=
  (fun i : Fin (k C Y) => weightedWindowCount (WeightedSourceModel.activePrimes d.factors.P₀ Y)
    d.factors.primeColor Fin.val (nz.1 + i.val)) ≠ WeightedSourceModel.path Fin.val C Y nz.2

theorem readPath_eq_arithmetic {C : ℕ} {Y : ℝ} (mask : Fin (k C Y) → Prop)
    (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ))
    (h : ¬countError d C Y nz) :
    readPath d mask nz = arithmeticReadPath d C Y mask nz.1 := by
  have hz := not_ne_iff.mp h
  funext i
  exact congrArg (fun z => z + WeightedSourceModel.remainderPath d.factors.P₀
    d.factors.primeColor Fin.val C Y mask nz.1 i) (congrFun hz i).symm

theorem countError_mass_le {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) : K.law.eventMass (countError d C Y) ≤ 4 / lambda Y^4 :=
  WeightedSourceModel.weighted_error K Fin.val

theorem read_statistic_compare {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) (mask : Fin (k C Y) → Prop)
    (F : (Fin (k C Y) → ℕ) → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hF0 : ∀ y, 0 ≤ F y) (hFR : ∀ y, F y ≤ R) :
    K.law.mean (fun nz => F (readPath d mask nz)) ≤
      (∑ n ∈ classSample Y s, sampleWeight Y s n * F (arithmeticReadPath d C Y mask n)) +
        R * (4 / lambda Y^4) := by
  have hh := K.law.mean_global_error_bounded
    (fun nz => F (readPath d mask nz))
    (fun nz => F (arithmeticReadPath d C Y mask nz.1)) (countError d C Y) R
    (fun _ => hF0 _) (fun _ => hFR _) (fun _ => hF0 _) (fun _ => hFR _)
    (fun nz _ h => congrArg F (readPath_eq_arithmetic d mask nz h))
  rw [arithmetic_mean d K _ R (fun n => hF0 _) (fun n => hFR _)] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left (countError_mass_le d K) hR)
  have hs := le_abs_self (K.law.mean (fun nz => F (readPath d mask nz)) -
    ∑ n ∈ classSample Y s, sampleWeight Y s n * F (arithmeticReadPath d C Y mask n))
  linarith

theorem arithmetic_mean_c {C : ℕ} {Y : ℝ} {s : Fin (Q Y)} (K : Coupling d C Y s)
    (f : ℕ → ℂ) (R : ℝ) (hf : ∀ n, ‖f n‖ ≤ R) :
    meanC K.law (fun nz => f nz.1) =
      ∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) * f n := by
  have hs := mean_c_summable K.law (fun nz => f nz.1) R (fun nz => hf nz.1)
  unfold meanC
  rw [hs.tsum_prod]
  calc
    _ = ∑' n, (((K.law.image Prod.fst).mass n : ℝ) : ℂ) * f n := by
      apply tsum_congr
      intro n
      rw [K.law.image_fst_mass, Complex.ofReal_tsum]
      exact (Complex.summable_ofReal.mpr
        (K.law.sum.summable.prod_factor n)).tsum_mul_right (f n)
    _ = ∑' n, (sampleWeight Y s n : ℂ) * f n := by
      apply tsum_congr
      intro n
      rw [WeightedSourceModel.arith_marginal K]
    _ = _ := tsum_eq_sum (fun n hn => by
      simp only [sampleWeight, if_neg hn, Complex.ofReal_zero, zero_mul])

theorem read_test_compare_complex {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling d C Y s) (mask : Fin (k C Y) → Prop)
    (F : (Fin (k C Y) → ℕ) → ℂ) (R : ℝ) (hR : 0 ≤ R) (hF : ∀ y, ‖F y‖ ≤ R) :
    ‖meanC K.law (fun nz => F (readPath d mask nz)) -
      ∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) *
        F (arithmeticReadPath d C Y mask n)‖ ≤ 2 * R * (4 / lambda Y^4) := by
  have hh := mean_c_global_error K.law
    (fun nz => F (readPath d mask nz))
    (fun nz => F (arithmeticReadPath d C Y mask nz.1))
    (countError d C Y) R (fun _ => hF _) (fun _ => hF _)
    (fun nz _ h => congrArg F (readPath_eq_arithmetic d mask nz h))
  rw [arithmetic_mean_c d K _ R (fun _ => hF _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (countError_mass_le d K) (by positivity))

#print axioms read_test_compare_complex
end LambertDigits.NumberFields.Binary.Law.DataSourceModel
