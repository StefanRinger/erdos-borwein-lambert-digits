import LambertDigits.Additive.ColoredSourceMeans
import LambertDigits.Poisson.Hits.ComplexMean

/-! # Complex tests of the unchanged coloured arithmetic source -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses LambertDigits.Poisson.Hits
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
every bounded complex source test has exactly its original conditional
arithmetic progression mean under the true coloured coupling. -/
theorem coloredSourceMeanC {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes→B}
    {a : Fin Q} (K : ColorModelCoupling N ξ Q T primes color a)
    (f : ℕ→ℂ) (C : ℝ) (hf : ∀n,‖f n‖≤C) :
    meanC K.law (fun nz => f nz.1)=meanFinC (probe N Q a) f := by
  have hs := mean_c_summable K.law (fun nz => f nz.1) C (fun nz => hf nz.1)
  unfold meanC
  rw [hs.tsum_prod]
  calc
    _ = ∑'n,(((K.law.image Prod.fst).mass n : ℝ) : ℂ)*f n := by
      apply tsum_congr
      intro n
      rw [K.law.image_fst_mass,Complex.ofReal_tsum]
      exact (Complex.summable_ofReal.mpr (K.law.sum.summable.prod_factor n)).tsum_mul_right (f n)
    _ = ∑'n,((if n∈probe N Q a then (1 : ℝ)/(probe N Q a).card else 0) : ℂ)*f n := by
      simp_rw [coloredSourceMarginal K]
      apply tsum_congr
      intro n
      by_cases hn : n∈probe N Q a <;> simp [hn]
    _ = ∑n∈probe N Q a,((1 : ℝ)/(probe N Q a).card : ℂ)*f n := by
      rw [tsum_eq_sum (s := probe N Q a)
        (fun n hn => by simp only [if_neg hn,Complex.ofReal_zero,zero_mul])]
      apply sum_congr rfl
      intro n hn
      rw [if_pos hn]
    _ = _ := by
      unfold meanFinC
      rw [sum_div]
      apply sum_congr rfl
      intro n hn
      push_cast
      ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the absolute difference of two true conditional source means is bounded
by the original arithmetic mean of their pointwise absolute difference. -/
theorem complexSourceMeanDifferenceLe {N : ℝ} {Q : ℕ} (a : Fin Q)
    (f g : ℕ→ℂ) :
    ‖meanFinC (probe N Q a) f-meanFinC (probe N Q a) g‖≤
      classesMean N Q a.val (fun n => ‖f n-g n‖) := by
  unfold meanFinC
  rw [←sub_div,←sum_sub_distrib,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
finite window summation commutes with the original conditional AP mean,
without moving a norm through the outer average. -/
theorem sourceWindowAverageCommute {W : Type*} (V : Finset W) {N : ℝ} {Q : ℕ}
    (a : Fin Q) (f : ℕ→W→ℝ) :
    (∑v∈V,classesMean N Q a.val (fun n => f n v))/V.card=
      classesMean N Q a.val (fun n => (∑v∈V,f n v)/V.card) := by
  unfold classesMean
  simp only [←sum_div]
  rw [sum_comm]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the literal conditional AP mean is monotone for arbitrary real tests. -/
theorem sourceClassMeanMono {N : ℝ} {Q a : ℕ} {f g : ℕ→ℝ}
    (h : ∀n,f n≤g n) : classesMean N Q a f≤classesMean N Q a g :=
  div_le_div_of_nonneg_right (sum_le_sum fun n _ => h n) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
original conditional AP means preserve sums and constant multiples exactly. -/
theorem sourceClassMeanAdd {N : ℝ} {Q a : ℕ} (f g : ℕ→ℝ) :
    classesMean N Q a (fun n => f n+g n)=
      classesMean N Q a f+classesMean N Q a g := by
  unfold classesMean
  rw [sum_add_distrib,add_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
an actual coloured source makes its literal conditional mean a probability mean. -/
theorem coloredSourceClassMeanConst {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes→B}
    {a : Fin Q} (K : ColorModelCoupling N ξ Q T primes color a)
    (C : ℝ) (hC : 0≤C) : classesMean N Q a.val (fun _ => C)=C := by
  rw [←coloredSourceMean K (fun _ => C) C (fun _ => hC) (fun _ => le_rfl)]
  exact (K.law.sum.mul_right C).tsum_eq.trans (one_mul C)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.coloredSourceMeanC
