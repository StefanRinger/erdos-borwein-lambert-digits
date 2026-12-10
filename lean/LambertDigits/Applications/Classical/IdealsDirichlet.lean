import LambertDigits.Applications.Classical.IdealsArithmetic
import LambertDigits.Applications.Classical.IdealsZetaPole
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The actual real ideal Dirichlet series

Norm counting, convergence throughout the half-line `s > 1`, identification
with Mathlib's Dedekind zeta function, and the actual Euler product.
Convergence comes from the linear ideal-counting asymptotic, rather than
the coarse individual bound sufficient for Lambert series.
-/

noncomputable section
open Filter Finset Asymptotics
open scoped Topology NumberField BigOperators Classical
universe u

namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K]

def idealNormFiberEquivAll {n : ℕ} (hn : n ≠ 0) :
    IdealNormFiber K n ≃ {I : Ideal (𝓞 K) // I.absNorm = n} where
  toFun I := ⟨I.1.1, I.2⟩
  invFun I := ⟨⟨I.1, by
    intro h
    apply hn
    have hh := I.2
    rw [h, Ideal.absNorm_bot] at hh
    exact hh.symm⟩, I.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem idealNormCount_eq_card {n : ℕ} (hn : n ≠ 0) :
    idealNormCount K n = Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} :=
  Nat.card_congr (idealNormFiberEquivAll K hn)

theorem idealNormCount_prefix_asymptotic :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, (idealNormCount K k : ℝ)) / (n : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
  have hbase : Tendsto (fun n : ℕ =>
      (∑ k ∈ Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // I.absNorm = k} : ℝ)) / (n : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  apply hbase.congr
  intro n
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [idealNormCount_eq_card K (by have := (Finset.mem_Icc.mp hk).1; omega)]

theorem idealNormCount_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (idealNormCount K n : ℂ)) s := by
  apply LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n => (idealNormCount K n : ℝ)) ?_
    (fun n => Nat.cast_nonneg _) zero_le_one hs
  exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (by simpa using idealNormCount_prefix_asymptotic K)

def idealNormDirichletTerm (s : ℝ) (n : ℕ) : ℝ :=
  (idealNormCount K n : ℝ) / (n : ℝ) ^ s

def idealRealZeta (s : ℝ) : ℝ := ∑' n : ℕ, idealNormDirichletTerm K s n

@[simp] theorem idealNormDirichletTerm_zero (s : ℝ) :
    idealNormDirichletTerm K s 0 = 0 := by
  simp [idealNormDirichletTerm]

@[simp] theorem idealNormDirichletTerm_one (s : ℝ) :
    idealNormDirichletTerm K s 1 = 1 := by
  simp [idealNormDirichletTerm]

theorem idealNormDirichletTerm_nonneg (s : ℝ) (n : ℕ) :
    0 ≤ idealNormDirichletTerm K s n := by
  exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem idealNormDirichletTerm_mul (s : ℝ) {m n : ℕ} (hmn : m.Coprime n) :
    idealNormDirichletTerm K s (m * n) =
      idealNormDirichletTerm K s m * idealNormDirichletTerm K s n := by
  simp only [idealNormDirichletTerm, idealNormCount_mul K hmn,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_div_mul_comm]

theorem idealNormDirichletTerm_summable {s : ℝ} (hs : 1 < s) :
    Summable (idealNormDirichletTerm K s) := by
  have hh := (idealNormCount_LSeriesSummable K (s := (s : ℂ)) hs).norm
  apply hh.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp
  · simp [hn, idealNormDirichletTerm]

theorem idealRealZeta_eq_dedekindZeta (s : ℝ) :
    (idealRealZeta K s : ℂ) = NumberField.dedekindZeta K s := by
  rw [idealRealZeta, Complex.ofReal_tsum, NumberField.dedekindZeta,
    ← LSeries_congr (f := fun n => (idealNormCount K n : ℂ))
      (fun {n} hn => by rw [idealNormCount_eq_card K hn]),
    LSeries_def₀ (by simp)]
  apply tsum_congr
  intro n
  simp only [idealNormDirichletTerm, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]

theorem idealRealZeta_ge_one {s : ℝ} (hs : 1 < s) : 1 ≤ idealRealZeta K s := by
  have hh := (idealNormDirichletTerm_summable K hs).le_tsum
    (1 : ℕ) (fun n _ => idealNormDirichletTerm_nonneg K s n)
  simpa only [idealNormDirichletTerm_one, idealRealZeta] using hh

theorem idealRealZeta_pos {s : ℝ} (hs : 1 < s) : 0 < idealRealZeta K s :=
  zero_lt_one.trans_le (idealRealZeta_ge_one K hs)

theorem idealRealZeta_norm {s : ℝ} (hs : 1 < s) :
    ‖NumberField.dedekindZeta K s‖ = idealRealZeta K s := by
  rw [← idealRealZeta_eq_dedekindZeta K s, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (idealRealZeta_pos K hs)]

theorem idealRealZeta_log_pole :
    Tendsto (fun s : ℝ => Real.log (idealRealZeta K s) + Real.log (s - 1))
      (𝓝[>] 1) (𝓝 (Real.log (NumberField.dedekindZeta_residue K))) := by
  apply (dedekindZeta_logNorm_pole K).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [idealRealZeta_norm K hs]

def idealEulerFactor (s : ℝ) (p : ℕ) : ℝ :=
  ∑' v : ℕ, idealNormDirichletTerm K s (p ^ v)

theorem idealRealZeta_eulerProduct {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => idealEulerFactor K s p) (idealRealZeta K s) :=
  EulerProduct.eulerProduct_hasProd (idealNormDirichletTerm_one K s)
    (fun {_ _} h => idealNormDirichletTerm_mul K s h)
    (idealNormDirichletTerm_summable K hs).norm (idealNormDirichletTerm_zero K s)

#print axioms idealNormCount_prefix_asymptotic
#print axioms idealNormCount_LSeriesSummable
#print axioms idealRealZeta_eq_dedekindZeta
#print axioms idealRealZeta_log_pole
#print axioms idealRealZeta_eulerProduct

end LambertDigits.Applications.Classical
