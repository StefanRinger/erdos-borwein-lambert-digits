import LambertDigits.NumberFields.Binary.TwistedIdeals.RealCharacter
import LambertDigits.Applications.Classical.IdealsDirichlet

/-! # The genuine twisted ideal Dirichlet series and its Euler product -/
noncomputable section
open LambertDigits.Applications.Classical
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)

def twistedCoefficient (n : ℕ) : ℂ := (idealNormCount K n : ℂ) * χ (n : ZMod q)

def twistedDirichletTerm (s : ℝ) (n : ℕ) : ℝ :=
  realCharacter χ (n : ZMod q) * idealNormDirichletTerm K s n

def twistedRealSeries (s : ℝ) : ℝ := ∑' n : ℕ, twistedDirichletTerm K χ s n

def twistedEulerFactor (s : ℝ) (p : ℕ) : ℝ :=
  ∑' v : ℕ, twistedDirichletTerm K χ s (p ^ v)

@[simp] theorem twistedCoefficient_zero : twistedCoefficient K χ 0 = 0 := by
  simp [twistedCoefficient]

@[simp] theorem twistedDirichletTerm_zero (s : ℝ) : twistedDirichletTerm K χ s 0 = 0 := by
  simp [twistedDirichletTerm]

@[simp] theorem twistedDirichletTerm_one (s : ℝ) : twistedDirichletTerm K χ s 1 = 1 := by
  simp [twistedDirichletTerm]

include hχ

theorem twistedDirichletTerm_mul (s : ℝ) {m n : ℕ} (hmn : m.Coprime n) :
    twistedDirichletTerm K χ s (m * n) =
      twistedDirichletTerm K χ s m * twistedDirichletTerm K χ s n := by
  simp only [twistedDirichletTerm, realCharacter_nat_mul χ hχ,
    idealNormDirichletTerm_mul K s hmn]
  ring

theorem twistedDirichletTerm_abs_le (s : ℝ) (n : ℕ) :
    |twistedDirichletTerm K χ s n| ≤ idealNormDirichletTerm K s n := by
  rw [twistedDirichletTerm, abs_mul, abs_of_nonneg (idealNormDirichletTerm_nonneg K s n)]
  exact mul_le_of_le_one_left (idealNormDirichletTerm_nonneg K s n)
    (realCharacter_abs_le_one χ hχ _)

theorem twistedDirichletTerm_summable {s : ℝ} (hs : 1 < s) :
    Summable (twistedDirichletTerm K χ s) := by
  apply (idealNormDirichletTerm_summable K hs).of_norm_bounded
  intro n
  simpa only [Real.norm_eq_abs] using twistedDirichletTerm_abs_le K χ hχ s n

theorem twistedCoefficient_term (s : ℝ) (n : ℕ) :
    LSeries.term (twistedCoefficient K χ) s n = (twistedDirichletTerm K χ s n : ℂ) := by
  by_cases hn : n = 0
  · subst n; simp
  · rw [LSeries.term_of_ne_zero hn]
    simp only [twistedCoefficient, twistedDirichletTerm, idealNormDirichletTerm,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_cpow (Nat.cast_nonneg n), realCharacter_cast χ hχ]
    ring

theorem twistedCoefficient_LSeriesSummable {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (twistedCoefficient K χ) s := by
  apply (Complex.summable_ofReal.mpr (twistedDirichletTerm_summable K χ hχ hs)).congr
  intro n
  exact (twistedCoefficient_term K χ hχ s n).symm

theorem twistedRealSeries_eq_LSeries (s : ℝ) :
    (twistedRealSeries K χ s : ℂ) = LSeries (twistedCoefficient K χ) s := by
  rw [twistedRealSeries, Complex.ofReal_tsum]
  exact tsum_congr (fun n => (twistedCoefficient_term K χ hχ s n).symm)

theorem twistedRealSeries_eulerProduct {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => twistedEulerFactor K χ s p) (twistedRealSeries K χ s) :=
  EulerProduct.eulerProduct_hasProd (twistedDirichletTerm_one K χ s)
    (fun {_ _} h => twistedDirichletTerm_mul K χ hχ s h)
    (twistedDirichletTerm_summable K χ hχ hs).norm (twistedDirichletTerm_zero K χ s)

end LambertDigits.NumberFields.Binary.TwistedIdeals
