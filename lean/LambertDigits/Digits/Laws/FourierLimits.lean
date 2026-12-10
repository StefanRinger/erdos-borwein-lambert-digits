import LambertDigits.Digits.Laws.Marks
import LambertDigits.Digits.Laws.IntegerMarksDensities
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Consistent mark densities and limits of Poisson products

The natural density of the actual marks gives consistency at every
finite residue class resolution. For each integer frequency, the finite
Poisson products are therefore expressed through partial sums of an
absolutely convergent exponent series. This extension requires no further assumption.

The series initially defined using finite residue class resolutions is
then identified with the distribution of exact integer marks. This
identification also follows from the same natural density assumption.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

/-- A finite mark observable as a sum over all sources. -/
theorem sum_residue_observable (R : ℕ) (hR : 1 ≤ R) (N : ℕ) (f : ℕ → ℂ) :
    (∑ γ : OddResidue R,
      (((Icc 1 N).filter (fun n => markU n % 2 ^ R = γ.val.val)).card : ℂ) *
        f γ.val.val) = ∑ n ∈ Icc 1 N, f (markU n % 2 ^ R) := by
  have hs : ∀ n ∈ Icc 1 N, n ≠ 0 := by
    intro n hn
    exact Nat.ne_of_gt (mem_Icc.mp hn).1
  simpa only [sum_const, nsmul_eq_mul] using
    sum_residue_function R hR (Icc 1 N) hs f

/-- Finite natural mark densities determine every fixed observable. -/
theorem marksDensities.observable_tendsto {π : MarkDensity} (hπ : marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) (f : ℕ → ℂ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, f (markU n % 2 ^ R)) / (N : ℂ)) atTop
      (𝓝 (∑ γ : OddResidue R, (π R γ : ℂ) * f γ.val.val)) := by
  have hlim := tendsto_finsetSum (univ : Finset (OddResidue R))
    (fun γ _ => ((Complex.continuous_ofReal.tendsto (π R γ)).comp
      (hπ R hR γ)).mul_const (f γ.val.val))
  refine hlim.congr (fun N => ?_)
  simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← sum_residue_observable R hR N f, sum_div]
  apply sum_congr rfl
  intro γ _
  ring

/-- Refining the resolution does not change an observable periodic modulo `2^j`. -/
theorem marksDensities.observable_consistent {π : MarkDensity} (hπ : marksDensities π)
    (j R : ℕ) (hj : 1 ≤ j) (hjR : j ≤ R) (f : ℕ → ℂ)
    (hf : ∀ n, f (n % 2 ^ j) = f n) :
    (∑ γ : OddResidue R, (π R γ : ℂ) * f γ.val.val) =
      ∑ γ : OddResidue j, (π j γ : ℂ) * f γ.val.val := by
  have hpow : 2 ^ j ∣ 2 ^ R := by
    refine ⟨2 ^ (R - j), ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hjR]
  have hsum (N : ℕ) :
      (∑ n ∈ Icc 1 N, f (markU n % 2 ^ R)) =
        ∑ n ∈ Icc 1 N, f (markU n % 2 ^ j) := by
    apply sum_congr rfl
    intro n _
    calc
      f (markU n % 2 ^ R) = f ((markU n % 2 ^ R) % 2 ^ j) := (hf _).symm
      _ = _ := congrArg f (Nat.mod_mod_of_dvd (markU n) hpow)
  have hRlim := hπ.observable_tendsto R (hj.trans hjR) f
  have hjlim := hπ.observable_tendsto j hj f
  have hfun : (fun N : ℕ => (∑ n ∈ Icc 1 N, f (markU n % 2 ^ R)) / (N : ℂ)) =
      (fun N : ℕ => (∑ n ∈ Icc 1 N, f (markU n % 2 ^ j)) / (N : ℂ)) := by
    funext N
    rw [hsum]
  rw [hfun] at hRlim
  exact tendsto_nhds_unique hRlim hjlim

/-- Concrete consistency of the individual residue class probabilities. -/
theorem marksDensities.residue_consistent {π : MarkDensity} (hπ : marksDensities π)
    (j R : ℕ) (hj : 1 ≤ j) (hjR : j ≤ R) (δ : OddResidue j) :
    (∑ γ ∈ (univ : Finset (OddResidue R)).filter
      (fun γ => γ.val.val % 2 ^ j = δ.val.val), π R γ) = π j δ := by
  classical
  let f : ℕ → ℂ := fun n => if n % 2 ^ j = δ.val.val then 1 else 0
  have hf : ∀ n, f (n % 2 ^ j) = f n := by intro n; simp [f]
  have h := hπ.observable_consistent j R hj hjR f hf
  have hright : (∑ γ : OddResidue j, (π j γ : ℂ) * f γ.val.val) = (π j δ : ℂ) := by
    rw [sum_eq_single δ]
    · simp [f, Nat.mod_eq_of_lt δ.val.isLt]
    · intro γ _ hγ
      have hne : γ.val.val ≠ δ.val.val := by
        intro heq
        apply hγ
        apply Subtype.ext
        exact Fin.ext heq
      simp [f, Nat.mod_eq_of_lt γ.val.isLt, hne]
    · simp
  rw [hright] at h
  have hr := congrArg Complex.re h
  have hleft : (∑ γ : OddResidue R, (π R γ : ℂ) * f γ.val.val).re =
      ∑ γ : OddResidue R, if γ.val.val % 2 ^ j = δ.val.val then π R γ else 0 := by
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro γ _
    dsimp [f]
    split_ifs <;> simp
  rw [hleft] at hr
  simpa only [sum_filter, Complex.ofReal_re] using hr

/-- The character of one binary column, minus one. -/
def binaryColumnCharacter (k : ℤ) (j n : ℕ) : ℂ :=
  phaseChar ((k : ℝ) * (n : ℝ) / (2 : ℝ) ^ j) - 1

/-- A binary column sees exactly the mark modulo its own resolution. -/
theorem binaryColumnCharacter_mod (k : ℤ) (j n : ℕ) :
    binaryColumnCharacter k j (n % 2 ^ j) = binaryColumnCharacter k j n := by
  have hdec : (n : ℝ) = (n % 2 ^ j : ℕ) + (2 : ℝ) ^ j * (n / 2 ^ j : ℕ) := by
    have h := Nat.mod_add_div n (2 ^ j)
    exact_mod_cast h.symm
  have hden : (2 : ℝ) ^ j ≠ 0 := by positivity
  have heq : (k : ℝ) * (n : ℝ) / (2 : ℝ) ^ j =
      (k : ℝ) * (n % 2 ^ j : ℕ) / (2 : ℝ) ^ j +
        ((k * (n / 2 ^ j : ℕ) : ℤ) : ℝ) := by
    rw [hdec]
    simp only [Int.cast_mul, Int.cast_natCast]
    field_simp
  unfold binaryColumnCharacter
  rw [heq, phaseChar_add_intCast]

/-- A Lipschitz bound for the column character with an explicit constant. -/
theorem norm_binaryColumnCharacter_le (k : ℤ) (j n : ℕ) :
    ‖binaryColumnCharacter k j n‖ ≤
      2 * Real.pi * |(k : ℝ)| * (n : ℝ) / (2 : ℝ) ^ j := by
  have h := norm_phaseChar_sub_le ((k : ℝ) * (n : ℝ) / (2 : ℝ) ^ j) 0
  simp only [phaseChar_zero, sub_zero] at h
  have habs : |(k : ℝ) * (n : ℝ) / (2 : ℝ) ^ j| =
      |(k : ℝ)| * (n : ℝ) / (2 : ℝ) ^ j := by
    simp only [abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n),
      abs_pow, Nat.abs_ofNat]
  rw [habs] at h
  simpa only [binaryColumnCharacter, mul_div_assoc, mul_assoc] using h

/-- The column exponent at any sufficiently fine resolution. -/
def poissonColumnExponent (π : MarkDensity) (R j : ℕ) (k : ℤ) : ℂ :=
  ∑ γ : OddResidue R, (π R γ : ℂ) * binaryColumnCharacter k j γ.val.val

/-- Canonical resolution `j+1` for the column with zero based index `j`. -/
def betaTau (π : MarkDensity) (k : ℤ) (j : ℕ) : ℂ :=
  poissonColumnExponent π (j + 1) (j + 1) k

/-- The same column has exactly the same exponent at a finer mark resolution. -/
theorem marksDensities.columnExponent_consistent {π : MarkDensity} (hπ : marksDensities π)
    (j R : ℕ) (hj : 1 ≤ j) (hjR : j ≤ R) (k : ℤ) :
    poissonColumnExponent π R j k = poissonColumnExponent π j j k :=
  hπ.observable_consistent j R hj hjR (binaryColumnCharacter k j)
    (binaryColumnCharacter_mod k j)

/-- The first mark moment controls each individual column geometrically. -/
theorem marksDensities.norm_betaTau_le {π : MarkDensity} (hπ : marksDensities π)
    (k : ℤ) (j : ℕ) :
    ‖betaTau π k j‖ ≤ (8 * Real.pi * |(k : ℝ)|) / (2 : ℝ) ^ (j + 1) := by
  have hnonneg := hπ.nonneg (j + 1) (by omega)
  have hmoment := hπ.moment_le_four (j + 1) (by omega)
  have hterm (γ : OddResidue (j + 1)) :
      ‖(π (j + 1) γ : ℂ) * binaryColumnCharacter k (j + 1) γ.val.val‖ ≤
        (2 * Real.pi * |(k : ℝ)| / (2 : ℝ) ^ (j + 1)) *
          (π (j + 1) γ * (γ.val.val : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg γ)]
    calc
      _ ≤ π (j + 1) γ *
          (2 * Real.pi * |(k : ℝ)| * (γ.val.val : ℝ) / (2 : ℝ) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left (norm_binaryColumnCharacter_le k (j + 1) γ.val.val)
          (hnonneg γ)
      _ = _ := by ring
  unfold betaTau poissonColumnExponent
  calc
    _ ≤ ∑ γ : OddResidue (j + 1),
        ‖(π (j + 1) γ : ℂ) * binaryColumnCharacter k (j + 1) γ.val.val‖ :=
      norm_sum_le _ _
    _ ≤ ∑ γ : OddResidue (j + 1),
        (2 * Real.pi * |(k : ℝ)| / (2 : ℝ) ^ (j + 1)) *
          (π (j + 1) γ * (γ.val.val : ℝ)) := sum_le_sum (fun γ _ => hterm γ)
    _ = (2 * Real.pi * |(k : ℝ)| / (2 : ℝ) ^ (j + 1)) *
        (∑ γ : OddResidue (j + 1), π (j + 1) γ * (γ.val.val : ℝ)) := by
      rw [mul_sum]
    _ ≤ (2 * Real.pi * |(k : ℝ)| / (2 : ℝ) ^ (j + 1)) * 4 :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = _ := by ring

/-- The canonical exponent series is absolutely summable for every integer frequency. -/
theorem marksDensities.summable_norm_betaTau {π : MarkDensity} (hπ : marksDensities π)
    (k : ℤ) : Summable (fun j : ℕ => ‖betaTau π k j‖) := by
  have hs : Summable (fun j : ℕ =>
      (8 * Real.pi * |(k : ℝ)|) / (2 : ℝ) ^ (j + 1)) := by
    convert summable_geometric_two' (8 * Real.pi * |(k : ℝ)|) using 1
    funext j
    rw [pow_succ, div_div]
    congr 1
    ring
  exact Summable.of_nonneg_of_le (fun j => norm_nonneg _) (hπ.norm_betaTau_le k) hs

theorem marksDensities.summable_betaTau {π : MarkDensity} (hπ : marksDensities π)
    (k : ℤ) : Summable (betaTau π k) := (hπ.summable_norm_betaTau k).of_norm

/-- The interface angles are exactly the binary column characters. -/
theorem expI_thetaTau_sub_one (R : ℕ) (k : ℤ) (j : Fin R) (γ : OddResidue R) :
    expI (thetaTau R k j γ) - 1 = binaryColumnCharacter k (j.val + 1) γ.val.val := by
  unfold thetaTau binaryColumnCharacter
  have hangle : 2 * Real.pi * (k : ℝ) * (γ.val.val : ℝ) / 2 ^ (j.val + 1) =
      2 * Real.pi * ((k : ℝ) * (γ.val.val : ℝ) / 2 ^ (j.val + 1)) := by ring
  rw [hangle, expI_two_pi]

/-- The product at resolution R contains exactly the first R fixed exponents. -/
theorem marksDensities.poissonTau_eq_exp_sum {π : MarkDensity} (hπ : marksDensities π)
    (R : ℕ) (k : ℤ) :
    poissonTau π R (thetaTau R k) = Complex.exp (∑ j ∈ range R, betaTau π k j) := by
  unfold poissonTau
  simp_rw [← Complex.exp_sum, expI_thetaTau_sub_one]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  exact hπ.columnExponent_consistent (j.val + 1) R (by omega) (by omega) k

/-- An explicit limit in terms of consistent finite mark densities. -/
def fourierLimitTau (π : MarkDensity) (k : ℤ) : ℂ :=
  Complex.exp (∑' j : ℕ, betaTau π k j)

/-- The full product over all columns is well defined. -/
theorem marksDensities.hasProd_exp_betaTau {π : MarkDensity} (hπ : marksDensities π)
    (k : ℤ) : HasProd (fun j : ℕ => Complex.exp (betaTau π k j)) (fourierLimitTau π k) := by
  have hs := (hπ.summable_betaTau k).hasSum
  have he := (Complex.continuous_exp.tendsto (∑' j : ℕ, betaTau π k j)).comp hs
  change Tendsto (fun s : Finset ℕ => ∏ j ∈ s, Complex.exp (betaTau π k j)) atTop
    (𝓝 (Complex.exp (∑' j : ℕ, betaTau π k j)))
  simpa only [Function.comp_def, Complex.exp_sum, SummationFilter.unconditional] using he

/-- Only after the fixed arithmetic tests is R sent to infinity: convergence of the Poisson product. -/
theorem marksDensities.tendsto_poissonTau {π : MarkDensity} (hπ : marksDensities π)
    (k : ℤ) : Tendsto (fun R : ℕ => poissonTau π R (thetaTau R k)) atTop
      (𝓝 (fourierLimitTau π k)) := by
  have hs := (hπ.summable_betaTau k).hasSum.tendsto_sum_nat
  have he := (Complex.continuous_exp.tendsto (∑' j : ℕ, betaTau π k j)).comp hs
  simpa only [Function.comp_def, fourierLimitTau, hπ.poissonTau_eq_exp_sum] using he

/-- The exponential representation excludes the value zero. -/
theorem fourierLimitTau_ne_zero (π : MarkDensity) (k : ℤ) : fourierLimitTau π k ≠ 0 :=
  Complex.exp_ne_zero _

/-- Zero frequency: the total mass is one. -/
@[simp] theorem fourierLimitTau_zero (π : MarkDensity) : fourierLimitTau π 0 = 1 := by
  simp [fourierLimitTau, betaTau, poissonColumnExponent, binaryColumnCharacter]

/-- Unmarked columns correspond to the one point mark distribution at mark one. -/
def betaMinus (k : ℤ) (j : ℕ) : ℂ := binaryColumnCharacter k (j + 1) 1

theorem norm_betaMinus_le (k : ℤ) (j : ℕ) :
    ‖betaMinus k j‖ ≤ (2 * Real.pi * |(k : ℝ)|) / (2 : ℝ) ^ (j + 1) := by
  simpa only [betaMinus, Nat.cast_one, mul_one] using norm_binaryColumnCharacter_le k (j + 1) 1

theorem summable_norm_betaMinus (k : ℤ) : Summable (fun j : ℕ => ‖betaMinus k j‖) := by
  have hs : Summable (fun j : ℕ =>
      (2 * Real.pi * |(k : ℝ)|) / (2 : ℝ) ^ (j + 1)) := by
    convert summable_geometric_two' (2 * Real.pi * |(k : ℝ)|) using 1
    funext j
    rw [pow_succ, div_div]
    congr 1
    ring
  exact Summable.of_nonneg_of_le (fun j => norm_nonneg _) (norm_betaMinus_le k) hs

theorem summable_betaMinus (k : ℤ) : Summable (betaMinus k) := (summable_norm_betaMinus k).of_norm

def fourierLimitMinus (k : ℤ) : ℂ := Complex.exp (∑' j : ℕ, betaMinus k j)

theorem poissonMinus_eq_exp_sum (R : ℕ) (k : ℤ) :
    poissonMinus R (thetaMinus R k) = Complex.exp (∑ j ∈ range R, betaMinus k j) := by
  unfold poissonMinus thetaMinus
  rw [← Complex.exp_sum, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold betaMinus binaryColumnCharacter
  simp only [Nat.cast_one, mul_one]
  have heq : 2 * Real.pi * (k : ℝ) / 2 ^ (j.val + 1) =
      2 * Real.pi * ((k : ℝ) / 2 ^ (j.val + 1)) := by ring
  rw [heq, expI_two_pi]

theorem hasProd_exp_betaMinus (k : ℤ) :
    HasProd (fun j : ℕ => Complex.exp (betaMinus k j)) (fourierLimitMinus k) := by
  have hs := (summable_betaMinus k).hasSum
  have he := (Complex.continuous_exp.tendsto (∑' j : ℕ, betaMinus k j)).comp hs
  change Tendsto (fun s : Finset ℕ => ∏ j ∈ s, Complex.exp (betaMinus k j)) atTop
    (𝓝 (Complex.exp (∑' j : ℕ, betaMinus k j)))
  simpa only [Function.comp_def, Complex.exp_sum, SummationFilter.unconditional] using he

theorem tendsto_poissonMinus (k : ℤ) :
    Tendsto (fun R : ℕ => poissonMinus R (thetaMinus R k)) atTop (𝓝 (fourierLimitMinus k)) := by
  have hs := (summable_betaMinus k).hasSum.tendsto_sum_nat
  have he := (Complex.continuous_exp.tendsto (∑' j : ℕ, betaMinus k j)).comp hs
  simpa only [Function.comp_def, fourierLimitMinus, poissonMinus_eq_exp_sum] using he

theorem fourierLimitMinus_ne_zero (k : ℤ) : fourierLimitMinus k ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem fourierLimitMinus_zero : fourierLimitMinus 0 = 1 := by
  simp [fourierLimitMinus, betaMinus, binaryColumnCharacter]

/-- The canonical column has the sum over exact integer marks given in the paper. -/
theorem marksDensities.hasSum_integerMarkColumn {π : MarkDensity} (hπ : marksDensities π)
    (k : ℤ) (j : ℕ) :
    HasSum (fun u : ℕ => (integerMarkDensity π hπ u : ℂ) *
      (phaseChar ((k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1))
      (betaTau π k j) := by
  have h := hasSum_integerMarkDensity_periodic_test π hπ (j + 1) (by omega)
    (binaryColumnCharacter k (j + 1))
  simp_rw [binaryColumnCharacter_mod] at h
  simpa only [betaTau, poissonColumnExponent, binaryColumnCharacter] using h

theorem marksDensities.betaTau_eq_integerMarkSeries {π : MarkDensity}
    (hπ : marksDensities π) (k : ℤ) (j : ℕ) :
    betaTau π k j = ∑' u : ℕ, (integerMarkDensity π hπ u : ℂ) *
      (phaseChar ((k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1) :=
  (hπ.hasSum_integerMarkColumn k j).tsum_eq.symm

/-- The complete product formula in terms of the exact mark distribution. -/
theorem marksDensities.hasProd_integerMarkColumns {π : MarkDensity}
    (hπ : marksDensities π) (k : ℤ) :
    HasProd (fun j : ℕ => Complex.exp (∑' u : ℕ,
      (integerMarkDensity π hπ u : ℂ) *
        (phaseChar ((k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1)))
      (fourierLimitTau π k) := by
  have h := hπ.hasProd_exp_betaTau k
  simpa only [hπ.betaTau_eq_integerMarkSeries] using h

theorem marksDensities.fourierLimitTau_eq_tprod {π : MarkDensity}
    (hπ : marksDensities π) (k : ℤ) :
    fourierLimitTau π k = ∏' j : ℕ, Complex.exp (∑' u : ℕ,
      (integerMarkDensity π hπ u : ℂ) *
        (phaseChar ((k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1)) :=
  (hπ.hasProd_integerMarkColumns k).tprod_eq.symm

/-- The finite products converge to the actual integer mark product formula. -/
theorem marksDensities.tendsto_poissonTau_integerMarks {π : MarkDensity}
    (hπ : marksDensities π) (k : ℤ) :
    Tendsto (fun R : ℕ => poissonTau π R (thetaTau R k)) atTop
      (𝓝 (∏' j : ℕ, Complex.exp (∑' u : ℕ,
        (integerMarkDensity π hπ u : ℂ) *
          (phaseChar ((k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1)))) := by
  rw [← hπ.fourierLimitTau_eq_tprod k]
  exact hπ.tendsto_poissonTau k

end
end LambertDigits.Digits.Laws
