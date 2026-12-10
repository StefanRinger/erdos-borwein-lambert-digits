import LambertDigits.Collision.MarksAutocorrelation
import LambertDigits.Additive.ScaledPeriodicPoissonLimit

/-! # Exact periodic pair weights for finitely many actual phases -/
noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal phase mass over the full fixed residue period. -/
def finiteColorMass (σ : ZMod q → ι) (r : ι) : ℝ :=
  (q : ℝ)⁻¹ * ∑ a : ZMod q, if σ a = r then 1 else 0

/-- The finite pair weight is the sum of the actual phase autocorrelations. -/
def finiteColorPairWeightReal (σ : ZMod q → ι) (b : ℤ) : ℝ :=
  ∑ r : ι, (q : ℝ)⁻¹ * ∑ a : ZMod q,
    (if σ a = r then (1 : ℝ) else 0) *
      (if σ (a + (b : ZMod q)) = r then (1 : ℝ) else 0)

/-- Complex embedding used by the already proved periodic kernel grid. -/
def finiteColorPairWeight (σ : ZMod q → ι) (b : ℤ) : ℂ :=
  (finiteColorPairWeightReal σ b : ℂ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Summing the separate phase indicators counts exactly equality of the
actual phase labels, with no correlation assumption. -/
theorem finiteColorPairIndicator (x y : ι) :
    (∑ r : ι, (if x = r then (1 : ℝ) else 0) *
      (if y = r then (1 : ℝ) else 0)) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp
  · simp [ite_mul, h, Ne.symm h]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The pair weight is the literal fraction of residues whose source and
shifted source have equal phase. -/
theorem finiteColorPairWeightRealEq (σ : ZMod q → ι) (b : ℤ) :
    finiteColorPairWeightReal σ b = (q : ℝ)⁻¹ *
      ∑ a : ZMod q, if σ a = σ (a + (b : ZMod q)) then (1 : ℝ) else 0 := by
  unfold finiteColorPairWeightReal
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro a ha
  exact finiteColorPairIndicator _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual fixed-period pair weight is nonnegative. -/
theorem finiteColorPairWeightNonneg (σ : ZMod q → ι) (b : ℤ) :
    0 ≤ finiteColorPairWeightReal σ b := by
  rw [finiteColorPairWeightRealEq]
  positivity

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual pair weight is bounded by one independently of its period. -/
theorem finiteColorPairWeightLeOne (σ : ZMod q → ι) (b : ℤ) :
    finiteColorPairWeightReal σ b ≤ 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [finiteColorPairWeightRealEq]
  calc
    _ ≤ (q : ℝ)⁻¹ * (∑ _a : ZMod q, (1 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro a ha
      split_ifs <;> norm_num
    _ = 1 := by simp [hq.ne']

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The complex test has the unit norm bound needed by the genuine coupling. -/
theorem finiteColorPairWeightNorm (σ : ZMod q → ι) (b : ℤ) :
    ‖finiteColorPairWeight σ b‖ ≤ 1 := by
  rw [finiteColorPairWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (finiteColorPairWeightNonneg σ b)]
  exact finiteColorPairWeightLeOne σ b

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Its period is the fixed residue period, chosen before the real scale. -/
theorem finiteColorPairWeightPeriodic (σ : ZMod q → ι) :
    Function.Periodic (finiteColorPairWeight σ) (q : ℤ) := by
  intro b
  simp only [finiteColorPairWeight, finiteColorPairWeightReal, Int.cast_add,
    Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact finite autocorrelation is even in the source gap. -/
theorem finiteColorPairWeightEven (σ : ZMod q → ι) (b : ℤ) :
    finiteColorPairWeight σ (-b) = finiteColorPairWeight σ b := by
  unfold finiteColorPairWeight finiteColorPairWeightReal
  congr 1
  apply sum_congr rfl
  intro r hr
  congr 1
  simpa only [Int.cast_neg] using
    periodic_autocorrelation_neg (fun a : ZMod q => if σ a = r then (1 : ℝ) else 0)
      (b : ZMod q)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The period mean of the genuine collision weight is the sum of the
squares of the genuine phase masses. -/
theorem finiteColorPairWeightMean (σ : ZMod q → ι) :
    periodicWeightMean q (finiteColorPairWeight σ) =
      ∑ r : ι, (finiteColorMass σ r : ℂ) ^ 2 := by
  have hmean (r : ι) := periodic_autocorrelation_mean
    (fun a : ZMod q => if σ a = r then (1 : ℝ) else 0) (q : ℝ)⁻¹
  have hmean' (r : ι) : (q : ℝ)⁻¹ *
      (∑ b : Fin q, (q : ℝ)⁻¹ * ∑ a : ZMod q,
        (if σ a = r then (1 : ℝ) else 0) *
          (if σ (a + (b.val : ZMod q)) = r then (1 : ℝ) else 0)) =
      finiteColorMass σ r ^ 2 := by
    simpa only [sum_zmod_eq_sum_fin, finiteColorMass] using hmean r
  unfold periodicWeightMean finiteColorPairWeight finiteColorPairWeightReal
  simp only [Complex.ofReal_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro r hr
  have hm := congrArg (fun x : ℝ => (x : ℂ)) (hmean' r)
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_pow, Int.cast_natCast] using hm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine period collision weights therefore have the exact positive
Poisson limit `(c/2)*sum(pi_r^2)`, uniformly at every inner real scale. -/
theorem finiteColorPeriodicPoissonUniform {c : ℕ} (hc : 0 < c)
    (σ : ZMod q → ι) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖scaledPeriodicPoissonSum c (finiteColorPairWeight σ)
          (ModelImport.mean (twoShiftPrimeWindow X u)) (L₀ X) (H X) -
        ((c : ℂ) * ∑ r : ι, (finiteColorMass σ r : ℂ) ^ 2) / 2‖ ≤ ε := by
  simpa only [finiteColorPairWeightMean] using
    scaledPeriodicPoissonUniform hc (Nat.pos_of_ne_zero (NeZero.ne q))
      (finiteColorPairWeight σ) (finiteColorPairWeightPeriodic σ)
      (finiteColorPairWeightNorm σ) (finiteColorPairWeightEven σ) ε hε

end LambertDigits.Additive
