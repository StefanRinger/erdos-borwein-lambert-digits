import LambertDigits.Binary.FiniteSources
import LambertDigits.Collision.MarksAutocorrelation

/-!
# Finite autocorrelation along one source phase

For a source period `t*M`, increments `t*b` preserve the phase modulo t.
The exact mean autocorrelation is therefore `t * sum ξ, δξ²`, with δξ
the original (unconditioned) source density in phase ξ. This is the finite
algebra needed after dividing the binary proxy collision equation by t.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.FiniteAutocorrelation
open LambertDigits.Collision

variable {t M : ℕ} [NeZero M]

def fiberWeight (f : ℕ → ℝ) (t M : ℕ) (ξ : Fin t) (a : ZMod M) : ℝ :=
  f (ξ.val + t * a.val)

def fiberCorrelation (f : ℕ → ℝ) (t M : ℕ) [NeZero M]
    (ξ : Fin t) (b : ZMod M) : ℝ :=
  (M : ℝ)⁻¹ * ∑ a : ZMod M, fiberWeight f t M ξ a * fiberWeight f t M ξ (a + b)

def phaseDensity (f : ℕ → ℝ) (t M : ℕ) [NeZero M] (ξ : Fin t) : ℝ :=
  (t : ℝ)⁻¹ * ((M : ℝ)⁻¹ * ∑ a : ZMod M, fiberWeight f t M ξ a)

def phaseCorrelationReal (f : ℕ → ℝ) (t M : ℕ) [NeZero M] (b : ZMod M) : ℝ :=
  (t : ℝ)⁻¹ * ∑ ξ : Fin t, fiberCorrelation f t M ξ b

def phaseCorrelation (f : ℕ → ℝ) (t M : ℕ) [NeZero M] (b : ℤ) : ℂ :=
  (phaseCorrelationReal f t M (b : ZMod M) : ℂ)

theorem phaseCorrelation_mean (f : ℕ → ℝ) (ht : 0 < t) :
    (M : ℝ)⁻¹ * ∑ b : ZMod M, phaseCorrelationReal f t M b =
      (t : ℝ) * ∑ ξ : Fin t, phaseDensity f t M ξ ^ 2 := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  calc
    _ = (t : ℝ)⁻¹ * ∑ ξ : Fin t,
        (M : ℝ)⁻¹ * ∑ b : ZMod M, fiberCorrelation f t M ξ b := by
      simp only [phaseCorrelationReal, ← mul_sum]
      rw [sum_comm]
      ring
    _ = (t : ℝ)⁻¹ * ∑ ξ : Fin t,
        ((M : ℝ)⁻¹ * ∑ a : ZMod M, fiberWeight f t M ξ a) ^ 2 := by
      congr 1
      apply sum_congr rfl
      intro ξ _
      exact periodic_autocorrelation_mean (fiberWeight f t M ξ) (M : ℝ)⁻¹
    _ = _ := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro ξ _
      unfold phaseDensity
      field_simp

theorem phaseCorrelation_periodic (f : ℕ → ℝ) :
    Function.Periodic (phaseCorrelation f t M) (M : ℤ) := by
  intro b
  simp only [phaseCorrelation, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

theorem phaseCorrelation_even (f : ℕ → ℝ) (b : ℤ) :
    phaseCorrelation f t M (-b) = phaseCorrelation f t M b := by
  unfold phaseCorrelation phaseCorrelationReal
  congr 2
  apply sum_congr rfl
  intro ξ _
  unfold fiberCorrelation
  rw [Int.cast_neg, periodic_autocorrelation_neg]

theorem phaseCorrelation_periodMean (f : ℕ → ℝ) (ht : 0 < t) :
    periodicWeightMean M (phaseCorrelation f t M) =
      ((t : ℝ) * ∑ ξ : Fin t, phaseDensity f t M ξ ^ 2 : ℝ) := by
  have hm := phaseCorrelation_mean (M := M) f ht
  rw [sum_zmod_eq_sum_fin] at hm
  have hm' := congrArg (fun x : ℝ => (x : ℂ)) hm
  simpa only [periodicWeightMean, phaseCorrelation, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow,
    Int.cast_natCast] using hm'

theorem fiberCorrelation_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (ξ : Fin t) (b : ZMod M) : 0 ≤ fiberCorrelation f t M ξ b := by
  apply mul_nonneg (by positivity)
  exact sum_nonneg (fun a _ => mul_nonneg (hf _) (hf _))

theorem fiberCorrelation_le_one (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hf1 : ∀ n, f n ≤ 1) (ξ : Fin t) (b : ZMod M) :
    fiberCorrelation f t M ξ b ≤ 1 := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hs : (∑ a : ZMod M, fiberWeight f t M ξ a * fiberWeight f t M ξ (a + b)) ≤ (M : ℝ) := by
    calc
      _ ≤ ∑ _a : ZMod M, (1 : ℝ) := by
        apply sum_le_sum
        intro a _
        exact mul_le_one₀ (hf1 _) (hf0 _) (hf1 _)
      _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (M : ℝ)⁻¹)).trans_eq
    (inv_mul_cancel₀ hM0)

theorem phaseCorrelationReal_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (b : ZMod M) : 0 ≤ phaseCorrelationReal f t M b := by
  exact mul_nonneg (by positivity) (sum_nonneg fun ξ _ => fiberCorrelation_nonneg f hf ξ b)

theorem phaseCorrelationReal_le_one (f : ℕ → ℝ) (ht : 0 < t)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) (b : ZMod M) :
    phaseCorrelationReal f t M b ≤ 1 := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hs : (∑ ξ : Fin t, fiberCorrelation f t M ξ b) ≤ (t : ℝ) := by
    calc
      _ ≤ ∑ _ξ : Fin t, (1 : ℝ) := sum_le_sum fun ξ _ => fiberCorrelation_le_one f hf0 hf1 ξ b
      _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (t : ℝ)⁻¹)).trans_eq
    (inv_mul_cancel₀ ht0)

theorem phaseCorrelation_norm_le_one (f : ℕ → ℝ) (ht : 0 < t)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) (b : ℤ) :
    ‖phaseCorrelation f t M b‖ ≤ 1 := by
  rw [phaseCorrelation, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (phaseCorrelationReal_nonneg f hf0 _)]
  exact phaseCorrelationReal_le_one f ht hf0 hf1 _

theorem sum_mixed_radix {A : Type*} [AddCommMonoid A] (t M : ℕ) (F : ℕ → A) :
    (∑ ξ : Fin t, ∑ a : Fin M, F (ξ.val + t * a.val)) =
      ∑ n : Fin (t * M), F n.val := by
  rw [sum_comm]
  have he : (∑ a : Fin M, ∑ ξ : Fin t, F (ξ.val + t * a.val)) =
      ∑ n : Fin (M * t), F n.val := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
  rw [Fin.sum_univ_eq_sum_range F] at he ⊢
  simpa only [Nat.mul_comm] using he

theorem fiberWeight_natCast (f : ℕ → ℝ)
    (hper : Function.Periodic f (t * M)) (ξ : Fin t) (n : ℕ) :
    fiberWeight f t M ξ (n : ZMod M) = f (ξ.val + t * n) := by
  have hF : Function.Periodic (fun n => f (ξ.val + t * n)) M := by
    intro n
    convert hper (ξ.val + t * n) using 1 <;> congr 1 <;> ring
  unfold fiberWeight
  rw [ZMod.val_natCast]
  exact hF.map_mod_nat n

/-- Exact natural-source average of pairs at distance `t*b`. -/
theorem phaseCorrelation_nat_sourceMean (f : ℕ → ℝ)
    (hper : Function.Periodic f (t * M)) (b : ℕ) :
    phaseCorrelationReal f t M (b : ZMod M) =
      LambertDigits.Arithmetic.Model.residueAverage (t * M) (fun n => f n * f (n + t * b)) := by
  have hs : (∑ ξ : Fin t, ∑ a : ZMod M,
      fiberWeight f t M ξ a * fiberWeight f t M ξ (a + (b : ZMod M))) =
      ∑ n : Fin (t * M), f n.val * f (n.val + t * b) := by
    calc
      _ = ∑ ξ : Fin t, ∑ a : Fin M,
          f (ξ.val + t * a.val) * f (ξ.val + t * (a.val + b)) := by
        apply sum_congr rfl
        intro ξ _
        rw [sum_zmod_eq_sum_fin]
        simp_rw [← Nat.cast_add, fiberWeight_natCast f hper]
      _ = ∑ ξ : Fin t, ∑ a : Fin M,
          f (ξ.val + t * a.val) * f ((ξ.val + t * a.val) + t * b) := by
        congr 1
        funext ξ
        congr 1
        funext a
        rw [Nat.mul_add, Nat.add_assoc]
      _ = _ := sum_mixed_radix t M (fun n => f n * f (n + t * b))
  unfold phaseCorrelationReal fiberCorrelation
  rw [← mul_sum, hs, Fin.sum_univ_eq_sum_range (fun n => f n * f (n + t * b))]
  simp only [LambertDigits.Arithmetic.Model.residueAverage, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The phase density uses the full source normalization `1/(t*M)`. -/
theorem phaseDensity_nat_sourceMean (f : ℕ → ℝ) (ξ : Fin t) :
    phaseDensity f t M ξ = LambertDigits.Arithmetic.Model.residueAverage (t * M)
      (fun n => if n % t = ξ.val then f n else 0) := by
  have hsum : (∑ n : Fin (t * M), if n.val % t = ξ.val then f n.val else 0) =
      ∑ a : ZMod M, fiberWeight f t M ξ a := by
    rw [← sum_mixed_radix t M (fun n => if n % t = ξ.val then f n else 0)]
    calc
      _ = ∑ a : Fin M, f (ξ.val + t * a.val) := by
        rw [sum_eq_single ξ]
        · simp only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_eq_of_lt ξ.isLt, if_true]
        · intro ζ _ hζ
          apply sum_eq_zero
          intro a _
          have hne : ζ.val ≠ ξ.val := fun hh => hζ (Fin.ext hh)
          simp only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_eq_of_lt ζ.isLt,
            if_neg hne]
        · simp
      _ = _ := by
        rw [sum_zmod_eq_sum_fin]
        apply sum_congr rfl
        intro a _
        simp only [fiberWeight, ZMod.val_natCast_of_lt a.isLt]
  unfold phaseDensity LambertDigits.Arithmetic.Model.residueAverage
  rw [← Fin.sum_univ_eq_sum_range (fun n => if n % t = ξ.val then f n else 0), hsum]
  simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms phaseCorrelation_mean
#print axioms phaseCorrelation_periodMean
#print axioms phaseCorrelation_nat_sourceMean
#print axioms phaseDensity_nat_sourceMean

end LambertDigits.Binary.FiniteAutocorrelation
