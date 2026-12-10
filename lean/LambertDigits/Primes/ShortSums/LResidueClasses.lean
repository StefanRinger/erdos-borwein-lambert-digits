import LambertDigits.Primes.ShortSums.Assumptions
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # From uniform Hurwitz growth to all Dirichlet characters -/

noncomputable section
open Complex Set Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

/-- Positive representatives `1,...,q`, including the zero class
at q. The theorem also holds for q=1 and requires no primality assumption. -/
theorem sum_zmod_eq_sum_Icc {A : Type*} [AddCommMonoid A]
    {q : ℕ} [NeZero q] (f : ZMod q → A) :
    (∑ j : ZMod q, f j) = ∑ a ∈ Finset.Icc 1 q, f (a : ZMod q) := by
  have hrange (g : ZMod q → A) :
      (∑ a ∈ Finset.range q, g (a : ZMod q)) = ∑ j : ZMod q, g j := by
    apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
    · intro a ha
      exact Finset.mem_univ _
    · intro a ha b hb hab
      have hv := congrArg ZMod.val hab
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using hv
    · intro j _
      exact ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩
    · intro a ha
      rfl
  have hshift : (∑ j : ZMod q, f (j + 1)) = ∑ j : ZMod q, f j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) f
  rw [← hshift, ← hrange]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_comm 1]

theorem LFunction_eq_hurwitz_Icc {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    χ.LFunction s = (q : ℂ) ^ (-s) *
      ∑ a ∈ Finset.Icc 1 q, χ (a : ZMod q) *
        HurwitzZeta.hurwitzZeta (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) s := by
  rw [DirichletCharacter.LFunction, ZMod.LFunction, sum_zmod_eq_sum_Icc]
  simp only [ZMod.toAddCircle_natCast]

/-- Initial sum of the residue-class decomposition, with the required q-loss. -/
theorem sum_Icc_rpow_neg_le {q : ℕ} (hq : 1 ≤ q) {σ : ℝ} :
    (∑ a ∈ Finset.Icc 1 q, (a : ℝ) ^ (-σ)) ≤
      (q : ℝ) ^ (max 0 (1 - σ)) * (1 + Real.log (q : ℝ)) := by
  let η : ℝ := max 0 (1 - σ)
  have hη : 0 ≤ η := le_max_left _ _
  have hησ : 1 - σ ≤ η := le_max_right _ _
  have hterm (a : ℕ) (ha : a ∈ Finset.Icc 1 q) :
      (a : ℝ) ^ (-σ) ≤ (q : ℝ) ^ η * (a : ℝ)⁻¹ := by
    obtain ⟨ha₀, haq⟩ := Finset.mem_Icc.mp ha
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
    have haP : (0 : ℝ) < a := lt_of_lt_of_le zero_lt_one haR
    have haqR : (a : ℝ) ≤ q := by exact_mod_cast haq
    calc
      (a : ℝ) ^ (-σ) = (a : ℝ) ^ (1 - σ) * (a : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add haP]
        congr 1
        ring
      _ ≤ (a : ℝ) ^ η * (a : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le haR hησ)
          (inv_nonneg.mpr haP.le)
      _ ≤ (q : ℝ) ^ η * (a : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow haP.le haqR hη)
          (inv_nonneg.mpr haP.le)
  calc
    (∑ a ∈ Finset.Icc 1 q, (a : ℝ) ^ (-σ))
      ≤ ∑ a ∈ Finset.Icc 1 q, (q : ℝ) ^ η * (a : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = (q : ℝ) ^ η * (harmonic q : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ (q : ℝ) ^ η * (1 + Real.log (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) (Real.rpow_nonneg (by positivity) _)

/-- Every uniform Hurwitz remainder bound transfers exactly to
the residue classes. The initial Dirichlet-polynomial part remains visible. -/
theorem norm_LFunction_le_initial_add {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (H : ℝ)
    (hH : ∀ u : ℝ, 0 < u → u ≤ 1 →
      ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s - (u : ℂ) ^ (-s)‖ ≤ H) :
    ‖χ.LFunction s‖ ≤ (∑ a ∈ Finset.Icc 1 q, (a : ℝ) ^ (-s.re)) +
      (q : ℝ) ^ (1 - s.re) * H := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hqn : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
    simpa only [Complex.ofReal_natCast, Complex.neg_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos hq (-s)
  have hterm (a : ℕ) (ha : a ∈ Finset.Icc 1 q) :
      ‖χ (a : ZMod q) *
        HurwitzZeta.hurwitzZeta (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) s‖ ≤
          ((a : ℝ) / (q : ℝ)) ^ (-s.re) + H := by
    obtain ⟨ha₀, haq⟩ := Finset.mem_Icc.mp ha
    have haR : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ha₀)
    have hu : 0 < (a : ℝ) / q := div_pos haR hq
    have hu₁ : (a : ℝ) / q ≤ 1 :=
      (div_le_one hq).mpr (by exact_mod_cast haq)
    have hrem := hH ((a : ℝ) / q) hu hu₁
    have hnorm := norm_le_norm_sub_add
      (HurwitzZeta.hurwitzZeta (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) s)
      (((((a : ℝ) / (q : ℝ) : ℝ) : ℂ)) ^ (-s))
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.neg_re] at hnorm
    rw [norm_mul]
    calc
      ‖χ (a : ZMod q)‖ * ‖HurwitzZeta.hurwitzZeta
          (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) s‖
        ≤ 1 * ‖HurwitzZeta.hurwitzZeta
          (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) s‖ :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
      _ ≤ ((a : ℝ) / (q : ℝ)) ^ (-s.re) + H := by linarith
  have hscale (a : ℕ) :
      (q : ℝ) ^ (-s.re) * ((a : ℝ) / (q : ℝ)) ^ (-s.re) =
        (a : ℝ) ^ (-s.re) := by
    rw [← Real.mul_rpow hq.le (div_nonneg (Nat.cast_nonneg a) hq.le)]
    congr 1
    field_simp
  have hpower : (q : ℝ) ^ (-s.re) * (q : ℝ) = (q : ℝ) ^ (1 - s.re) := by
    rw [show 1 - s.re = -s.re + 1 by ring, Real.rpow_add hq, Real.rpow_one]
  calc
    ‖χ.LFunction s‖
      ≤ (q : ℝ) ^ (-s.re) *
        ∑ a ∈ Finset.Icc 1 q, (((a : ℝ) / (q : ℝ)) ^ (-s.re) + H) := by
          rw [LFunction_eq_hurwitz_Icc, norm_mul, hqn]
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq.le _)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (∑ a ∈ Finset.Icc 1 q, (a : ℝ) ^ (-s.re)) +
        (q : ℝ) ^ (1 - s.re) * H := by
      rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      simp only [hscale, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
      rw [← mul_assoc, hpower]

/-- The complete modulus adapter. Relative to the uniform Hurwitz
constant, `C_L=C_H+1` suffices; the growth coefficient B is unchanged. -/
theorem l_function_growth_of_hurwitz
    (hH : ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ u σ t : ℝ, 0 < u → u ≤ 1 → (1 / 2 : ℝ) ≤ σ → σ ≤ 2 → 3 ≤ |t| →
        ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) (⟨σ, t⟩ : ℂ) -
          (u : ℂ) ^ (-(⟨σ, t⟩ : ℂ))‖ ≤
          C * Real.exp (B * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|) *
            (1 + Real.log |t|)) : lFunctionGrowth := by
  obtain ⟨C, B, hC, hB, hH⟩ := hH
  refine ⟨C + 1, B, by linarith, hB, ?_⟩
  intro q hqinst hq χ σ t hσ hσ₁ ht
  let η : ℝ := max 0 (1 - σ)
  let E : ℝ := Real.exp (B * η ^ (3 / 2 : ℝ) * Real.log |t|)
  let D : ℝ := 1 + Real.log (q : ℝ) + Real.log |t|
  let H : ℝ := C * E * (1 + Real.log |t|)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
  have hlogt : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
  have hη : 0 ≤ η := le_max_left _ _
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE₀ : 0 ≤ E := le_trans zero_le_one hE
  have hH₀ : 0 ≤ H := by dsimp [H]; positivity
  have hD₀ : 0 ≤ D := by dsimp [D]; linarith
  have hfirst : 1 + Real.log (q : ℝ) ≤ E * D := by
    calc
      1 + Real.log (q : ℝ) ≤ D := by dsimp [D]; linarith
      _ ≤ E * D := by nlinarith
  have hsecond : H ≤ C * E * D := by
    dsimp [H]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hE₀)
    dsimp [D]
    linarith
  have hqpow : (q : ℝ) ^ (1 - σ) ≤ (q : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le hqR (le_max_right _ _)
  have hP₀ : 0 ≤ (q : ℝ) ^ η := Real.rpow_nonneg (by positivity) _
  have hbound := norm_LFunction_le_initial_add χ (⟨σ, t⟩ : ℂ) H
    (fun u hu hu₁ => hH u σ t hu hu₁ hσ hσ₁ ht)
  change ‖χ.LFunction (⟨σ, t⟩ : ℂ)‖ ≤ (C + 1) * (q : ℝ) ^ η * E * D
  calc
    ‖χ.LFunction (⟨σ, t⟩ : ℂ)‖
      ≤ (∑ a ∈ Finset.Icc 1 q, (a : ℝ) ^ (-σ)) + (q : ℝ) ^ (1 - σ) * H := hbound
    _ ≤ (q : ℝ) ^ η * (1 + Real.log (q : ℝ)) + (q : ℝ) ^ η * H :=
      add_le_add (sum_Icc_rpow_neg_le hq) (mul_le_mul_of_nonneg_right hqpow hH₀)
    _ ≤ (q : ℝ) ^ η * (E * D) + (q : ℝ) ^ η * (C * E * D) :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst hP₀)
        (mul_le_mul_of_nonneg_left hsecond hP₀)
    _ = (C + 1) * (q : ℝ) ^ η * E * D := by ring

#print axioms sum_zmod_eq_sum_Icc
#print axioms LFunction_eq_hurwitz_Icc
#print axioms sum_Icc_rpow_neg_le
#print axioms norm_LFunction_le_initial_add
#print axioms l_function_growth_of_hurwitz

end LambertDigits.Primes.ShortSums
