import LambertDigits.Pairs.FixedGap.ProgressionClasses

/-!
# Uniform rounding when a W-progression is refined modulo Q

Exactly Q/W residue classes occur. Their total rounding cost after the
W/u normalization is at most Q/u, including all real interval endpoints.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the refinement has exactly
Q/W classes for every residue, including nonprimitive ones. -/
theorem progressionSubclassCard {Q W : ℕ} (hW : 0 < W) (hWQ : W ∣ Q) (s : ℕ) :
    (progressionSubclasses Q W s).card = Q / W := by
  have hmap (i : Fin (Q / W)) : W * i.val + s % W < Q := by
    calc
      W * i.val + s % W < W * i.val + W :=
        Nat.add_lt_add_left (Nat.mod_lt s hW) _
      _ = W * (i.val + 1) := by ring
      _ ≤ W * (Q / W) := Nat.mul_le_mul_left W (by omega)
      _ = Q := Nat.mul_div_cancel' hWQ
  have hc : (univ : Finset (Fin (Q / W))).card =
      (progressionSubclasses Q W s).card := by
    apply Finset.card_bij (fun i _ => (⟨W * i.val + s % W, hmap i⟩ : Fin Q))
    · intro i hi
      simp [progressionSubclasses, Nat.ModEq, Nat.add_mod, Nat.mul_mod]
    · intro i hi j hj he
      have hv : W * i.val + s % W = W * j.val + s % W := congrArg Fin.val he
      exact Fin.ext ((mul_left_cancel₀ hW.ne') (Nat.add_right_cancel hv))
    · intro a ha
      have hr : a.val % W = s % W := (mem_filter.mp ha).2
      have hi : a.val / W < Q / W := by
        apply (Nat.div_lt_iff_lt_mul hW).2
        simpa only [Nat.div_mul_cancel hWQ] using a.isLt
      refine ⟨⟨a.val / W, hi⟩, mem_univ _, ?_⟩
      apply Fin.ext
      dsimp
      rw [← hr]
      have hh := Nat.mod_add_div a.val W
      omega
  simpa only [card_univ, Fintype.card_fin] using hc.symm

/-- Paper: lem:sg-progressions (Lemma C.2), periodic source sums are
the exact class values weighted by their actual source cardinalities. -/
theorem periodicProgressionSum {Q W : ℕ} (hQ : 0 < Q) (hWQ : W ∣ Q)
    (u : ℝ) (s : ℕ) (g : ℕ → ℂ) (hperiod : Function.Periodic g Q) :
    (∑ n ∈ initialClass u W s, g n) =
      ∑ a ∈ progressionSubclasses Q W s, ((probe u Q a).card : ℂ) * g a := by
  rw [← sumProgressionSubclasses u hQ hWQ s g]
  apply sum_congr rfl
  intro a ha
  calc
    (∑ n ∈ probe u Q a, g n) = ∑ n ∈ probe u Q a, g a := by
      apply sum_congr rfl
      intro n hn
      exact periodicValueOnProbe hperiod u a hn
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

/-- Paper: lem:sg-progressions (Lemma C.2), the total periodic
rounding error is at most Q/u after normalization by W/u. -/
theorem progressionPeriodicRounding {u : ℝ} (hu : 0 < u)
    {Q W : ℕ} (hQ : 0 < Q) (hW : 0 < W) (hWQ : W ∣ Q)
    (s : ℕ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hperiod : Function.Periodic g Q) :
    (W : ℝ) / u * ‖(∑ n ∈ initialClass u W s, g n) -
      (u / (Q : ℝ) : ℂ) * ∑ a ∈ progressionSubclasses Q W s, g a‖ ≤ (Q : ℝ) / u := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have he : (∑ n ∈ initialClass u W s, g n) -
      (u / (Q : ℝ) : ℂ) * ∑ a ∈ progressionSubclasses Q W s, g a =
      ∑ a ∈ progressionSubclasses Q W s,
        (((probe u Q a).card : ℂ) - (u / (Q : ℝ) : ℂ)) * g a := by
    rw [periodicProgressionSum hQ hWQ u s g hperiod]
    simp only [sub_mul, sum_sub_distrib, mul_sum]
  have hnorm : ‖∑ a ∈ progressionSubclasses Q W s,
      (((probe u Q a).card : ℂ) - (u / (Q : ℝ) : ℂ)) * g a‖ ≤
      ((progressionSubclasses Q W s).card : ℝ) := by
    calc
      _ ≤ ∑ a ∈ progressionSubclasses Q W s,
          ‖(((probe u Q a).card : ℂ) - (u / (Q : ℝ) : ℂ)) * g a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ progressionSubclasses Q W s, (1 : ℝ) := by
        apply sum_le_sum
        intro a ha
        rw [norm_mul]
        have hh : ‖((probe u Q a).card : ℂ) - (u / (Q : ℝ) : ℂ)‖ ≤ 1 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
          exact (sample_card_error_sharp u Q a hu.le hQ).le
        exact (mul_le_mul hh (hg a) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [he]
  calc
    _ ≤ (W : ℝ) / u * ((progressionSubclasses Q W s).card : ℝ) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (Q : ℝ) / u := by
      rw [progressionSubclassCard hW hWQ s, Nat.cast_div hWQ hWr.ne']
      field_simp

end LambertDigits.Pairs.FixedGap
