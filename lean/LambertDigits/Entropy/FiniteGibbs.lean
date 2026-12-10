import LambertDigits.Arithmetic.Model.EntropyElementary
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Entropy

/-! # Finite relative entropy and Gibbs–Donsker–Varadhan

Relative entropy and cross-entropy are in nats. The existing Shannon
entropy `LambertDigits.Averages.finiteEntropy` is in bits. The adapter below
explicitly includes factor `Real.log 2`.

Condition `p a ≠ 0 → q a ≠ 0` is essential: `Real.log 0 = 0` must not
hide positive mass on a zero-reference cell. At `p a = 0`, the summand
is explicitly zero. The already built finite Gibbs theorem
`LambertDigits.Arithmetic.Model.finiteKL_nonneg` is applied to the exponentially tilted reference;
it is not reproved here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Entropy

/-- Relative entropy of a finite law, in nats, with an explicit zero-summand
convention. It is meaningful under support domination by the reference. -/
def finiteRelativeEntropyNat {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, if p a = 0 then 0 else p a * Real.log (p a / q a)

/-- Cross-entropy against a finite reference, in nats. -/
def finiteCrossEntropyNat {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * (-Real.log (q a))

/-- The purely algebraic entropy identity is used only under explicit
support domination. Zero masses are separated before `Real.log_div`. -/
theorem finiteRelativeEntropyNat_eq_crossEntropy_sub_entropyBit
    {α : Type*} [Fintype α] (p q : α → ℝ)
    (hac : ∀ a, p a ≠ 0 → q a ≠ 0) :
    finiteRelativeEntropyNat p q = finiteCrossEntropyNat p q -
      LambertDigits.Averages.finiteEntropy p * Real.log 2 := by
  rw [LambertDigits.Foundations.Entropy.entropy_bit_mul_log_two]
  unfold finiteRelativeEntropyNat finiteCrossEntropyNat LambertDigits.Probability.entropy
  rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : p a = 0
  · simp [hp]
  · rw [if_neg hp, Real.log_div hp (hac a hp)]
    ring

/-- The units adapter in rearranged form. -/
theorem finiteCrossEntropyNat_eq_entropyBit_add_relativeEntropy
    {α : Type*} [Fintype α] (p q : α → ℝ)
    (hac : ∀ a, p a ≠ 0 → q a ≠ 0) :
    finiteCrossEntropyNat p q = LambertDigits.Averages.finiteEntropy p * Real.log 2 +
      finiteRelativeEntropyNat p q := by
  rw [finiteRelativeEntropyNat_eq_crossEntropy_sub_entropyBit p q hac]
  ring

/-- The existing finite Gibbs theorem in the notation used here. -/
theorem finiteRelativeEntropyNat_nonneg {α : Type} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hps : ∑ a, p a = 1) (hqs : ∑ a, q a = 1)
    (hac : ∀ a, p a ≠ 0 → q a ≠ 0) :
    0 ≤ finiteRelativeEntropyNat p q :=
  LambertDigits.Arithmetic.Model.finiteKL_nonneg p q hp hq hps hqs hac

/-- The finite exponential normalization factor is positive even when
individual reference masses are zero. -/
theorem finiteExponentialSum_pos {α : Type*} [Fintype α] (q g : α → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hqs : ∑ a, q a = 1) :
    0 < ∑ a, q a * Real.exp (g a) := by
  have hex : ∃ a, 0 < q a := by
    by_contra h
    push_neg at h
    have hs : ∑ a, q a ≤ 0 := Finset.sum_nonpos (fun a _ => h a)
    rw [hqs] at hs
    norm_num at hs
  obtain ⟨a, ha⟩ := hex
  exact Finset.sum_pos' (fun b _ => mul_nonneg (hq b) (Real.exp_pos _).le)
    ⟨a, Finset.mem_univ _, mul_pos ha (Real.exp_pos _)⟩

/-- Finite exponential tilting of a normalized reference. -/
def finiteExponentialTilt {α : Type*} [Fintype α] (q g : α → ℝ) (a : α) : ℝ :=
  q a * Real.exp (g a) / (∑ b, q b * Real.exp (g b))

/-- **Gibbs–Donsker–Varadhan, finite form.** No measure entropy,
variational principle or new mathematical assumption is used. -/
theorem finite_gibbs_donsker_varadhan {α : Type} [Fintype α] (p q g : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hps : ∑ a, p a = 1) (hqs : ∑ a, q a = 1)
    (hac : ∀ a, p a ≠ 0 → q a ≠ 0) :
    (∑ a, p a * g a) ≤ finiteRelativeEntropyNat p q +
      Real.log (∑ a, q a * Real.exp (g a)) := by
  let Z : ℝ := ∑ a, q a * Real.exp (g a)
  have hZ : 0 < Z := finiteExponentialSum_pos q g hq hqs
  let Q : α → ℝ := finiteExponentialTilt q g
  have hQ (a : α) : 0 ≤ Q a := by
    exact div_nonneg (mul_nonneg (hq a) (Real.exp_pos _).le) hZ.le
  have hQs : ∑ a, Q a = 1 := by
    change (∑ a, q a * Real.exp (g a) / Z) = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hacQ (a : α) (ha : p a ≠ 0) : Q a ≠ 0 :=
    div_ne_zero (mul_ne_zero (hac a ha) (Real.exp_ne_zero _)) hZ.ne'
  have hKL := LambertDigits.Arithmetic.Model.finiteKL_nonneg p Q hp hQ hps hQs hacQ
  have hterm (a : α) :
      (if p a = 0 then 0 else p a * Real.log (p a / Q a)) =
      (if p a = 0 then 0 else p a * Real.log (p a / q a)) -
        p a * g a + p a * Real.log Z := by
    by_cases ha : p a = 0
    · simp [ha]
    · rw [if_neg ha, if_neg ha]
      change p a * Real.log (p a / (q a * Real.exp (g a) / Z)) = _
      rw [Real.log_div ha (div_ne_zero (mul_ne_zero (hac a ha) (Real.exp_ne_zero _)) hZ.ne'),
        Real.log_div (mul_ne_zero (hac a ha) (Real.exp_ne_zero _)) hZ.ne',
        Real.log_mul (hac a ha) (Real.exp_ne_zero _), Real.log_exp,
        Real.log_div ha (hac a ha)]
      ring
  simp_rw [hterm] at hKL
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hps,
    one_mul] at hKL
  change 0 ≤ finiteRelativeEntropyNat p q - (∑ a, p a * g a) + Real.log Z at hKL
  change (∑ a, p a * g a) ≤ finiteRelativeEntropyNat p q + Real.log Z
  linarith

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.finiteRelativeEntropyNat_eq_crossEntropy_sub_entropyBit
#print axioms LambertDigits.Entropy.finiteRelativeEntropyNat_nonneg
#print axioms LambertDigits.Entropy.finite_gibbs_donsker_varadhan
