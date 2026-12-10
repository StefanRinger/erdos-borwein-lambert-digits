import LambertDigits.Digits.Laws.Phases

/-!
# Exact transport through a finite optional decoder

An unselected source coordinate contributes zero. Selected coordinates
are grouped by the actual decoder fibre, both in literal counts and in
the Poisson exponent. No source-density or independence statement is
assumed by these finite algebraic identities.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.MarkWindowTransport
open LambertDigits.Digits.Laws

variable {A C : Type*} [Fintype A] [Fintype C]

def decoderWeight (decode : A → Option C) (θ : C → ℝ) (a : A) : ℝ :=
  (decode a).elim 0 θ

def decodedCount (decode : A → Option C) (counts : A → ℕ) (c : C) : ℕ :=
  ∑ a : A, if decode a = some c then counts a else 0

def decodedRate (decode : A → Option C) (rate : A → ℂ) (c : C) : ℂ :=
  ∑ a : A, if decode a = some c then rate a else 0

theorem decoderWeight_eq_sum (decode : A → Option C) (θ : C → ℝ) (a : A) :
    decoderWeight decode θ a = ∑ c : C, if decode a = some c then θ c else 0 := by
  cases h : decode a <;> simp [decoderWeight, h, eq_comm]

theorem sum_decoder_weights (decode : A → Option C) (θ : C → ℝ) (counts : A → ℕ) :
    (∑ a : A, decoderWeight decode θ a * (counts a : ℝ)) =
      ∑ c : C, θ c * (decodedCount decode counts c : ℝ) := by
  simp_rw [decoderWeight_eq_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  simp only [decodedCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]

theorem decoder_character (decode : A → Option C) (θ : C → ℝ) (counts : A → ℕ) :
    phaseChar (∑ a : A, decoderWeight decode θ a * (counts a : ℝ)) =
      phaseChar (∑ c : C, θ c * (decodedCount decode counts c : ℝ)) := by
  rw [sum_decoder_weights]

theorem decoder_poisson_sum (decode : A → Option C) (θ : C → ℝ) (rate : A → ℂ) :
    (∑ a : A, rate a * (phaseChar (decoderWeight decode θ a) - 1)) =
      ∑ c : C, decodedRate decode rate c * (phaseChar (θ c) - 1) := by
  have hpoint (a : A) : rate a * (phaseChar (decoderWeight decode θ a) - 1) =
      ∑ c : C, (if decode a = some c then rate a else 0) * (phaseChar (θ c) - 1) := by
    cases h : decode a <;> simp [decoderWeight, h, eq_comm]
  simp_rw [hpoint]
  rw [sum_comm]
  simp only [decodedRate, sum_mul]

theorem decoder_poisson_exponential (decode : A → Option C) (θ : C → ℝ) (rate : A → ℂ) :
    Complex.exp (∑ a : A, rate a * (phaseChar (decoderWeight decode θ a) - 1)) =
      Complex.exp (∑ c : C, decodedRate decode rate c * (phaseChar (θ c) - 1)) := by
  rw [decoder_poisson_sum]

/-- Finite deterministic aggregation preserves a proved joint characteristic
law, with the rates summed over exactly the same decoder fibres. -/
theorem joint_characteristic_law_under_decoder {N X : Type*} {l : Filter X}
    (decode : A → Option C) (counts : N → A → ℕ) (rate : A → ℂ)
    (mean : (N → ℂ) → X → ℂ)
    (hlaw : ∀ θ : A → ℝ,
      Tendsto (mean (fun x => phaseChar (∑ a : A, θ a * (counts x a : ℝ)))) l
        (𝓝 (Complex.exp (∑ a : A, rate a * (phaseChar (θ a) - 1)))))
    (θ : C → ℝ) :
    Tendsto (mean (fun x => phaseChar (∑ c : C, θ c *
      (decodedCount decode (counts x) c : ℝ)))) l
      (𝓝 (Complex.exp (∑ c : C, decodedRate decode rate c * (phaseChar (θ c) - 1)))) := by
  have hh := hlaw (decoderWeight decode θ)
  rw [decoder_poisson_exponential] at hh
  have he : mean (fun x => phaseChar (∑ a : A, decoderWeight decode θ a * (counts x a : ℝ))) =
      mean (fun x => phaseChar (∑ c : C, θ c * (decodedCount decode (counts x) c : ℝ))) :=
    congrArg mean (funext (fun x => decoder_character decode θ (counts x)))
  rwa [he] at hh

#print axioms sum_decoder_weights
#print axioms decoder_poisson_sum
#print axioms joint_characteristic_law_under_decoder

end LambertDigits.Binary.MarkWindowTransport
