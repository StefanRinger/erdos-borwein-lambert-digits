import LambertDigits.Foundations.Canonical.Foundations_Entropy.Truncation
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ConditionalEntropyContinuity

/-!
# Reconstruction with an actual exceptional event

The bad tail event is charged only through its actual mass.
The error encoding contains only the code to be reconstructed;
the alphabet of the already known true code is not charged again.
The result is exactly `1 + 2M + ε M log₂ A`.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Foundations.Entropy

/-- An injective recoding of the value to be reconstructed does not
change its conditional entropy on a finite sample. -/
theorem samples_conditional_entropy_injective {ι α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : LambertDigits.Averages.Sample ι) (f : α → γ) (hf : Function.Injective f)
    (U : ι → α) (V : ι → β) :
    conditionalEntropyBit (samplesMass S) (fun i => f (U i)) V =
      conditionalEntropyBit (samplesMass S) U V := by
  simp only [conditionalEntropyBit, discrete_entropy_bit_sample]
  congr 1
  apply le_antisymm
  · apply S.H_le_of_determined
    intro i hi j hj h
    exact congrArg (fun p : α × β => (f p.1, p.2)) h
  · apply S.H_le_of_determined
    intro i hi j hj h
    exact Prod.ext (hf (congrArg (fun p : γ × β => p.1) h))
      (congrArg (fun p : γ × β => p.2) h)

def gridCodeFin {T A : ℕ} (hA : 0 < A) (x : Fin T → ℝ) : Fin T → Fin A :=
  fun j => ⟨LambertDigits.Averages.digit A (x j), LambertDigits.Averages.digit_lt hA (x j)⟩

theorem grid_code_fin_conditional_entropy {ι β : Type*} [DecidableEq β]
    (S : LambertDigits.Averages.Sample ι) {T A : ℕ} (hA : 0 < A)
    (X : ι → Fin T → ℝ) (V : ι → β) :
    conditionalEntropyBit (samplesMass S) (fun i => gridCodeFin hA (X i)) V =
      conditionalEntropyBit (samplesMass S)
        (fun i => LambertDigits.Averages.gridCode A (X i)) V := by
  let f : (Fin T → Fin A) → (Fin T → ℕ) := fun z j => (z j).val
  have hf : Function.Injective f := by
    intro x y h
    funext j
    exact Fin.ext (congrFun h j)
  exact (samples_conditional_entropy_injective S f hf
    (fun i => gridCodeFin hA (X i)) V).symm

/-- The full truncation-cost bound from the digit instance of
Proposition. Neither the tail nor the exceptional event must
be independent of the true word or of the truncated word.
-/
theorem truncation_with_exception {ι : Type*}
    (S : LambertDigits.Averages.Sample ι) {T A : ℕ} (hA : 0 < A)
    (X Δ : ι → Fin T → ℝ) (Bad : ι → Prop)
    (hΔ : ∀ i ∈ S.s, ¬Bad i → ∀ j, (A : ℝ) * |Δ i j| < 1)
    {ε : ℝ} (hbad : (∑ i ∈ S.s with Bad i, S.w i) ≤ ε) :
    conditionalEntropyBit (samplesMass S)
      (fun i => LambertDigits.Averages.gridCode A (fun j => X i j + Δ i j))
      (fun i => LambertDigits.Averages.gridCode A (X i)) ≤
        1 + 2 * T + ε * T * logb 2 A := by
  letI : Nonempty (Fin A) := ⟨⟨0, hA⟩⟩
  let Δ' : ι → Fin T → ℝ := fun i j => if Bad i then 0 else Δ i j
  let U : ι → Fin T → Fin A := fun i => gridCodeFin hA (fun j => X i j + Δ i j)
  let U' : ι → Fin T → Fin A := fun i => gridCodeFin hA (fun j => X i j + Δ' i j)
  let V : ι → Fin T → ℕ := fun i => LambertDigits.Averages.gridCode A (X i)
  have hsmall : ∀ i ∈ S.s, ∀ j, (A : ℝ) * |Δ' i j| < 1 := by
    intro i hi j
    by_cases hb : Bad i
    · simp [Δ', hb]
    · simpa only [Δ', if_neg hb] using hΔ i hi hb j
  have hsame : ∀ i ∈ S.s, ¬Bad i → U i = U' i := by
    intro i hi hb
    simp only [U, U', Δ', if_neg hb]
  have htransport := conditional_entropy_transport_event S U U' V Bad hsame hbad
  have hlocal := truncation_conditional_entropy_le_two S hA X Δ' hsmall
  have hU := grid_code_fin_conditional_entropy S hA (fun i j => X i j + Δ i j) V
  have hU' := grid_code_fin_conditional_entropy S hA (fun i j => X i j + Δ' i j) V
  change conditionalEntropyBit (samplesMass S) U V = _ at hU
  change conditionalEntropyBit (samplesMass S) U' V = _ at hU'
  rw [hU, hU'] at htransport
  have hcard : logb 2 (Fintype.card (Fin T → Fin A) : ℝ) =
      (T : ℝ) * logb 2 A := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, logb_pow]
  rw [hcard] at htransport
  dsimp only [V] at htransport
  linarith

/-- For A=B^ell, the error term has exactly the paper form. -/
theorem truncation_with_exception_word {ι : Type*}
    (S : LambertDigits.Averages.Sample ι) {T B ell : ℕ} (hB : 0 < B)
    (X Δ : ι → Fin T → ℝ) (Bad : ι → Prop)
    (hΔ : ∀ i ∈ S.s, ¬Bad i → ∀ j, (B : ℝ) ^ ell * |Δ i j| < 1)
    {ε : ℝ} (hbad : (∑ i ∈ S.s with Bad i, S.w i) ≤ ε) :
    conditionalEntropyBit (samplesMass S)
      (fun i => LambertDigits.Averages.gridCode (B ^ ell) (fun j => X i j + Δ i j))
      (fun i => LambertDigits.Averages.gridCode (B ^ ell) (X i)) ≤
        1 + 2 * T + ε * T * ell * logb 2 B := by
  have h := truncation_with_exception S (pow_pos hB ell) X Δ Bad
    (by simpa only [Nat.cast_pow] using hΔ) hbad
  simpa only [Nat.cast_pow, logb_pow, mul_assoc] using h

set_option pp.proofs false in
#print truncation_with_exception_word
#print axioms truncation_with_exception_word

end LambertDigits.Foundations.Entropy
