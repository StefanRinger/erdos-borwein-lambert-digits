import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyCoupling

/-!
# Bounded carry records and exceptional entropy loss

A small real tail need not leave the digit word unchanged. The correct
finite entropy transfer records a carry choice on the good event and an
arbitrary word only on the exceptional event. The resulting loss is the
logarithm of the carry alphabet plus the dimension-uniform Fano bound.
No independence or probability bound on crossing digit boundaries occurs.
-/

open Finset Real

namespace LambertDigits.Digits.Foundation.EntropyTransfer
namespace Sample

noncomputable section

variable {ι α β γ : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable [DecidableEq β] [Fintype γ] [DecidableEq γ] (S : Sample ι)

/-- A finite record recovers X from Y away from one explicit exceptional
event. Its entropy is charged before any further cardinality bound. -/
theorem H_le_of_record_off_exception (X : ι → α) (Y : ι → β) (C : ι → γ)
    (decode : β → γ → α) (E : ι → Prop) [DecidablePred E]
    (hgood : ∀ i ∈ S.s, ¬ E i → decode (Y i) (C i) = X i) :
    S.H X ≤ S.H Y + S.H C + log 2 +
      (∑ i ∈ S.s with E i, S.w i) * log (Fintype.card α) := by
  let X' : ι → α := fun i => decode (Y i) (C i)
  have hloss := S.abs_H_sub_le_of_exception X X' E
    (fun i hi hE => (hgood i hi hE).symm)
  have hdet : S.H X' ≤ S.H (fun i => (Y i, C i)) := by
    apply S.H_le_of_determined
    intro i hi j hj heq
    have hY := congrArg Prod.fst heq
    have hC := congrArg Prod.snd heq
    dsimp only at hY hC
    dsimp [X']
    rw [hY, hC]
  have hpair := S.H_pair_le Y C
  have hupper := (abs_le.mp hloss).2
  linarith

/-- The carry alphabet is finite, while the exceptional word may range over
the entire output alphabet. This is the precise two-cost decomposition. -/
theorem H_le_log_record_off_exception (X : ι → α) (Y : ι → β) (C : ι → γ)
    (decode : β → γ → α) (E : ι → Prop) [DecidablePred E]
    (hgood : ∀ i ∈ S.s, ¬ E i → decode (Y i) (C i) = X i) :
    S.H X ≤ S.H Y + log (Fintype.card γ) + log 2 +
      (∑ i ∈ S.s with E i, S.w i) * log (Fintype.card α) := by
  have h := S.H_le_of_record_off_exception X Y C decode E hgood
  have hc := S.H_le_log_card C univ (fun _ _ => mem_univ _)
  simp only [card_univ] at hc
  linarith

/-- One binary carry per output coordinate costs at most m log 2. The
exceptional cost still uses only the probability of the one common event. -/
theorem H_le_binary_carries_off_exception {m : ℕ}
    (X : ι → α) (Y : ι → β) (C : ι → Fin m → Fin 2)
    (decode : β → (Fin m → Fin 2) → α) (E : ι → Prop) [DecidablePred E]
    (hgood : ∀ i ∈ S.s, ¬ E i → decode (Y i) (C i) = X i) :
    S.H X ≤ S.H Y + (m : ℝ)*log 2 + log 2 +
      (∑ i ∈ S.s with E i, S.w i) * log (Fintype.card α) := by
  have h := S.H_le_log_record_off_exception X Y C decode E hgood
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow] using h

end
end Sample
end LambertDigits.Digits.Foundation.EntropyTransfer
