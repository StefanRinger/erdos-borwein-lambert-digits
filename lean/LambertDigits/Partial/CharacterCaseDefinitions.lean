import LambertDigits.Partial.PrimitiveRealCharacters
import LambertDigits.NumberFields.Galois.Foundations
import LambertDigits.PrimeInputs.PrimeMertens

/-! # The literal summable symmetric difference in the character case -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: def:half-character-case (Definition E.17), the reciprocal
prime mass of a set, extended by zero to all natural indices. -/
def primeSetReciprocalTerm (P : Set ℕ) (p : ℕ) : ℝ :=
  if p.Prime ∧ p ∈ P then (p : ℝ)⁻¹ else 0

/-- Paper: def:half-character-case (Definition E.17), exact membership
in the symmetric difference between the active set and the real minus set. -/
def characterMismatch (P : Set ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℕ) : Prop :=
  (p ∈ P ∧ χ (p : ZMod q) ≠ -1) ∨ (p ∉ P ∧ χ (p : ZMod q) = -1)

/-- Paper: def:half-character-case (Definition E.17), the summand
in the manuscript's summable symmetric difference. -/
def characterMismatchTerm (P : Set ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℕ) : ℝ :=
  if p.Prime ∧ characterMismatch P χ p then (p : ℝ)⁻¹ else 0

/-- Paper: def:half-character-case (Definition E.17), the stated
character case, including primitivity and positivity of the conductor. -/
def CharacterCase (P : Set ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive ∧ χ.IsQuadratic ∧ Summable (characterMismatchTerm P χ)

/-- Paper: def:half-character-case (Definition E.17), every actual
symmetric-difference summand is nonnegative. -/
theorem characterMismatchTermNonnegative (P : Set ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (p : ℕ) : 0 ≤ characterMismatchTerm P χ p := by
  unfold characterMismatchTerm
  split_ifs <;> positivity

/-- Paper: def:half-character-case (Definition E.17), positive
Mertens density forces the actual reciprocal prime mass to diverge. -/
theorem activePrimeMassTendsto {P : Set ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P) atTop atTop := by
  obtain ⟨C, hC, htail⟩ := hM
  have hlower : ∀ᶠ X : ℝ in atTop,
      (κ / 2) * LambertDigits.Collision.lambda X ≤ LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P X := by
    filter_upwards [htail, LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (2 * C / κ)]
      with X herror hlarge
    have he := (abs_le.mp herror).1
    have hCbound := (div_le_iff₀ hκ).mp hlarge
    change -(C) ≤ LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P X -
      κ * LambertDigits.Collision.lambda X at he
    nlinarith
  exact tendsto_atTop_mono' atTop hlower
    (Tendsto.const_mul_atTop (by positivity : 0 < κ / 2) LambertDigits.PrimeInputs.lambda_tendsto)

/-- Paper: def:half-character-case (Definition E.17), the active
reciprocal-prime series cannot be summable at positive Mertens density. -/
theorem activePrimeMassNotSummable {P : Set ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ) :
    ¬ Summable (primeSetReciprocalTerm P) := by
  intro hs
  have hnonneg (p : ℕ) : 0 ≤ primeSetReciprocalTerm P p := by
    unfold primeSetReciprocalTerm
    split_ifs <;> positivity
  have hbound (X : ℝ) : LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P X ≤
      ∑' p, primeSetReciprocalTerm P p := by
    calc
      _ = ∑ p ∈ (⌊X⌋₊).primesLE, primeSetReciprocalTerm P p := by
        unfold LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
        rw [sum_filter]
        apply sum_congr rfl
        intro p hp
        simp only [primeSetReciprocalTerm, (Nat.mem_primesLE.mp hp).2, true_and]
      _ ≤ _ := hs.sum_le_tsum _ (fun p _ => hnonneg p)
  obtain ⟨X, hX⟩ := (activePrimeMassTendsto hκ hM).eventually_gt_atTop
    (∑' p, primeSetReciprocalTerm P p) |>.exists
  exact (not_lt_of_ge (hbound X)) hX

/-- Paper: def:half-character-case (Definition E.17), a principal
character has an empty minus set, including at nonunits of its modulus. -/
theorem principalCharacterNeverMinus (q p : ℕ) :
    (1 : DirichletCharacter ℂ q) (p : ZMod q) ≠ -1 := by
  by_cases hp : IsUnit (p : ZMod q)
  · rw [MulChar.one_apply hp]
    norm_num
  · rw [MulChar.map_nonunit _ hp]
    norm_num

/-- Paper: def:half-character-case (Definition E.17), a summable
symmetric-difference witness for positive-density active data is nonprincipal. -/
theorem characterMismatchNonprincipal {P : Set ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hs : Summable (characterMismatchTerm P χ)) : χ ≠ 1 := by
  intro hχ
  subst χ
  have heq : characterMismatchTerm P (1 : DirichletCharacter ℂ q) =
      primeSetReciprocalTerm P := by
    funext p
    unfold characterMismatchTerm characterMismatch primeSetReciprocalTerm
    congr 1
    apply propext
    constructor
    · rintro ⟨hp, hP⟩
      rcases hP with ⟨hP, _⟩ | ⟨_, hminus⟩
      · exact ⟨hp, hP⟩
      · exact (principalCharacterNeverMinus q p hminus).elim
    · rintro ⟨hp, hP⟩
      exact ⟨hp, Or.inl ⟨hP, principalCharacterNeverMinus q p⟩⟩
  rw [heq] at hs
  exact activePrimeMassNotSummable hκ hM hs

end LambertDigits.Partial
