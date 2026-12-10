import LambertDigits.ParryMixing
import LambertDigits.Pisot.Rates.ConjugateExtraction

/-! # The algorithmic Parry-constant interface

`lem:parry-mixing`, its effectiveness clause: the inequalities and
the finite formulas admit rational witnesses. This file specifies
the extraction of these constants by a natural-number program.
The proof is `Effective.computable_parry_constants`.
-/

noncomputable section
open Set MeasureTheory LambertDigits.Pisot.Geometry
namespace LambertDigits.Pisot.Rates

/-- A fixed elementary signed-integer decoding. -/
def parryCodeInteger (n : ℕ) : ℤ :=
  if n%2=0 then ((n/2 : ℕ) : ℤ) else -((n/2 : ℕ) : ℤ)-1

/-- A fixed rational decoding with a strictly positive denominator. -/
def parryCodeRational (n : ℕ) : ℚ :=
  (parryCodeInteger (Nat.unpair n).1 : ℚ)/(((Nat.unpair n).2+1 : ℕ) : ℚ)

/-- One program output decodes to the three rational Parry constants. -/
def parryProgramConstants (program : ℕ → ℕ) (code : ℕ) : ℚ × ℚ × ℚ :=
  let first := Nat.unpair (program code)
  let rest := Nat.unpair first.2
  (parryCodeRational first.1,parryCodeRational rest.1,parryCodeRational rest.2)

/-- `lem:parry-mixing`: the complete printed validity contract
for rational c,C,theta, including all actual words and future events.
-/
def RationalParryConstantsValid (β : ℝ) (data : ℚ × ℚ × ℚ) : Prop :=
  let c : ℝ := data.1
  let C : ℝ := data.2.1
  let θ : ℝ := data.2.2
  0<c ∧ 1≤C ∧ 0<θ ∧ θ<1 ∧
    (∀ r : ℕ, ∀ w : Fin r → ℕ,
      0<(parryMeasure β).real (greedyCylinder β r w) →
      c/β^r ≤ (parryMeasure β).real (greedyCylinder β r w) ∧
      (parryMeasure β).real (greedyCylinder β r w) ≤ (β^r)⁻¹/(1-β⁻¹)) ∧
    (∀ r : ℕ, ∀ w : Fin r → ℕ, ∀ g : ℕ, ∀ F : Set ℝ, MeasurableSet F →
      (parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) ≤
        (1+C*θ^g)*(parryMeasure β).real (greedyCylinder β r w)*
          (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F)) ∧
    (∀ x∈Ico (0 : ℝ) 1, ∀ r n : ℕ,
      0<(parryMeasure β).real (greedyCylinder β r (greedyWord β x r n)))

/-- `lem:parry-mixing`, effectiveness clause:
one genuinely computable natural-number program maps every Pisot
minimal-polynomial code to rational constants satisfying all the
printed Gibbs and relative-mixing inequalities. Uniform estimates
for partition lengths and transition probabilities suffice to
construct rational witnesses directly.
-/
def HasComputableParryConstants : Prop :=
  ∃ program : ℕ → ℕ, Computable program ∧
    ∀ β : ℝ, IsPisot β →
      RationalParryConstantsValid β
        (parryProgramConstants program (minimalPolynomialCode β))

/-- The conditional extraction specification retains the actual
computable code and its exact rational output, without replacing
the computability requirement by a finite real search formula. -/
theorem computable_parry_constants_spec
    (hcompute : HasComputableParryConstants) {β : ℝ} (hβ : IsPisot β) :
    ∃ program : ℕ → ℕ, Computable program ∧
      RationalParryConstantsValid β
        (parryProgramConstants program (minimalPolynomialCode β)) := by
  obtain ⟨program,hprogram,hvalid⟩ := hcompute
  exact ⟨program,hprogram,hvalid β hβ⟩

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.computable_parry_constants_spec
