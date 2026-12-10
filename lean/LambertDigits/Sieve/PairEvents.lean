import LambertDigits.Sieve.TwoShifts
import LambertDigits.Sieve.SmallAtomsProof

/-!
# Event comparison for the two actual window prime divisor counts

Every event of the ordered pair `(Z(n), Z(n+b))` has, up to `4/xi⁴`, the
same mass under the original uniform residue class sample as under the
full product of two Poisson variables with equal mean. The concrete
statement needs only the existing source coupling object; no additional
nonemptiness hypothesis is introduced.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.DiscreteDistribution

set_option backward.isDefEq.respectTransparency false

/-- The full independent pair of two Poisson variables with the same mean. -/
def pairPoissonLaw (P : Finset ℕ) : DiscreteDistribution (ℕ × ℕ) :=
  (poissonDistribution (mean P) (mean_nonneg P)).product
    (poissonDistribution (mean P) (mean_nonneg P))

@[simp] theorem pair_poisson_law_mass (P : Finset ℕ) (z : ℕ × ℕ) :
    (pairPoissonLaw P).mass z =
      PaperParameter.poissonMass (mean P) z.1 *
        PaperParameter.poissonMass (mean P) z.2 := rfl

/-- A prescribed uniform marginal law has exactly the actual filtered
frequency as its event mass. Its normalization is included in the law. -/
private theorem event_mass_uniform_quote (p : DiscreteDistribution ℕ)
    (S : Finset ℕ)
    (hmasse : ∀ n, p.mass n = if n ∈ S then (1 : ℝ) / S.card else 0)
    (E : ℕ → Prop) :
    p.eventMass E = ((S.filter E).card : ℝ) / S.card := by
  unfold eventMass
  simp_rw [hmasse]
  calc
    _ = ∑ n ∈ S.filter E, (1 : ℝ) / S.card := by
      rw [tsum_eq_sum (s := S.filter E)]
      · apply sum_congr rfl
        intro n hn
        obtain ⟨hnS, hnE⟩ := mem_filter.mp hn
        simp only [hnE, hnS, if_true]
      · intro n hn
        by_cases hnE : E n
        · have hnS : n ∉ S := fun h => hn (mem_filter.mpr ⟨h, hnE⟩)
          simp only [hnE, hnS, if_true, if_false]
        · simp only [hnE, if_false]
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Every event of the entire ordered pair is controlled by the same global
error constant. The left denominator is the actual original residue class
cardinality; no sources are removed. -/
theorem pair_event_comparison {N xi : ℝ} {Q : ℕ} {P : Finset ℕ} {b : ℤ}
    {s : Fin Q} (C : TwoShiftsPairCoupling N xi Q P b s) (E : ℕ × ℕ → Prop) :
    |(((probe N Q s).filter (fun n => E (pairCount P b n))).card : ℝ) /
        (probe N Q s).card - (pairPoissonLaw P).eventMass E| ≤
      4 / xi ^ 4 := by
  let p := (C.law.image Prod.fst).image (pairCount P b)
  let q := pairPoissonLaw P
  let D := C.law.image (fun nz => (pairCount P b nz.1, nz.2))
  have hlinks : D.image Prod.fst = p := by
    simp only [D, p, image_composition]
  have hrechts : D.image Prod.snd = q := by
    calc
      _ = C.law.image Prod.snd := by simp only [D, image_composition]
      _ = q := by
        apply ext_mass
        intro z
        rw [image_snd_mass]
        exact C.poisson_marginal z
  have hfehler : D.eventMass (fun zz => zz.1 ≠ zz.2) ≤ 4 / xi ^ 4 := by
    dsimp only [D]
    rw [event_mass_image]
    exact C.error
  have hhaeufigkeit : p.eventMass E =
      (((probe N Q s).filter (fun n => E (pairCount P b n))).card : ℝ) /
        (probe N Q s).card := by
    dsimp only [p]
    rw [event_mass_image]
    apply event_mass_uniform_quote
    intro n
    rw [image_fst_mass]
    exact C.arith_marginal n
  have hh := event_difference_le_of_coupling p q D hlinks hrechts hfehler E
  rw [hhaeufigkeit] at hh
  exact hh

/-- The same statement with the Poisson product written out inside the sum.
The second summand has the entire unbounded support `ℕ × ℕ`. -/
theorem pair_event_comparison_sum {N xi : ℝ} {Q : ℕ} {P : Finset ℕ} {b : ℤ}
    {s : Fin Q} (C : TwoShiftsPairCoupling N xi Q P b s) (E : ℕ × ℕ → Prop) :
    |(((probe N Q s).filter (fun n => E (pairCount P b n))).card : ℝ) /
        (probe N Q s).card -
      (∑' z : ℕ × ℕ, if E z then
        PaperParameter.poissonMass (mean P) z.1 *
          PaperParameter.poissonMass (mean P) z.2 else 0)| ≤ 4 / xi ^ 4 :=
  pair_event_comparison C E

/-- Uniform event form of the existing pair contract. The events are chosen
only after the common thresholds and all arithmetic parameters;
both signs of `b` remain included. -/
def twoShiftsPairEventUniform : Prop :=
  ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
    ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
        ∀ P : Finset ℕ,
          (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
            (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
          ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| < xi ^ 12 →
            ∀ s : Fin Q, ∀ E : ℕ × ℕ → Prop,
              |(((probe N Q s).filter (fun n => E (pairCount P b n))).card : ℝ) /
                  (probe N Q s).card - (pairPoissonLaw P).eventMass E| ≤
                4 / xi ^ 4

/-- The uniform event form uses exactly the existing pair model thresholds.
No new arithmetic hypothesis arises. -/
theorem pair_event_comparison_uniform_of_model
    (hModell : twoShiftsPairModelUniform) : twoShiftsPairEventUniform := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hM⟩ := hModell
  refine ⟨N₀, xi₀, hN₀, hxi₀, ?_⟩
  intro N xi hN hxi hupper Q hQ hQN P hP b hb hbabs s E
  obtain ⟨C⟩ := hM N xi hN hxi hupper Q hQ hQN P hP b hb hbabs s
  exact pair_event_comparison C E

/-- An unconditional event comparison as a concrete consequence of the
established model lemma. This statement contains no collision asymptotic. -/
theorem pair_event_comparison_uniform : twoShiftsPairEventUniform :=
  pair_event_comparison_uniform_of_model
    (two_shifts_pair_model_of_uniform
      (model_lemma26_uniform_of_small_atoms small_atoms_uniform))

#print axioms pair_event_comparison
#print axioms pair_event_comparison_sum
#print axioms pair_event_comparison_uniform_of_model
#print axioms pair_event_comparison_uniform

end LambertDigits.Sieve
