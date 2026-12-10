import LambertDigits.Sieve.IntegerShifts

/-!
# The signed two-shift coupling as an ordered pair

This interface supplies the two coordinates directly on `ℕ × ℕ`.
Its first marginal distribution is still the actual source `n` in the
original residue class. The second is the product of two Poisson laws
with exactly the same mean.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.DiscreteDistribution

set_option backward.isDefEq.respectTransparency false

/-- The coordinates `0,b` in this fixed order. -/
def twoCoordinates (b : ℤ) (hb : b ≠ 0) :
    (↥({0, b} : Finset ℤ) → ℕ) ≃ ℕ × ℕ where
  toFun v := (v ⟨0, by simp⟩, v ⟨b, by simp⟩)
  invFun z t := if t.val = 0 then z.1 else z.2
  left_inv := by
    intro v
    funext t
    have ht : t.val = 0 ∨ t.val = b := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using t.property
    rcases ht with ht | ht
    · have he : t = ⟨0, by simp⟩ := Subtype.ext ht
      simp [he]
    · have he : t = ⟨b, by simp⟩ := Subtype.ext ht
      simp [he, hb]
  right_inv := by
    intro z
    simp [hb]

theorem prod_two_shifts (b : ℤ) (hb : b ≠ 0)
    (f : ↥({0, b} : Finset ℤ) → ℝ) :
    (∏ t, f t) = f ⟨0, by simp⟩ * f ⟨b, by simp⟩ := by
  let t0 : ↥({0, b} : Finset ℤ) := ⟨0, by simp⟩
  let tb : ↥({0, b} : Finset ℤ) := ⟨b, by simp⟩
  have hne : t0 ≠ tb := by
    intro h
    exact hb (congrArg Subtype.val h).symm
  have hu : (Finset.univ : Finset ↥({0, b} : Finset ℤ)) = {t0, tb} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have ht : t.val = 0 ∨ t.val = b := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using t.property
    exact ht.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  rw [hu]
  simp [hne, t0, tb]

/-- The entire two dimensional law is the product, not just its individual
marginal laws. -/
theorem poisson_image_two_coordinates (b : ℤ) (hb : b ≠ 0)
    (μ : ℝ) (hμ : 0 ≤ μ) :
    (productLaw (fun _ : ↥({0, b} : Finset ℤ) => poissonDistribution μ hμ)).image
      (twoCoordinates b hb) =
        (poissonDistribution μ hμ).product (poissonDistribution μ hμ) := by
  apply ext_mass
  intro z
  rw [image_equiv_mass, product_law_mass, prod_two_shifts b hb]
  simp [twoCoordinates, hb, product_mass]

/-- The two actual window prime divisor counts at `n` and `n+b`.
The second divisibility condition is expressed in ℤ and includes both signs. -/
def pairCount (P : Finset ℕ) (b : ℤ) (n : ℕ) : ℕ × ℕ :=
  ((P.filter fun p : ℕ => p ∣ n).card,
    (P.filter fun p : ℕ => (p : ℤ) ∣ (n : ℤ) + b).card)

theorem two_coordinates_full_count (P : Finset ℕ) (b : ℤ) (hb : b ≠ 0)
    (n : ℕ) :
    twoCoordinates b hb (fullCount ({0, b} : Finset ℤ) P n) =
      pairCount P b n := by
  simp [twoCoordinates, fullCount, pairCount, Int.natCast_dvd_natCast]

/-- A source coupling for the ordered pair, with explicitly independent
Poisson coordinates of equal mean. -/
structure TwoShiftsPairCoupling (N xi : ℝ) (Q : ℕ)
    (P : Finset ℕ) (b : ℤ) (s : Fin Q) where
  law : DiscreteDistribution (ℕ × (ℕ × ℕ))
  arith_marginal : ∀ n, (∑' z, law.mass (n, z)) =
    if n ∈ probe N Q s then (1 : ℝ) / (probe N Q s).card else 0
  poisson_marginal : ∀ z, (∑' n, law.mass (n, z)) =
    PaperParameter.poissonMass (mean P) z.1 *
      PaperParameter.poissonMass (mean P) z.2
  error : law.eventMass (fun nz => pairCount P b nz.1 ≠ nz.2) ≤ 4 / xi ^ 4

/-- Lossless evaluation of the two existing coordinates. -/
theorem two_shifts_pair_of_integer (N xi : ℝ) (Q : ℕ)
    (P : Finset ℕ) (b : ℤ) (hb : b ≠ 0) (s : Fin Q)
    (C : IntegerModelCoupling N xi Q ({0, b} : Finset ℤ) P s) :
    Nonempty (TwoShiftsPairCoupling N xi Q P b s) := by
  let e := twoCoordinates b hb
  let L := C.law.image (fun nz => (nz.1, e nz.2))
  have hlinks : L.image Prod.fst = C.law.image Prod.fst := by
    simp only [L, image_composition]
  have hrechts : C.law.image Prod.snd =
      productLaw (fun _ : ↥({0, b} : Finset ℤ) =>
        poissonDistribution (mean P) (mean_nonneg P)) := by
    apply ext_mass
    intro z
    rw [image_snd_mass]
    exact C.poisson_marginal z
  have hLrechts : L.image Prod.snd =
      (poissonDistribution (mean P) (mean_nonneg P)).product
        (poissonDistribution (mean P) (mean_nonneg P)) := by
    calc
      _ = (C.law.image Prod.snd).image e := by simp only [L, image_composition]
      _ = _ := by
        rw [hrechts]
        exact poisson_image_two_coordinates b hb (mean P) (mean_nonneg P)
  refine ⟨{
    law := L
    arith_marginal := ?_
    poisson_marginal := ?_
    error := ?_ }⟩
  · intro n
    rw [← image_fst_mass, hlinks, image_fst_mass]
    exact C.arith_marginal n
  · intro z
    rw [← image_snd_mass, hLrechts]
    rfl
  · dsimp only [L]
    rw [event_mass_image]
    apply le_trans ?_ C.error
    apply event_mass_mono
    intro nz hne heq
    apply hne
    rw [← two_coordinates_full_count P b hb nz.1]
    exact congrArg e heq

/-- The uniform pair version has no additional arithmetic assumption. -/
def twoShiftsPairModelUniform : Prop :=
  ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
    ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
        ∀ P : Finset ℕ,
          (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
            (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
          ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| < xi ^ 12 →
            ∀ s : Fin Q, Nonempty (TwoShiftsPairCoupling N xi Q P b s)

theorem two_shifts_pair_model_of_uniform (hM : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    twoShiftsPairModelUniform := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hC⟩ := two_shifts_model_of_uniform hM
  refine ⟨N₀, xi₀, hN₀, hxi₀, ?_⟩
  intro N xi hN hxi hupper Q hQ hQN P hP b hb hbabs s
  obtain ⟨C⟩ := hC N xi hN hxi hupper Q hQ hQN P hP b hb hbabs s
  exact two_shifts_pair_of_integer N xi Q P b hb s C

#print axioms poisson_image_two_coordinates
#print axioms two_coordinates_full_count
#print axioms two_shifts_pair_of_integer
#print axioms two_shifts_pair_model_of_uniform

end LambertDigits.Sieve
