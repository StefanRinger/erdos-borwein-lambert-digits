import LambertDigits.Arithmetic.Model.ModelData
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Constructing the finite reading field from countable masses

This module constructs the core data. The finite path and reference
weights are literally sums over fibers of the target map.
-/

namespace LambertDigits.Arithmetic.Model

open Finset
open scoped BigOperators Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DiscreteDistribution

theorem fiber_summable {A B : Type} (p : DiscreteDistribution A) (f : A → B) (b : B) :
    Summable (fun a => if f a = b then p.mass a else 0) := by
  have h := p.sum.summable.indicator {a | f a = b}
  convert h using 1 <;> rfl

/-- Pushforward of a real probability mass, also to a countable target. -/
def image {A B : Type} (p : DiscreteDistribution A) (f : A → B) :
    DiscreteDistribution B where
  mass := fun b => ∑' a, if f a = b then p.mass a else 0
  nonneg := by
    intro b
    apply tsum_nonneg
    intro a
    split_ifs
    · exact p.nonneg a
    · exact le_rfl
  sum := by
    have h := p.sum.tsum_fiberwise f
    convert h using 1
    funext b
    rw [_root_.tsum_subtype]
    apply tsum_congr
    intro a
    rfl

theorem finite_sum {A : Type} [Fintype A] (p : DiscreteDistribution A) :
    ∑ a, p.mass a = 1 := by
  simpa only [tsum_fintype] using p.sum.tsum_eq

@[simp] theorem image_mass {A B : Type}
    (p : DiscreteDistribution A) (f : A → B) (b : B) :
    (p.image f).mass b = ∑' a, if f a = b then p.mass a else 0 := rfl

theorem image_mass_ne_zero_iff {A B : Type}
    (p : DiscreteDistribution A) (f : A → B) (b : B) :
    (p.image f).mass b ≠ 0 ↔ ∃ a, f a = b ∧ p.mass a ≠ 0 := by
  constructor
  · intro hb
    by_contra hn
    apply hb
    have hz : (fun a => if f a = b then p.mass a else 0) = (fun _ => 0) := by
      funext a
      split_ifs with ha
      · by_contra hp
        exact hn ⟨a, ha, hp⟩
      · rfl
    change (∑' a, if f a = b then p.mass a else 0) = 0
    rw [hz, tsum_zero]
  · rintro ⟨a, ha, hp⟩ hb
    have hle := (fiber_summable p f b).le_tsum a (fun a' _ => by
      split_ifs
      · exact p.nonneg a'
      · exact le_rfl)
    rw [if_pos ha] at hle
    change p.mass a ≤ (p.image f).mass b at hle
    rw [hb] at hle
    exact hp (le_antisymm hle (p.nonneg a))

theorem image_mass_zero_outside {A B : Type}
    (p : DiscreteDistribution A) (f : A → B) (z : Finset B)
    (hf : ∀ a, f a ∈ z) {b : B} (hb : b ∉ z) : (p.image f).mass b = 0 := by
  by_contra h
  obtain ⟨a, ha, _⟩ := (image_mass_ne_zero_iff p f b).mp h
  exact hb (ha ▸ hf a)

theorem image_sum_on_image {A B : Type} [Fintype B]
    (p : DiscreteDistribution A) (f : A → B) (z : Finset B)
    (hf : ∀ a, f a ∈ z) : ∑ b ∈ z, (p.image f).mass b = 1 := by
  calc
    (∑ b ∈ z, (p.image f).mass b) = ∑ b, (p.image f).mass b := by
      exact sum_subset (subset_univ z)
        (fun b _ hb => image_mass_zero_outside p f z hf hb)
    _ = 1 := (p.image f).finite_sum

end DiscreteDistribution

/-- The concrete reading field satisfies all data obligations of the
interface. Initial weights are inherited even on classes with empty lists. -/
def readFieldFromDiscreteLaws {S : Type} [Fintype S] {J k : ℕ}
    (π : DiscreteDistribution S)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (admissible : S → Fin k → Finset (Finset (Fin J)))
    (hzul : ∀ s i y, A s i y ∈ admissible s i)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    ReadField S J k where
  π := π.mass
  admissible := admissible
  P := fun s => ((P s).image (fun y i => A s i (y i))).mass
  q := fun s i => ((q s i).image (A s i)).mass
  π_nonneg := π.nonneg
  π_sum := π.finite_sum
  P_nonneg := fun s => ((P s).image (fun y i => A s i (y i))).nonneg
  P_sum := fun s => ((P s).image (fun y i => A s i (y i))).finite_sum
  pAdmissible := by
    intro s x hx i
    obtain ⟨y, hy, _⟩ :=
      (DiscreteDistribution.image_mass_ne_zero_iff (P s) (fun y i => A s i (y i)) x).mp hx
    rw [← hy]
    exact hzul s i (y i)
  q_nonneg := fun s i => ((q s i).image (A s i)).nonneg
  q_sum := fun s i => DiscreteDistribution.image_sum_on_image (q s i) (A s i) (admissible s i)
    (hzul s i)
  qAdmissible := fun s i _ hz => DiscreteDistribution.image_mass_zero_outside (q s i) (A s i)
    (admissible s i) (hzul s i) hz
  P_ll_q := by
    intro s x hx i
    obtain ⟨y, hy, hp⟩ :=
      (DiscreteDistribution.image_mass_ne_zero_iff (P s) (fun y i => A s i (y i)) x).mp hx
    apply (DiscreteDistribution.image_mass_ne_zero_iff (q s i) (A s i) (x i)).mpr
    exact ⟨y i, congrFun hy i, hll s y hp i⟩

/-- The masses agree exactly with the projection required by S-P. -/
theorem read_field_from_discrete_laws_is_list_projection
    {S : Type} [Fintype S] {J k : ℕ}
    (π : DiscreteDistribution S)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (admissible : S → Fin k → Finset (Finset (Fin J)))
    (hzul : ∀ s i y, A s i y ∈ admissible s i)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    isListProjection (readFieldFromDiscreteLaws π P q A admissible hzul hll) P q A := by
  constructor
  · intro s x
    simp only [readFieldFromDiscreteLaws, DiscreteDistribution.image_mass]
    apply tsum_congr
    intro y
    simp only [funext_iff]
  · intro s i z
    simp only [readFieldFromDiscreteLaws, DiscreteDistribution.image_mass]
    apply tsum_congr
    intro y
    by_cases hy : A s i y = z <;> simp only [hy, if_true, if_false]

end
end LambertDigits.Arithmetic.Model
