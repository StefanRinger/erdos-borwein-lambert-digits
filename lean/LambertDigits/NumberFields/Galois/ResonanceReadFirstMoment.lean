import LambertDigits.NumberFields.Galois.MarkedLists
import LambertDigits.NumberFields.Galois.ResonanceFirstMomentConstant

/-! # The joint marked first moment from the actual reads

A larger deterministic alphabet is permitted for the geometry. The landing
identity is therefore needed only for lists actually read, not for every
unused alphabet symbol.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois.ListData
variable {S : Type} [Fintype S] {J k G : ℕ} (D : ListData S J k)

/-- Every positive-probability finite path has a genuine raw preimage. -/
theorem exists_read_path (s : S) (x : Fin k → Finset (Fin J))
    (hx : D.field.P s x ≠ 0) :
    ∃ y : Fin k → ℕ, (fun i => D.A s i (y i)) = x := by
  obtain ⟨y, hy, _⟩ := (DiscreteDistribution.image_mass_ne_zero_iff (D.P s)
    (fun y i => D.A s i (y i)) x).mp hx
  exact ⟨y, hy⟩

theorem f_target_eq_const_hits_of_reads (lam : S → Fin J → ℝ) (ρ : ℝ)
    (hland : ∀ s i y a, a ∈ D.A s i y → lam s a = ρ) :
    D.field.fTarget lam = ρ * ∑ s, D.field.π s * D.field.expectation s hitsSum := by
  apply LambertDigits.NumberFields.Galois.f_target_eq_const_hits
  intro s x hx i a ha
  obtain ⟨y, rfl⟩ := D.exists_read_path s x hx
  exact hland s i (y i) a ha

/-- Exact pushforward identity for all finite-path statistics. -/
theorem field_expectation (s : S) (f : (Fin k → Finset (Fin J)) → ℝ) :
    D.field.expectation s f =
      (D.P s).mean (fun y => f (fun i => D.A s i (y i))) :=
  DiscreteDistribution.mean_image_fintype _ _ _

/-- The full marked field retains every original hit, jointly. -/
theorem marked_hits_eq (label : S → Fin k → Fin J → Fin G) (s : S) :
    (D.marked label).field.expectation s hitsSum = D.field.expectation s hitsSum := by
  rw [(D.marked label).field_expectation, D.field_expectation]
  congr 1
  funext y
  unfold hitsSum
  congr 1
  apply sum_congr rfl
  intro i _
  exact card_marks_list_lift _ _

/-- This is the shared first moment of every residue label at once. -/
theorem marked_f_target_eq_const_original_hits
    (label : S → Fin k → Fin J → Fin G) (lam : S → Fin (J * G) → ℝ) (ρ : ℝ)
    (hland : ∀ s i y a, a ∈ (D.marked label).A s i y → lam s a = ρ) :
    (D.marked label).field.fTarget lam =
      ρ * ∑ s, D.field.π s * D.field.expectation s hitsSum := by
  rw [(D.marked label).f_target_eq_const_hits_of_reads lam ρ hland]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [D.marked_hits_eq label s]
  rfl

#print axioms exists_read_path
#print axioms marked_hits_eq
#print axioms marked_f_target_eq_const_original_hits
end LambertDigits.NumberFields.Galois.ListData
