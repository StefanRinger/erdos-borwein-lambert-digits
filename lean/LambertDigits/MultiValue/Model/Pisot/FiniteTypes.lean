import LambertDigits.MultiValue.Model.FiniteTypes
import LambertDigits.MultiValue.Model.Pisot.AdaptiveParameters
import LambertDigits.Normality.Divergence.PisotFiniteType

/-! # One proved Diophantine type for every active Pisot value

Degree at least two supplies
nonresonance with every integer value. The existing proved Baker bound
then gives common constants for the finite complete value family.
-/

noncomputable section
open Finset Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical
namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
include d

/-- degree at least two makes every active logarithmic
ratio irrational, without a separate independence hypothesis.
-/
theorem all_pisot_value_ratios_irrational {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β) (b : Fin rank) :
    Irrational (log β / log (a b : ℝ)) :=
  LambertDigits.Pisot.Transfer.irrational_pisot_log_ratio hβ hq (d.two_le_value b)

/-- all active values have one actual finite type.
No additional algebraic-logarithm premise remains.
-/
theorem pisot_values_uniform_type {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β) :
    ∃ κ c : ℝ, 2 ≤ κ ∧ 0 < c ∧
      ∀ b : Fin rank, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
        c * (q : ℝ) ^ (-κ) ≤ |log β / log (a b : ℝ) - (n : ℝ) / q| := by
  letI : Nonempty (Fin rank) := ⟨⟨0, d.rank_pos⟩⟩
  exact finite_family_uniform_type (fun b : Fin rank => log β / log (a b : ℝ))
    (fun b => LambertDigits.Normality.Divergence.pisotFiniteType hβ hq (d.two_le_value b))

/-- the common type for every irreducible integral
Pisot matrix of degree at least two.
-/
theorem pisot_matrix_values_uniform_type {q : ℕ} (hq : 2 ≤ q)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) :
    ∃ κ c : ℝ, 2 ≤ κ ∧ 0 < c ∧
      ∀ b : Fin rank, ∀ n : ℤ, ∀ m : ℕ, 1 ≤ m →
        c * (m : ℝ) ^ (-κ) ≤ |log β / log (a b : ℝ) - (n : ℝ) / m| := by
  apply pisot_values_uniform_type d hA.isPisot
  rwa [← hA.degree]

/-- the same constants apply at every scale of an
arbitrarily changing positive-share pivot.
-/
theorem adaptive_pisot_finiteType
    (p : Exponential.AdaptiveParameters.WindowPivot d) {β κ c : ℝ}
    (hκ : 2 ≤ κ) (hc : 0 < c)
    (ht : ∀ b : Fin rank, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c * (q : ℝ) ^ (-κ) ≤ |log β / log (a b : ℝ) - (n : ℝ) / q|) (Y : ℕ) :
    HasFiniteType (p.realAngle β Y) :=
  ⟨κ, c, hκ, hc, ht (p.classIndex Y)⟩

#print axioms all_pisot_value_ratios_irrational
#print axioms pisot_values_uniform_type
#print axioms pisot_matrix_values_uniform_type
#print axioms adaptive_pisot_finiteType
end LambertDigits.MultiValue.Model.Pisot
