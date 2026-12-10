import LambertDigits.Probability.InitialArrayVoid

/-!
# Finite initial segments of measurable arrays

The tail sequence n ↦ n+N has the same atTop filter. In particular,
integrability and positive cell counts are used explicitly only on
this tail; they are not inferred from a totalized real integral.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Classical Topology
open Filter Asymptotics MeasureTheory
namespace LambertDigits.Probability

/-- An eventual contract holds on an entire shifted sequence. -/
theorem initial_array_tail_start {P : ℕ → Prop} (hP : ∀ᶠ n in atTop, P n) :
    ∃ N : ℕ, ∀ n : ℕ, P (n + N) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hP
  exact ⟨N, fun n => hN (n + N) (Nat.le_add_left N n)⟩

/-- Separate little-o assumptions give the quotient limit already for an
eventually positive denominator. No integrability statement is inferred. -/
theorem initial_array_quotient_zero_of_little_o {f : ℕ → ℝ} {J : ℕ → ℕ}
    (hJ : ∀ᶠ n in atTop, 0 < J n)
    (hf : f =o[atTop] (fun n => (J n : ℝ))) :
    Tendsto (fun n => f n / J n) atTop (𝓝 0) := by
  apply (isLittleO_iff_tendsto' (f := f) (g := fun n => (J n : ℝ)) ?_).mp hf
  filter_upwards [hJ] with n hn
  intro hz
  exact False.elim ((ne_of_gt (Nat.cast_pos.mpr hn)) hz)

#print axioms initial_array_tail_start
#print axioms initial_array_quotient_zero_of_little_o
end LambertDigits.Probability
