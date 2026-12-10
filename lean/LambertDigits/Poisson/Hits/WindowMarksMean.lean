import LambertDigits.Poisson.Hits.WindowMarks
import LambertDigits.Poisson.Hits.WindowRecovery

/-!
# Averaging and restoration of all marks in each window

Lifting marks changes neither the window count nor the number of
windows that see an individual altered marked cell. In particular,
the loss factor is the number R of heights, not R times the mark count.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits

def markedWindowFamily (ds : Finset ℕ) (x0 ell R G : ℕ) :
    Finset (Fin (R * G) → Fin (ds.card * (ell - x0) * G)) :=
  (windowFamily ds x0 ell R).image (windowWithMarks (G := G))

theorem card_marked_window_family (ds : Finset ℕ) (x0 ell R G : ℕ)
    (hG : 0 < G) :
    (markedWindowFamily ds x0 ell R G).card = (windowFamily ds x0 ell R).card :=
  card_image_of_injective _ (window_with_marks_injective hG)

theorem marked_window_family_overlap (ds : Finset ℕ)
    (x0 ell R G : ℕ) (hR : 0 < R) (hG : 0 < G)
    (a : Fin (ds.card * (ell - x0) * G)) :
    ((markedWindowFamily ds x0 ell R G).filter fun w => ∃ j, w j = a).card ≤ R := by
  rw [markedWindowFamily, window_with_marks_overlap hG]
  exact window_family_overlap ds x0 ell R hR (marksCellProjection a)

theorem sum_marked_window_family {A : Type*} [AddCommMonoid A]
    (ds : Finset ℕ) (x0 ell R G : ℕ) (hG : 0 < G)
    (f : (Fin (R * G) → Fin (ds.card * (ell - x0) * G)) → A) :
    (∑ v ∈ markedWindowFamily ds x0 ell R G, f v) =
      ∑ v ∈ windowFamily ds x0 ell R, f (windowWithMarks v) := by
  unfold markedWindowFamily
  exact sum_image (fun _ _ _ _ h => window_with_marks_injective hG h)

/-- Pointwise norms before all means; the count of marks never enters
the restoration factor. -/
theorem marked_window_deletion_cost (ds : Finset ℕ)
    (x0 ell R G k : ℕ) (hR : 0 < R) (hG : 0 < G)
    (x y : Fin k → Finset (Fin (ds.card * (ell - x0) * G)))
    (hsub : ∀ i, x i ⊆ y i)
    (Psi : (Fin (R * G) → ℕ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hPsi : ∀ v, ‖Psi v‖ ≤ C) :
    (∑ v ∈ markedWindowFamily ds x0 ell R G,
      ‖Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits x (v j)) -
        Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits y (v j))‖) /
      (markedWindowFamily ds x0 ell R G).card ≤
      2 * C * R * (∑ i, ((y i \ x i).card : ℝ)) / (windowFamily ds x0 ell R).card := by
  have h := window_test_deviation_mean_lists_recovery
    (markedWindowFamily ds x0 ell R G) R
    (fun a => marked_window_family_overlap ds x0 ell R G hR hG a)
    x y hsub Psi C hC hPsi
  simpa only [card_marked_window_family ds x0 ell R G hG] using h

#print axioms marked_window_deletion_cost

end LambertDigits.Poisson.Hits
