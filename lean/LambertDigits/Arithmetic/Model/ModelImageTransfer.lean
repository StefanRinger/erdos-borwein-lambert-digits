import LambertDigits.Arithmetic.Model.ModelMaximalCoupling

/-!
# Total variation under actual observations

A deterministic counting map cannot increase the distance between
two discrete laws. The proof maps a concrete maximal coupling and
preserves both marginals exactly.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.DiscreteDistribution

theorem image_composition {A B C : Type} (p : DiscreteDistribution A)
    (f : A → B) (g : B → C) :
    (p.image f).image g = p.image (fun a => g (f a)) := by
  apply ext_mass
  intro c
  exact image_composition_mass p f g c

theorem event_mass_mono {A : Type} (p : DiscreteDistribution A)
    (E F : A → Prop) (hEF : ∀ a, E a → F a) :
    p.eventMass E ≤ p.eventMass F := by
  unfold eventMass
  apply Summable.tsum_le_tsum _ (p.event_summable E) (p.event_summable F)
  intro a
  by_cases hE : E a
  · simp [hE, hEF a hE]
  · by_cases hF : F a
    · simpa only [hE, hF, if_false, if_true] using p.nonneg a
    · simp [hE, hF]

/-- Data processing for arbitrary actual discrete pushforward laws. -/
theorem total_variation_image_le {A B : Type} (p q : DiscreteDistribution A)
    (f : A → B) :
    (p.image f).totalvariation (q.image f) ≤ p.totalvariation q := by
  let C := maximalCoupling p q
  let L := C.image (fun az : A × A => (f az.1, f az.2))
  have hlinks : L.image Prod.fst = p.image f := by
    calc
      _ = (C.image Prod.fst).image f := by
        dsimp [L]
        simp only [image_composition]
      _ = _ := by rw [maximal_coupling_left]
  have hrechts : L.image Prod.snd = q.image f := by
    calc
      _ = (C.image Prod.snd).image f := by
        dsimp [L]
        simp only [image_composition]
      _ = _ := by rw [maximal_coupling_right]
  have hfehler : L.eventMass (fun az => az.1 ≠ az.2) ≤
      C.eventMass (fun az => az.1 ≠ az.2) := by
    change (C.image (fun az : A × A => (f az.1, f az.2))).eventMass _ ≤ _
    rw [event_mass_image]
    apply event_mass_mono
    intro az hf heq
    exact hf (congrArg f heq)
  calc
    _ ≤ L.eventMass (fun az => az.1 ≠ az.2) :=
      total_variation_le_coupling_error _ _ L hlinks hrechts
    _ ≤ C.eventMass (fun az => az.1 ≠ az.2) := hfehler
    _ = _ := maximal_coupling_error p q

theorem total_variation_triangle {A : Type} (p q r : DiscreteDistribution A) :
    p.totalvariation r ≤ p.totalvariation q + q.totalvariation r := by
  have h : (∑' a, |p.mass a - r.mass a|) ≤
      ∑' a, (|p.mass a - q.mass a| + |q.mass a - r.mass a|) := by
    apply Summable.tsum_le_tsum _ (abs_difference_summable p r)
      ((abs_difference_summable p q).add (abs_difference_summable q r))
    intro a
    exact abs_sub_le (p.mass a) (q.mass a) (r.mass a)
  rw [Summable.tsum_add (abs_difference_summable p q) (abs_difference_summable q r)] at h
  unfold totalvariation
  linarith

#print axioms total_variation_image_le
#print axioms total_variation_triangle

end LambertDigits.Arithmetic.Model.DiscreteDistribution
