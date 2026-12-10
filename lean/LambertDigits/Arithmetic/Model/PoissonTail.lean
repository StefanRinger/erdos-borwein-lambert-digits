import LambertDigits.Arithmetic.Model.RecoveryMean
import LambertDigits.Arithmetic.Model.ParameterRatios
import LambertDigits.Arithmetic.Model.ParameterBounds
import LambertDigits.Arithmetic.Model.PoissonTailRates
import LambertDigits.Arithmetic.Model.PoissonMoment
import Mathlib.Algebra.BigOperators.Fin

/-! # One-sided Poisson tails for counting central incidences

Paper: Proposition, central sources and the weighted first moment.
These auxiliary results concern the explicitly assumed independent raw
field; they are not additional contracts of the finite core.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
theorem fin_product_hasSum {k : ℕ} (f : Fin k → ℕ → ℝ) (a : Fin k → ℝ)
    (hf : ∀ i, HasSum (f i) (a i)) (hf0 : ∀ i n, 0 ≤ f i n) :
    HasSum (fun z : Fin k → ℕ => ∏ i, f i (z i)) (∏ i, a i) := by
  induction k with
  | zero =>
      simpa only [Fin.prod_univ_zero] using
        hasSum_unique (fun _ : Fin 0 → ℕ => (1 : ℝ))
  | succ k ih =>
      have ht := ih (fun i => f i.succ) (fun i => a i.succ)
        (fun i => hf i.succ) (fun i n => hf0 i.succ n)
      have hs : Summable (fun nz : ℕ × (Fin k → ℕ) =>
          f 0 nz.1 * ∏ i, f i.succ (nz.2 i)) :=
        (hf 0).summable.mul_of_nonneg ht.summable (hf0 0)
          (fun z => Finset.prod_nonneg (fun i _ => hf0 i.succ (z i)))
      have hmul : HasSum (fun nz : ℕ × (Fin k → ℕ) =>
          f 0 nz.1 * ∏ i, f i.succ (nz.2 i)) (a 0 * ∏ i : Fin k, a i.succ) :=
        (hf 0).mul ht hs
      apply (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).hasSum_iff.mp
      simpa only [Function.comp_def, Fin.prod_univ_succ,
        Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ] using hmul

theorem product_coordinate_mass {k : ℕ} (p : Fin k → DiscreteDistribution ℕ)
    (i : Fin k) (v : ℕ) :
    (∑' z : Fin k → ℕ, if z i = v then ∏ j, (p j).mass (z j) else 0) =
      (p i).mass v := by
  let f : Fin k → ℕ → ℝ := fun j n =>
    if j = i then (if n = v then (p j).mass n else 0) else (p j).mass n
  let a : Fin k → ℝ := fun j => if j = i then (p i).mass v else 1
  have hf (j : Fin k) : HasSum (f j) (a j) := by
    by_cases hj : j = i
    · subst j
      simp only [f, a, if_true]
      convert hasSum_ite_eq v ((p i).mass v) using 1
      funext n
      by_cases hn : n = v <;> simp [hn]
    · simpa only [f, a, hj, if_false] using (p j).sum
  have hf0 (j : Fin k) (n : ℕ) : 0 ≤ f j n := by
    dsimp [f]
    split_ifs <;> first | exact (p j).nonneg n | exact le_rfl
  have hs := fin_product_hasSum f a hf hf0
  have ha : (∏ j, a j) = (p i).mass v := by simp [a]
  have heq : (fun z : Fin k → ℕ => ∏ j, f j (z j)) =
      (fun z => if z i = v then ∏ j, (p j).mass (z j) else 0) := by
    funext z
    by_cases hz : z i = v
    · rw [if_pos hz]
      apply prod_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [f, hz]
      · simp [f, hji]
    · rw [if_neg hz]
      exact Finset.prod_eq_zero (mem_univ i) (by simp [f, hz])
  rw [heq, ha] at hs
  exact hs.tsum_eq

namespace DiscreteDistribution

theorem event_mass_eq_image_true {A : Type} (p : DiscreteDistribution A)
    (E : A → Prop) : p.eventMass E = (p.image (fun a => decide (E a))).mass true := by
  simp only [eventMass, image_mass, decide_eq_true_eq]

theorem event_mass_image {A B : Type} (p : DiscreteDistribution A)
    (f : A → B) (E : B → Prop) :
    (p.image f).eventMass E = p.eventMass (fun a => E (f a)) := by
  rw [event_mass_eq_image_true, event_mass_eq_image_true]
  exact image_composition_mass p f (fun b => decide (E b)) true

end DiscreteDistribution

namespace PaperArray
open PaperParameter

theorem model_coupling_poisson_image (Y : ℝ) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (z : Fin (k Y) → ℕ) :
    (K.law.image (fun nz => poissonPathEquiv Y nz.2)).mass z =
      ∏ i, (modelZ Y i).mass (z i) := by
  calc
    _ = ((K.law.image Prod.snd).image (poissonPathEquiv Y)).mass z :=
      (DiscreteDistribution.image_composition_mass _ _ _ _).symm
    _ = (K.law.image Prod.snd).mass ((poissonPathEquiv Y).symm z) :=
      DiscreteDistribution.image_equiv_mass _ _ _
    _ = ∑' n, K.law.mass (n, (poissonPathEquiv Y).symm z) :=
      DiscreteDistribution.image_snd_mass _ _
    _ = ∏ t : Offset Y, poissonMass (poissonMean Y)
        ((poissonPathEquiv Y).symm z t) := K.poisson_marginal _
    _ = ∏ i, (modelZ Y i).mass (z i) :=
      Fintype.prod_equiv (offsetEquivFin Y) _ _ (fun _ => rfl)

theorem model_coupling_poisson_coordinate (Y : ℝ) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (i : Fin (k Y)) (j : ℕ) :
    (K.law.image (fun nz => poissonPathEquiv Y nz.2 i)).mass j =
      poissonMass (poissonMean Y) j := by
  calc
    _ = ((K.law.image (fun nz => poissonPathEquiv Y nz.2)).image
        (fun z => z i)).mass j :=
      (DiscreteDistribution.image_composition_mass _ _ _ _).symm
    _ = ∑' z : Fin (k Y) → ℕ, if z i = j then ∏ t, (modelZ Y t).mass (z t) else 0 := by
      rw [DiscreteDistribution.image_mass]
      apply tsum_congr
      intro z
      rw [model_coupling_poisson_image]
      by_cases hz : z i = j <;> simp [hz]
    _ = (modelZ Y i).mass j := product_coordinate_mass (modelZ Y) i j
    _ = poissonMass (poissonMean Y) j := rfl

theorem model_coupling_poisson_tail (Y : ℝ) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (i : Fin (k Y)) :
    K.law.eventMass (fun nz => poissonTailCut Y < poissonPathEquiv Y nz.2 i) ≤
      poissonTailRate Y := by
  rw [← DiscreteDistribution.event_mass_image K.law
    (fun nz => poissonPathEquiv Y nz.2 i) (fun j => poissonTailCut Y < j)]
  simp only [DiscreteDistribution.eventMass, model_coupling_poisson_coordinate]
  exact poisson_tail_le (poisson_mean_nonneg Y) (poissonTailCut Y)

#print axioms model_coupling_poisson_tail

end PaperArray

end LambertDigits.Arithmetic.Model
