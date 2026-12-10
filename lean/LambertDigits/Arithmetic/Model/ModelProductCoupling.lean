import LambertDigits.Arithmetic.Model.ModelProductLaw
import LambertDigits.Arithmetic.Model.ModelImageTransfer

/-!
# Finite product laws and coordinatewise coupling

Coordinate states may be arbitrary discrete types. All product laws,
pushforwards and reindexings are constructed from their actual
probability masses. The product total variation bound pays for a
maximal coupling at each coordinate and then the finite union of
discrepancy events. No core contract is used.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in
/-- Finite products of nonnegative summable masses, initially on `Fin k`,
without assuming that the common state type is finite. -/
theorem fin_general_product_has_sum {A : Type} {k : ℕ}
    (f : Fin k → A → ℝ) (a : Fin k → ℝ)
    (hf : ∀ i, HasSum (f i) (a i)) (hf0 : ∀ i x, 0 ≤ f i x) :
    HasSum (fun z : Fin k → A => ∏ i, f i (z i)) (∏ i, a i) := by
  induction k with
  | zero =>
      simpa only [Fin.prod_univ_zero] using
        hasSum_unique (fun _ : Fin 0 → A => (1 : ℝ))
  | succ k ih =>
      have ht := ih (fun i => f i.succ) (fun i => a i.succ)
        (fun i => hf i.succ) (fun i x => hf0 i.succ x)
      have hs : Summable (fun xz : A × (Fin k → A) =>
          f 0 xz.1 * ∏ i, f i.succ (xz.2 i)) :=
        (hf 0).summable.mul_of_nonneg ht.summable (hf0 0)
          (fun z => Finset.prod_nonneg (fun i _ => hf0 i.succ (z i)))
      have hmul : HasSum (fun xz : A × (Fin k → A) =>
          f 0 xz.1 * ∏ i, f i.succ (xz.2 i)) (a 0 * ∏ i : Fin k, a i.succ) :=
        (hf 0).mul ht hs
      apply (Fin.consEquiv (fun _ : Fin (k + 1) => A)).hasSum_iff.mp
      simpa only [Function.comp_def, Fin.prod_univ_succ,
        Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ] using hmul

/-- Normalization of a finite product after arbitrary finite reindexing. -/
theorem general_product_has_sum {I A : Type} [Fintype I]
    (f : I → A → ℝ) (a : I → ℝ)
    (hf : ∀ i, HasSum (f i) (a i)) (hf0 : ∀ i x, 0 ≤ f i x) :
    HasSum (fun z : I → A => ∏ i, f i (z i)) (∏ i, a i) := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let pfade : (I → A) ≃ (Fin (Fintype.card I) → A) :=
    { toFun := fun z j => z (e.symm j)
      invFun := fun z i => z (e i)
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext j; simp }
  have hs := fin_general_product_has_sum
    (fun j x => f (e.symm j) x) (fun j => a (e.symm j))
    (fun j => hf (e.symm j)) (fun j x => hf0 (e.symm j) x)
  have ha : (∏ j, a (e.symm j)) = ∏ i, a i := e.symm.prod_comp a
  rw [ha] at hs
  apply (pfade.hasSum_iff.mpr hs).congr_fun
  intro z
  change (∏ i, f i (z i)) =
    ∏ j : Fin (Fintype.card I), f (e.symm j) (z (e.symm j))
  exact (Fintype.prod_equiv e.symm _ _ (fun _ => rfl)).symm

namespace DiscreteDistribution

/-- The full finite product on an arbitrary common state space. -/
def productLaw {I A : Type} [Fintype I]
    (p : I → DiscreteDistribution A) : DiscreteDistribution (I → A) where
  mass := fun z => ∏ i, (p i).mass (z i)
  nonneg := fun z => Finset.prod_nonneg (fun i _ => (p i).nonneg (z i))
  sum := by
    simpa only [Finset.prod_const_one] using general_product_has_sum
      (fun i x => (p i).mass x) (fun _ => (1 : ℝ))
      (fun i => (p i).sum) (fun i x => (p i).nonneg x)

@[simp] theorem product_law_mass {I A : Type} [Fintype I]
    (p : I → DiscreteDistribution A) (z : I → A) :
    (productLaw p).mass z = ∏ i, (p i).mass (z i) := rfl

/-- The existing natural product remains literally the same law. -/
theorem product_law_nat_eq {I : Type} [Fintype I]
    (p : I → DiscreteDistribution ℕ) : productLaw p = finiteProduct p := by
  apply ext_mass
  intro z
  rfl

/-- Separate maps of the two factors preserve the binary product law. -/
theorem product_image_components {A B C D : Type}
    (p : DiscreteDistribution A) (q : DiscreteDistribution B)
    (f : A → C) (g : B → D) :
    (p.product q).image (fun ab => (f ab.1, g ab.2)) =
      (p.image f).product (q.image g) := by
  apply ext_mass
  rintro ⟨c, d⟩
  have hp := (p.fiber_summable f c).hasSum
  have hq := (q.fiber_summable g d).hasSum
  have hp0 (a : A) : 0 ≤ (if f a = c then p.mass a else 0) := by
    split_ifs <;> first | exact p.nonneg a | exact le_rfl
  have hq0 (b : B) : 0 ≤ (if g b = d then q.mass b else 0) := by
    split_ifs <;> first | exact q.nonneg b | exact le_rfl
  have hs := hp.mul hq (hp.summable.mul_of_nonneg hq.summable hp0 hq0)
  rw [product_mass, image_mass, image_mass, image_mass, ← hs.tsum_eq]
  apply tsum_congr
  rintro ⟨a, b⟩
  by_cases ha : f a = c <;> by_cases hb : g b = d <;>
    simp [ha, hb]

/-- Coordinatewise maps are moved out of the product through actual
fiber sums; in particular, pushforward coordinates remain independent. -/
theorem product_law_image_components {I A B : Type} [Fintype I]
    (p : I → DiscreteDistribution A) (f : I → A → B) :
    (productLaw p).image (fun z i => f i (z i)) =
      productLaw (fun i => (p i).image (f i)) := by
  apply ext_mass
  intro v
  have hs := general_product_has_sum
    (fun i a => if f i a = v i then (p i).mass a else 0)
    (fun i => ((p i).image (f i)).mass (v i))
    (fun i => (p i).fiber_summable (f i) (v i) |>.hasSum)
    (fun i a => by split_ifs <;> first | exact (p i).nonneg a | exact le_rfl)
  rw [image_mass, product_law_mass, ← hs.tsum_eq]
  apply tsum_congr
  intro z
  rw [Fintype.prod_ite_zero]
  by_cases h : ∀ i, f i (z i) = v i
  · simp [h]
  · have hne : (fun i => f i (z i)) ≠ v := fun heq => h (congrFun heq)
    simp [h, hne]

/-- Each individual coordinate has exactly its prescribed marginal law. -/
theorem product_law_image_coordinate {I A : Type} [Fintype I]
    (p : I → DiscreteDistribution A) (i : I) :
    (productLaw p).image (fun z => z i) = p i := by
  apply ext_mass
  intro v
  let f : I → A → ℝ := fun j a =>
    if j = i then (if a = v then (p j).mass a else 0) else (p j).mass a
  let b : I → ℝ := fun j => if j = i then (p i).mass v else 1
  have hf (j : I) : HasSum (f j) (b j) := by
    by_cases hj : j = i
    · subst j
      simp only [f, b, if_true]
      convert hasSum_ite_eq v ((p i).mass v) using 1
      funext a
      by_cases ha : a = v <;> simp [ha]
    · simpa only [f, b, hj, if_false] using (p j).sum
  have hf0 (j : I) (a : A) : 0 ≤ f j a := by
    dsimp [f]
    split_ifs <;> first | exact (p j).nonneg a | exact le_rfl
  have hs := general_product_has_sum f b hf hf0
  have hb : (∏ j, b j) = (p i).mass v := by simp [b]
  have heq : (fun z : I → A => ∏ j, f j (z j)) =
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
  rw [heq, hb] at hs
  exact hs.tsum_eq

/-- A bijection of finite coordinates changes only their names. -/
theorem product_law_image_reindexing {I J A : Type} [Fintype I] [Fintype J]
    (p : I → DiscreteDistribution A) (e : J ≃ I) :
    (productLaw p).image (fun z j => z (e j)) =
      productLaw (fun j => p (e j)) := by
  let pfade : (I → A) ≃ (J → A) :=
    { toFun := fun z j => z (e j)
      invFun := fun z i => z (e.symm i)
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext j; simp }
  apply ext_mass
  intro z
  change ((productLaw p).image pfade).mass z = _
  rw [image_equiv_mass]
  change (∏ i, (p i).mass (z (e.symm i))) = ∏ j, (p (e j)).mass (z j)
  exact Fintype.prod_equiv e.symm _ _ (fun i => by simp)

/-- The order of two finite independent coordinate families is exchanged
by the actual transposition map. -/
theorem product_law_image_transposition {I J A : Type} [Fintype I] [Fintype J]
    (p : I → J → DiscreteDistribution A) :
    (productLaw (fun i => productLaw (p i))).image (fun z j i => z i j) =
      productLaw (fun j => productLaw (fun i => p i j)) := by
  let transpose : (I → J → A) ≃ (J → I → A) :=
    { toFun := fun z j i => z i j
      invFun := fun z i j => z j i
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  apply ext_mass
  intro z
  change ((productLaw (fun i => productLaw (p i))).image transpose).mass z = _
  rw [image_equiv_mass]
  change (∏ i, ∏ j, (p i j).mass (z j i)) = ∏ j, ∏ i, (p i j).mass (z j i)
  exact Finset.prod_comm

/-- The finite union bound needs no independence. -/
theorem event_mass_finset_exists_le_sum {I A : Type}
    (p : DiscreteDistribution A) (s : Finset I) (E : I → A → Prop) :
    p.eventMass (fun a => ∃ i ∈ s, E i a) ≤
      ∑ i ∈ s, p.eventMass (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [eventMass]
  | @insert i s hi ih =>
      have heq : (fun a => ∃ j ∈ insert i s, E j a) =
          (fun a => E i a ∨ ∃ j ∈ s, E j a) := by
        funext a
        apply propext
        simp
      rw [heq, Finset.sum_insert hi]
      exact (p.event_mass_or_le (E i) (fun a => ∃ j ∈ s, E j a)).trans
        (add_le_add le_rfl ih)

theorem event_mass_exists_le_sum {I A : Type} [Fintype I]
    (p : DiscreteDistribution A) (E : I → A → Prop) :
    p.eventMass (fun a => ∃ i, E i a) ≤
      ∑ i, p.eventMass (E i) := by
  simpa using event_mass_finset_exists_le_sum p univ E

/-- Independent maximal individual couplings, read as a pair of full
coordinate vectors. -/
def productCoupling {I A : Type} [Fintype I]
    (p q : I → DiscreteDistribution A) : DiscreteDistribution ((I → A) × (I → A)) :=
  (productLaw (fun i => maximalCoupling (p i) (q i))).image
    (fun z => ((fun i => (z i).1), (fun i => (z i).2)))

theorem product_coupling_left {I A : Type} [Fintype I]
    (p q : I → DiscreteDistribution A) :
    (productCoupling p q).image Prod.fst = productLaw p := by
  unfold productCoupling
  rw [image_composition]
  change (productLaw (fun i => maximalCoupling (p i) (q i))).image
    (fun z i => (z i).1) = _
  rw [product_law_image_components]
  simp only [maximal_coupling_left]

theorem product_coupling_right {I A : Type} [Fintype I]
    (p q : I → DiscreteDistribution A) :
    (productCoupling p q).image Prod.snd = productLaw q := by
  unfold productCoupling
  rw [image_composition]
  change (productLaw (fun i => maximalCoupling (p i) (q i))).image
    (fun z i => (z i).2) = _
  rw [product_law_image_components]
  simp only [maximal_coupling_right]

/-- For the whole vector, one discrepancy is paid per coordinate.
Both the first and second vector sides retain exact independence. -/
theorem product_coupling_error_le {I A : Type} [Fintype I]
    (p q : I → DiscreteDistribution A) :
    (productCoupling p q).eventMass (fun ab => ab.1 ≠ ab.2) ≤
      ∑ i, (p i).totalvariation (q i) := by
  let P := productLaw (fun i => maximalCoupling (p i) (q i))
  change (P.image (fun z => ((fun i => (z i).1), (fun i => (z i).2)))).eventMass _ ≤ _
  rw [event_mass_image]
  calc
    _ ≤ P.eventMass (fun z => ∃ i, (z i).1 ≠ (z i).2) := by
      apply event_mass_mono
      intro z hz
      by_contra hn
      apply hz
      funext i
      exact not_not.mp (fun hni => hn ⟨i, hni⟩)
    _ ≤ ∑ i, P.eventMass (fun z => (z i).1 ≠ (z i).2) :=
      event_mass_exists_le_sum P (fun i z => (z i).1 ≠ (z i).2)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have he := event_mass_image P (fun z => z i) (fun ab => ab.1 ≠ ab.2)
      rw [product_law_image_coordinate] at he
      exact he.symm.trans (maximal_coupling_error (p i) (q i))

/-- Tensorization of total variation with constant one: independent
products cost at most the sum of the individual distances. -/
theorem total_variation_product_law_le {I A : Type} [Fintype I]
    (p q : I → DiscreteDistribution A) :
    (productLaw p).totalvariation (productLaw q) ≤
      ∑ i, (p i).totalvariation (q i) :=
  (total_variation_le_coupling_error _ _ (productCoupling p q)
    (product_coupling_left p q) (product_coupling_right p q)).trans
      (product_coupling_error_le p q)

/-- The same theorem for the natural count vector laws already in use. -/
theorem total_variation_finite_product_le {I : Type} [Fintype I]
    (p q : I → DiscreteDistribution ℕ) :
    (finiteProduct p).totalvariation (finiteProduct q) ≤
      ∑ i, (p i).totalvariation (q i) := by
  simpa only [product_law_nat_eq] using total_variation_product_law_le p q

#print axioms general_product_has_sum
#print axioms product_image_components
#print axioms product_law_image_components
#print axioms product_law_image_coordinate
#print axioms product_law_image_transposition
#print axioms product_coupling_left
#print axioms product_coupling_right
#print axioms product_coupling_error_le
#print axioms total_variation_product_law_le

end DiscreteDistribution
end LambertDigits.Arithmetic.Model
