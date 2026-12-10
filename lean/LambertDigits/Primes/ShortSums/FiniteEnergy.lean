import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite fiber energies and conditioning

These purely finite Cauchy steps handle an arbitrary map into an
arbitrary target space. Specialization to moment vectors comes afterwards.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

/-- Number of tuple pairs in a set with the same image value. -/
def fiberEnergy {A B : Type*} (f : A → B) (S : Finset A) : ℕ := by
  classical
  exact ((S ×ˢ S).filter fun xy => f xy.1 = f xy.2).card

/-- Energy is the sum of the squares of the fiber sizes. -/
theorem fiber_energy_eq_sum {A B : Type*} (f : A → B) (S : Finset A)
    (T : Finset B) (hT : ∀ x ∈ S, f x ∈ T) :
    fiberEnergy f S = ∑ b ∈ T, (S.filter fun x => f x = b).card ^ 2 := by
  classical
  let E := (S ×ˢ S).filter fun xy => f xy.1 = f xy.2
  have hmap : (E : Set (A × A)).MapsTo (fun xy => f xy.1) T := by
    intro xy hxy
    exact hT xy.1 (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
  change E.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro b _
  have hfib : (E.filter fun xy => f xy.1 = b) =
      (S.filter fun x => f x = b) ×ˢ (S.filter fun x => f x = b) := by
    ext xy
    simp only [E, Finset.mem_filter, Finset.mem_product]
    aesop
  rw [hfib, Finset.card_product, pow_two]

theorem fiber_energy_eq_sum_image {A B : Type*} (f : A → B) (S : Finset A) :
    fiberEnergy f S = ∑ b ∈ S.image f, (S.filter fun x => f x = b).card ^ 2 := by
  classical
  exact fiber_energy_eq_sum f S (S.image f) (fun x hx => Finset.mem_image_of_mem f hx)

theorem fiber_energy_mono {A B : Type*} (f : A → B) {S T : Finset A}
    (hST : S ⊆ T) : fiberEnergy f S ≤ fiberEnergy f T := by
  classical
  apply Finset.card_le_card
  intro xy hxy
  obtain ⟨hxy, heq⟩ := Finset.mem_filter.mp hxy
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hST hx, hST hy⟩, heq⟩

/-- An injective reparametrization preserving the image value
preserves energy exactly. -/
theorem fiber_energy_image {A B C : Type*} (f : A → C) (g : B → C)
    (e : A → B) (he : Function.Injective e) (hf : ∀ x, g (e x) = f x)
    (S : Finset A) : fiberEnergy g (S.image e) = fiberEnergy f S := by
  classical
  symm
  apply Finset.card_bij (fun xy _ => (e xy.1, e xy.2))
  · intro xy hxy
    obtain ⟨hxy, heq⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem e hx, Finset.mem_image_of_mem e hy⟩, ?_⟩
    simpa only [hf] using heq
  · intro xy _ uv _ heq
    exact Prod.ext (he (congrArg Prod.fst heq)) (he (congrArg Prod.snd heq))
  · intro xy hxy
    obtain ⟨hxy, heq⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hy
    refine ⟨(x, y), ?_, Prod.ext hxeq hyeq⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
    rw [← hxeq, ← hyeq, hf, hf] at heq
    exact heq

/-- Splitting by an arbitrary property: total energy is at most
twice the sum of the two partial energies. -/
theorem fiber_energy_split_le {A B : Type*} (f : A → B) (S : Finset A)
    (Q : A → Prop) :
    fiberEnergy f S ≤ 2 *
      (fiberEnergy f (S.filter Q) + fiberEnergy f (S.filter fun x => ¬Q x)) := by
  classical
  let T := S.image f
  have hmap (x : A) (hx : x ∈ S) : f x ∈ T := Finset.mem_image_of_mem f hx
  have hcount (b : B) : (S.filter fun x => f x = b).card =
      ((S.filter Q).filter fun x => f x = b).card +
        ((S.filter fun x => ¬Q x).filter fun x => f x = b).card := by
    simpa only [Finset.filter_filter, and_comm] using
      (Finset.card_filter_add_card_filter_not (s := S.filter fun x => f x = b) Q).symm
  rw [fiber_energy_eq_sum f S T hmap,
    fiber_energy_eq_sum f (S.filter Q) T (fun x hx => hmap x (Finset.mem_filter.mp hx).1),
    fiber_energy_eq_sum f (S.filter fun x => ¬Q x) T
      (fun x hx => hmap x (Finset.mem_filter.mp hx).1)]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [hcount b]
  have hreal :
      ((((S.filter Q).filter fun x => f x = b).card : ℚ) +
        (((S.filter fun x => ¬Q x).filter fun x => f x = b).card : ℚ)) ^ 2 ≤
      2 * ((((S.filter Q).filter fun x => f x = b).card : ℚ) ^ 2 +
        (((S.filter fun x => ¬Q x).filter fun x => f x = b).card : ℚ) ^ 2) := by
    nlinarith [sq_nonneg ((((S.filter Q).filter fun x => f x = b).card : ℚ) -
      (((S.filter fun x => ¬Q x).filter fun x => f x = b).card : ℚ))]
  exact_mod_cast hreal

/-- Cauchy for an arbitrary finite cover of a set. -/
theorem fiber_energy_cover_le {A B I : Type*} (f : A → B) (S : Finset A)
    (K : Finset I) (U : I → Finset A)
    (hcover : ∀ x ∈ S, ∃ i ∈ K, x ∈ U i) :
    fiberEnergy f S ≤ K.card * ∑ i ∈ K, fiberEnergy f (U i) := by
  classical
  let V := K.biUnion U
  let T := V.image f
  have hSV : S ⊆ V := by
    intro x hx
    exact Finset.mem_biUnion.mpr (hcover x hx)
  have hmapS (x : A) (hx : x ∈ S) : f x ∈ T := Finset.mem_image_of_mem f (hSV hx)
  have hmapU (i : I) (hi : i ∈ K) (x : A) (hx : x ∈ U i) : f x ∈ T :=
    Finset.mem_image_of_mem f (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
  have hcount (b : B) : (S.filter fun x => f x = b).card ≤
      ∑ i ∈ K, ((U i).filter fun x => f x = b).card := by
    calc
      (S.filter fun x => f x = b).card ≤ (V.filter fun x => f x = b).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hSV)
      _ = (K.biUnion fun i => (U i).filter fun x => f x = b).card := by
        change ((K.biUnion U).filter fun x => f x = b).card = _
        rw [Finset.filter_biUnion]
      _ ≤ ∑ i ∈ K, ((U i).filter fun x => f x = b).card := Finset.card_biUnion_le
  have hsums : (∑ b ∈ T, ∑ i ∈ K, ((U i).filter fun x => f x = b).card ^ 2) =
      ∑ i ∈ K, fiberEnergy f (U i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact (fiber_energy_eq_sum f (U i) T (hmapU i hi)).symm
  rw [fiber_energy_eq_sum f S T hmapS]
  calc
    (∑ b ∈ T, (S.filter fun x => f x = b).card ^ 2) ≤
        ∑ b ∈ T, K.card * ∑ i ∈ K, ((U i).filter fun x => f x = b).card ^ 2 := by
      apply Finset.sum_le_sum
      intro b _
      apply (Nat.pow_le_pow_left (hcount b) 2).trans
      simpa using Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℕ))
        (fun i => ((U i).filter fun x => f x = b).card)
    _ = K.card * ∑ i ∈ K, fiberEnergy f (U i) := by rw [← Finset.mul_sum, hsums]

/-- Some member of the cover has energy controlling the total
energy up to the square of the cover size. -/
theorem exists_fiber_energy_cover_bound {A B I : Type*} (f : A → B) (S : Finset A)
    (K : Finset I) (hK : K.Nonempty) (U : I → Finset A)
    (hcover : ∀ x ∈ S, ∃ i ∈ K, x ∈ U i) :
    ∃ i ∈ K, fiberEnergy f S ≤ K.card ^ 2 * fiberEnergy f (U i) := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image K (fun i => fiberEnergy f (U i)) hK
  refine ⟨i, hi, ?_⟩
  have hsum : (∑ j ∈ K, fiberEnergy f (U j)) ≤ K.card * fiberEnergy f (U i) := by
    calc
      (∑ j ∈ K, fiberEnergy f (U j)) ≤ ∑ _j ∈ K, fiberEnergy f (U i) :=
        Finset.sum_le_sum fun j hj => hmax j hj
      _ = K.card * fiberEnergy f (U i) := by simp
  calc
    fiberEnergy f S ≤ K.card * ∑ j ∈ K, fiberEnergy f (U j) :=
      fiber_energy_cover_le f S K U hcover
    _ ≤ K.card * (K.card * fiberEnergy f (U i)) := Nat.mul_le_mul_left _ hsum
    _ = K.card ^ 2 * fiberEnergy f (U i) := by ring

end LambertDigits.Primes.ShortSums
