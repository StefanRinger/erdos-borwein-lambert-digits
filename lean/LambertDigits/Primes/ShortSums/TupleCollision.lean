import LambertDigits.Primes.ShortSums.FiniteEnergy
import LambertDigits.Primes.ShortSums.MomentCollision
import Mathlib.Logic.Equiv.Fintype

/-!
# A fixed coordinate collision as a smaller frequency energy

Two equal coordinates are replaced by a single doubly weighted frequency.
The finite reparametrization is independent of the subsequent Hölder step.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

def collisionTuple (I : Type*) [Fintype I] (b : ℕ) (i j : Fin b) : Finset (Fin b → I) :=
  Finset.univ.filter fun x => x i = x j

def doubleTuple {I : Type*} (n : ℕ) (u : I × (Fin n → I)) : Fin (n + 2) → I :=
  Fin.cons u.1 (Fin.cons u.1 u.2)

theorem double_tuple_injective {I : Type*} (n : ℕ) :
    Function.Injective (doubleTuple (I := I) n) := by
  intro u v huv
  apply Prod.ext
  · have h := congrFun huv 0
    simpa [doubleTuple] using h
  · funext i
    have h := congrFun huv i.succ.succ
    simpa [doubleTuple] using h

theorem double_tuple_frequency {I D : Type*} (f : I → D → ℤ) (n : ℕ)
    (u : I × (Fin n → I)) :
    tupleFrequency f (doubleTuple n u) = (2 : ℤ) • f u.1 + tupleFrequency f u.2 := by
  simp [tupleFrequency, doubleTuple, Fin.sum_univ_succ, two_mul, add_assoc]

theorem collision_tuple_zero_one_eq_image {I : Type*} [Fintype I] (n : ℕ) :
    collisionTuple I (n + 2) 0 (Fin.succ (0 : Fin (n + 1))) =
      Finset.univ.image (doubleTuple (I := I) n) := by
  ext x
  simp only [collisionTuple, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨(x 0, fun i => x i.succ.succ), ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => rfl) j) i
    · rfl
    · exact hx
  · rintro ⟨u, rfl⟩
    simp [doubleTuple]

/-- Exact counting adapter for the collision of the first two coordinates. -/
theorem fiber_energy_collision_zero_one {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (n : ℕ) :
    fiberEnergy (tupleFrequency f)
      (collisionTuple I (n + 2) 0 (Fin.succ (0 : Fin (n + 1)))) =
        collisionEnergy f (n + 2) := by
  rw [collision_tuple_zero_one_eq_image]
  have he := fiber_energy_image
    (fun u : I × (Fin n → I) => (2 : ℤ) • f u.1 + tupleFrequency f u.2)
    (tupleFrequency f) (doubleTuple n) (double_tuple_injective n) (double_tuple_frequency f n)
    Finset.univ
  trans fiberEnergy
    (fun u : I × (Fin n → I) => (2 : ℤ) • f u.1 + tupleFrequency f u.2) Finset.univ
  · convert he using 1
    congr 1
    ext u
    simp
  unfold fiberEnergy collisionEnergy collisionFrequency
  congr 1
  ext xy
  simp

/-- A permutation can map two specified distinct positions
to two other distinct positions. -/
theorem exists_perm_pair {A : Type*} (i₀ j₀ i j : A)
    (h₀ : i₀ ≠ j₀) (h : i ≠ j) :
    ∃ σ : Equiv.Perm A, σ i₀ = i ∧ σ j₀ = j := by
  let u : Bool → A := fun t => if t then i₀ else j₀
  let v : Bool → A := fun t => if t then i else j
  have hu : Function.Injective u := by
    intro a b hab
    cases a <;> cases b <;> simp_all [u]
  have hv : Function.Injective v := by
    intro a b hab
    cases a <;> cases b <;> simp_all [v]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair u v hu hv
  exact ⟨σ, by simpa [u, v] using hσ true, by simpa [u, v] using hσ false⟩

theorem tuple_frequency_comp_perm {I D : Type*} {b : ℕ}
    (f : I → D → ℤ) (x : Fin b → I) (σ : Equiv.Perm (Fin b)) :
    tupleFrequency f (x ∘ σ) = tupleFrequency f x := by
  exact Equiv.sum_comp σ (fun l => f (x l))

theorem fiber_energy_collision_perm {I D : Type*} [Fintype I] {b : ℕ}
    (f : I → D → ℤ) (σ : Equiv.Perm (Fin b)) (i j : Fin b) :
    fiberEnergy (tupleFrequency f) (collisionTuple I b (σ i) (σ j)) =
      fiberEnergy (tupleFrequency f) (collisionTuple I b i j) := by
  let e : (Fin b → I) → (Fin b → I) := fun x => x ∘ σ
  have he : Function.Injective e := by
    intro x y hxy
    funext l
    have h := congrFun hxy (σ.symm l)
    simpa [e, Function.comp_def] using h
  have himage : (collisionTuple I b (σ i) (σ j)).image e =
      collisionTuple I b i j := by
    ext x
    simp only [Finset.mem_image, collisionTuple, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨x ∘ σ.symm, ?_, ?_⟩
      · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hx
      · funext l
        simp [e]
  have henergy := fiber_energy_image (tupleFrequency f) (tupleFrequency f) e he
    (fun x => tuple_frequency_comp_perm f x σ) (collisionTuple I b (σ i) (σ j))
  apply henergy.symm.trans
  congr 1
  convert himage using 1
  ext x
  simp

/-- Every fixed collision of two distinct positions has the
same doubly weighted frequency energy. -/
theorem fiber_energy_collision {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) {b : ℕ} (hb : 2 ≤ b) (i j : Fin b) (hij : i ≠ j) :
    fiberEnergy (tupleFrequency f) (collisionTuple I b i j) =
      collisionEnergy f b := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 2 := ⟨b - 2, by omega⟩
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_perm_pair
    (0 : Fin (n + 2)) (Fin.succ (0 : Fin (n + 1))) i j
    (by intro h; have := congrArg Fin.val h; simp at this) hij
  calc
    fiberEnergy (tupleFrequency f) (collisionTuple I (n + 2) i j) =
        fiberEnergy (tupleFrequency f)
          (collisionTuple I (n + 2) 0 (Fin.succ (0 : Fin (n + 1)))) := by
      simpa only [hσ₀, hσ₁] using fiber_energy_collision_perm f σ 0
        (Fin.succ (0 : Fin (n + 1)))
    _ = collisionEnergy f (n + 2) := fiber_energy_collision_zero_one f n

end LambertDigits.Primes.ShortSums
