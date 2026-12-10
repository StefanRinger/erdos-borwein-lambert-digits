import LambertDigits.Primes.ShortSums.FiniteEnergy
import LambertDigits.Primes.ShortSums.ResidueClassesHoelder
import LambertDigits.Primes.ShortSums.MomentScaling

/-!
# Product moments and finite fiber energies

The integral norm of a first frequency block and a power of the second
block counts exactly the energy of their sum frequency. The normalization
is the same as in the established torus orthogonality.
-/

noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

theorem fiber_energy_subtype {A B : Type*} (f : A → B) (S : Finset A) :
    fiberEnergy (fun x : S => f x) Finset.univ = fiberEnergy f S := by
  have h := fiber_energy_image (fun x : S => f x) f
    (fun x : S => (x : A)) Subtype.val_injective (fun _ => rfl) Finset.univ
  apply h.symm.trans
  congr 1
  ext x
  simp

theorem integral_fourier_polynomial_eq_fiber_energy {I D : Type*}
    [Fintype I] [Fintype D] (f : I → D → ℤ) :
    (∫ α : UnitAddTorus D, ‖fourierPolynomial f α‖ ^ (2 : ℕ) ∂torusHaar D) =
      (fiberEnergy f Finset.univ : ℝ) := by
  rw [show (fun α : UnitAddTorus D => ‖fourierPolynomial f α‖ ^ (2 : ℕ)) =
    (fun α => ‖∑ i : I, UnitAddTorus.mFourier (f i) α‖ ^ (2 : ℕ)) by
      funext α; rw [fourier_polynomial_apply]]
  rw [integral_fourier_energy]
  congr 1
  unfold fiberEnergy
  congr 1
  ext xy
  simp

def productFrequency {I J D : Type*} (f : I → D → ℤ) (g : J → D → ℤ)
    (s : ℕ) (u : I × (Fin s → J)) : D → ℤ :=
  f u.1 + tupleFrequency g u.2

theorem fourier_polynomial_product_frequency {I J D : Type*}
    [Fintype I] [Fintype J] [Fintype D]
    (f : I → D → ℤ) (g : J → D → ℤ) (s : ℕ) (α : UnitAddTorus D) :
    fourierPolynomial (productFrequency f g s) α =
      fourierPolynomial f α * (fourierPolynomial g α) ^ s := by
  simp only [fourier_polynomial_apply, productFrequency, Fintype.sum_prod_type,
    UnitAddTorus.mFourier_add]
  rw [m_fourier_sum_power]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Product moment as exact fiber energy, without size assumptions. -/
theorem integral_product_moment_eq {I J D : Type*}
    [Fintype I] [Fintype J] [Fintype D]
    (f : I → D → ℤ) (g : J → D → ℤ) (s : ℕ) :
    (∫ α : UnitAddTorus D,
      ‖fourierPolynomial f α‖ ^ (2 : ℕ) * ‖fourierPolynomial g α‖ ^ (2 * s)
        ∂torusHaar D) =
      (fiberEnergy (productFrequency f g s) Finset.univ : ℝ) := by
  rw [← integral_fourier_polynomial_eq_fiber_energy]
  apply integral_congr_ae
  filter_upwards [] with α
  rw [fourier_polynomial_product_frequency, norm_mul, norm_pow, mul_pow, ← pow_mul]
  congr 2
  omega

theorem sum_fourier_polynomial_fiber {J R D : Type*}
    [Fintype J] [Fintype R] [Fintype D]
    (g : J → D → ℤ) (r : J → R) (α : UnitAddTorus D) :
    (∑ a : R, fourierPolynomial (fun j : {j // r j = a} => g j) α) =
      fourierPolynomial g α := by
  have h := Equiv.sum_comp (Equiv.sigmaFiberEquiv r)
    (fun j => UnitAddTorus.mFourier (g j) α)
  simpa only [Fintype.sum_sigma, Equiv.sigmaFiberEquiv_apply, fourier_polynomial_apply] using h

/-- The weighted Hölder step as a pure statement about finite
product energies. The class of the last variables is the same on both sides. -/
theorem exists_product_energy_fiber_bound {I J R D : Type*}
    [Fintype I] [Fintype J] [Fintype R] [Nonempty R] [Fintype D]
    (f : I → D → ℤ) (g : J → D → ℤ) (r : J → R)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ a : R,
      (fiberEnergy (productFrequency f g s) Finset.univ : ℝ) ≤
        (Fintype.card R : ℝ) ^ (2 * s) *
          (fiberEnergy (productFrequency f (fun j : {j // r j = a} => g j) s)
            Finset.univ : ℝ) := by
  obtain ⟨a, ha⟩ := exists_integral_residue_bound (fourierPolynomial f)
    (fun a : R => fourierPolynomial (fun j : {j // r j = a} => g j))
    (n := 2 * s) (by omega)
  refine ⟨a, ?_⟩
  simp_rw [sum_fourier_polynomial_fiber] at ha
  simpa only [integral_product_moment_eq] using ha

/-- Removing subtypes in a product of the first block and tuples
of the second block; the admissible values remain as finite sets. -/
theorem product_energy_subtypes {I J D : Type*}
    (f : I → D → ℤ) (g : J → D → ℤ)
    (S : Finset I) (T : Finset J) (s : ℕ) :
    fiberEnergy (productFrequency (fun i : S => f i) (fun j : T => g j) s)
      Finset.univ =
        fiberEnergy (productFrequency f g s)
          (S ×ˢ Fintype.piFinset (fun _ : Fin s => T)) := by
  let e : (S × (Fin s → T)) → (I × (Fin s → J)) :=
    fun u => (u.1.val, fun i => (u.2 i).val)
  have he : Function.Injective e := by
    intro u v huv
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst huv
    · funext i
      apply Subtype.ext
      exact congrFun (congrArg Prod.snd huv) i
  have hf (u : S × (Fin s → T)) :
      productFrequency f g s (e u) =
        productFrequency (fun i : S => f i) (fun j : T => g j) s u := rfl
  have h := fiber_energy_image _ _ e he hf Finset.univ
  apply h.symm.trans
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1.property, fun i => (v.2 i).property⟩
  · rintro ⟨hu, hv⟩
    exact ⟨(⟨u.1, hu⟩, fun i => ⟨u.2 i, hv i⟩), rfl⟩

theorem product_energy_first_subtype {I J D : Type*} [Fintype J]
    (f : I → D → ℤ) (g : J → D → ℤ) (S : Finset I) (s : ℕ) :
    fiberEnergy (productFrequency (fun i : S => f i) g s) Finset.univ =
      fiberEnergy (productFrequency f g s) (S ×ˢ Finset.univ) := by
  let e : (S × (Fin s → J)) → (I × (Fin s → J)) := fun u => (u.1.val, u.2)
  have he : Function.Injective e := by
    intro u v huv
    exact Prod.ext (Subtype.ext (congrArg Prod.fst huv))
      (congrArg (fun z : I × (Fin s → J) => z.2) huv)
  have h := fiber_energy_image _ _ e he
    (fun _ => (rfl : productFrequency f g s (e _) =
      productFrequency (fun i : S => f i) g s _)) Finset.univ
  apply h.symm.trans
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, and_true]
  constructor
  · rintro ⟨v, rfl⟩
    exact v.1.property
  · intro hu
    exact ⟨(⟨u.1, hu⟩, u.2), rfl⟩

theorem product_energy_subtype_restriction {I J D : Type*} [Fintype J]
    (f : I → D → ℤ) (g : J → D → ℤ) (S : Finset I) (Q : J → Prop) (s : ℕ) :
    fiberEnergy (productFrequency (fun i : S => f i) (fun j : {j // Q j} => g j) s)
      Finset.univ =
        fiberEnergy (productFrequency f g s)
          (S ×ˢ (Finset.univ.filter fun x : Fin s → J => ∀ i, Q (x i))) := by
  let e : (S × (Fin s → {j // Q j})) → (I × (Fin s → J)) :=
    fun u => (u.1.val, fun i => (u.2 i).val)
  have he : Function.Injective e := by
    intro u v huv
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst huv)
    · funext i
      exact Subtype.ext (congrFun (congrArg Prod.snd huv) i)
  have h := fiber_energy_image _ _ e he
    (fun _ => (rfl : productFrequency f g s (e _) =
      productFrequency (fun i : S => f i) (fun j : {j // Q j} => g j) s _)) Finset.univ
  apply h.symm.trans
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_filter]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1.property, fun i => (v.2 i).property⟩
  · rintro ⟨hu, hv⟩
    exact ⟨(⟨u.1, hu⟩, fun i => ⟨u.2 i, hv i⟩), rfl⟩

theorem exists_product_energy_partition_bound {I J R D : Type*}
    [Fintype J] [Fintype R] [Nonempty R] [Fintype D]
    (f : I → D → ℤ) (g : J → D → ℤ) (S : Finset I) (r : J → R)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ a : R,
      (fiberEnergy (productFrequency f g s) (S ×ˢ Finset.univ) : ℝ) ≤
        (Fintype.card R : ℝ) ^ (2 * s) *
          (fiberEnergy (productFrequency f g s)
            (S ×ˢ (Finset.univ.filter fun x : Fin s → J => ∀ i, r (x i) = a)) : ℝ) := by
  obtain ⟨a, ha⟩ := exists_product_energy_fiber_bound (fun i : S => f i) g r hs
  refine ⟨a, ?_⟩
  rw [product_energy_subtype_restriction] at ha
  simpa only [product_energy_first_subtype] using ha

#print axioms integral_product_moment_eq
#print axioms exists_product_energy_fiber_bound

end LambertDigits.Primes.ShortSums
