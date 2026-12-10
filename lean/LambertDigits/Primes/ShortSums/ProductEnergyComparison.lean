import LambertDigits.Primes.ShortSums.InhomogeneousEnergy

/-!
# Product energy with a support condition on the first coordinate pair

After fixing this pair, the remaining equation is inhomogeneous.
Cauchy bounds it by the homogeneous energy of the second factor.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

theorem product_energy_le_support_card_mul {A B C : Type*} [AddCommGroup C]
    (f : A → C) (g : B → C) (S : Finset A) (T : Finset B) (K : Finset (A × A))
    (hK : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ T, ∀ b' ∈ T,
      f a + g b = f a' + g b' → (a, a') ∈ K) :
    fiberEnergy (fun ab : A × B => f ab.1 + g ab.2) (S ×ˢ T) ≤
      K.card * fiberEnergy g T := by
  classical
  let E := (((S ×ˢ T) ×ˢ (S ×ˢ T)).filter fun uv =>
    f uv.1.1 + g uv.1.2 = f uv.2.1 + g uv.2.2)
  let π : ((A × B) × (A × B)) → A × A := fun uv => (uv.1.1, uv.2.1)
  have hmap : (E : Set ((A × B) × (A × B))).MapsTo π K := by
    intro uv huv
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hu
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hv
    exact hK _ ha _ ha' _ hb _ hb' heq
  have hfiber (aa : A × A) : (E.filter fun uv => π uv = aa).card ≤
      fiberEnergy g T := by
    let U := (T ×ˢ T).filter fun bb => g bb.1 - g bb.2 = f aa.2 - f aa.1
    apply (Finset.card_le_card_of_injOn (fun uv => (uv.1.2, uv.2.2))
      (s := E.filter fun uv => π uv = aa) (t := U) ?_ ?_).trans
      (inhomogeneous_energy_le g T (f aa.2 - f aa.1))
    · intro uv huv
      obtain ⟨hE, hπ⟩ := Finset.mem_filter.mp huv
      obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hE
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
      have ha : uv.1.1 = aa.1 := congrArg Prod.fst hπ
      have ha' : uv.2.1 = aa.2 := congrArg Prod.snd hπ
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hv).2⟩, ?_⟩
      rw [ha, ha'] at heq
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using heq)
    · intro uv huv wz hwz heq
      have hπ := (Finset.mem_filter.mp huv).2.trans (Finset.mem_filter.mp hwz).2.symm
      exact Prod.ext
        (Prod.ext (congrArg (fun z : A × A => z.1) hπ)
          (congrArg (fun z : B × B => z.1) heq))
        (Prod.ext (congrArg (fun z : A × A => z.2) hπ)
          (congrArg (fun z : B × B => z.2) heq))
  change E.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    (∑ aa ∈ K, (E.filter fun uv => π uv = aa).card) ≤ ∑ _aa ∈ K, fiberEnergy g T :=
      Finset.sum_le_sum fun aa _ => hfiber aa
    _ = K.card * fiberEnergy g T := by simp

#print axioms product_energy_le_support_card_mul

end LambertDigits.Primes.ShortSums
