import LambertDigits.Primes.ShortSums.MomentConditioning
import LambertDigits.Primes.ShortSums.PowerSumsAffine

/-!
# Reducing a single residue class to a shorter interval

For `1 ≤ n ≤ N`, use `n = a.val + p z` with `0 ≤ z ≤ N/p`.
By the already established affine invariance of the moment system,
this reparametrization costs no factor.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

def residueQuotient (p N : ℕ) (n : Fin N) : Fin (N / p + 1) :=
  ⟨(n.val + 1) / p, Nat.lt_succ_of_le
    (Nat.div_le_div_right (Nat.succ_le_of_lt n.isLt))⟩

def residueClassesTuple (p N s : ℕ) (a : ZMod p) : Finset (Fin s → Fin N) :=
  Finset.univ.filter fun x => ∀ i, (((x i).val + 1 : ℕ) : ZMod p) = a

theorem residueQuotient_decomposition {p N : ℕ} (hp : 0 < p)
    (a : ZMod p) (x : Fin N) (hx : ((x.val + 1 : ℕ) : ZMod p) = a) :
    x.val + 1 = a.val + p * (residueQuotient p N x).val := by
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hr : (x.val + 1) % p = a.val := by
    have hh := congrArg ZMod.val hx
    exact (ZMod.val_natCast p (x.val + 1)).symm.trans hh
  simpa only [residueQuotient, hr] using (Nat.mod_add_div (x.val + 1) p).symm

theorem residueQuotient_injective_on {p N : ℕ} (hp : 0 < p) (a : ZMod p) :
    Set.InjOn (residueQuotient p N)
      {x : Fin N | ((x.val + 1 : ℕ) : ZMod p) = a} := by
  intro x hx y hy hxy
  have hqx := residueQuotient_decomposition hp a x hx
  have hqy := residueQuotient_decomposition hp a y hy
  have hval := congrArg (fun z : Fin (N / p + 1) => z.val) hxy
  rw [hval] at hqx
  apply Fin.ext
  omega

theorem tuple_frequency_eq_iff_power_sums {s k N : ℕ} (x y : Fin s → Fin N) :
    tupleFrequency (powerFrequency k N) x = tupleFrequency (powerFrequency k N) y ↔
      ∀ j : Fin k, powerSum (fun i => ((x i).val : ℤ) + 1) j.val =
        powerSum (fun i => ((y i).val : ℤ) + 1) j.val := by
  simp only [funext_iff, tupleFrequency, powerFrequency, Finset.sum_apply,
    powerSum, Nat.cast_add, Nat.cast_one]

theorem residueQuotient_preserves_moments {p N s k : ℕ} (hp : 0 < p)
    (a : ZMod p) (x y : Fin s → Fin N)
    (hx : ∀ i, (((x i).val + 1 : ℕ) : ZMod p) = a)
    (hy : ∀ i, (((y i).val + 1 : ℕ) : ZMod p) = a)
    (hxy : tupleFrequency (powerFrequency k N) x =
      tupleFrequency (powerFrequency k N) y) :
    tupleFrequency (powerFrequency k (N / p + 1)) (fun i => residueQuotient p N (x i)) =
      tupleFrequency (powerFrequency k (N / p + 1))
        (fun i => residueQuotient p N (y i)) := by
  rw [tuple_frequency_eq_iff_power_sums] at hxy ⊢
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  have hxaff (i : Fin s) : ((x i).val : ℤ) + 1 =
      (p : ℤ) * (((residueQuotient p N (x i)).val : ℤ) + 1) + ((a.val : ℤ) - p) := by
    have hh := congrArg (fun n : ℕ => (n : ℤ))
      (residueQuotient_decomposition hp a (x i) (hx i))
    push_cast at hh
    nlinarith only [hh]
  have hyaff (i : Fin s) : ((y i).val : ℤ) + 1 =
      (p : ℤ) * (((residueQuotient p N (y i)).val : ℤ) + 1) + ((a.val : ℤ) - p) := by
    have hh := congrArg (fun n : ℕ => (n : ℤ))
      (residueQuotient_decomposition hp a (y i) (hy i))
    push_cast at hh
    nlinarith only [hh]
  apply (powerSums_affine_iff _ _ ((a.val : ℤ) - p) hp0).mp
  simpa only [hxaff, hyaff] using hxy

/-- Every residue-class energy is controlled by the Vinogradov
moment on `1,…,N/p+1`. -/
theorem residue_classes_energy_le {p N s k : ℕ} (hp : 0 < p) (a : ZMod p) :
    fiberEnergy (tupleFrequency (powerFrequency k N)) (residueClassesTuple p N s a) ≤
      vinogradovCount s k (N / p + 1) := by
  classical
  letI : DecidableEq (Fin k → ℤ) := Classical.decEq _
  rw [← moment_energy_univ k s (N / p + 1)]
  unfold momentEnergy fiberEnergy
  let q : (Fin s → Fin N) → (Fin s → Fin (N / p + 1)) :=
    fun x i => residueQuotient p N (x i)
  apply Finset.card_le_card_of_injOn (fun xy => (q xy.1, q xy.2))
  · intro xy hxy
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    apply Finset.mem_filter.mpr
    refine ⟨by simp, ?_⟩
    exact residueQuotient_preserves_moments hp a xy.1 xy.2
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 heq
  · intro xy hxy zw hzw heq
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
    obtain ⟨hz, hw⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hzw).1
    have hqinj (x y : Fin s → Fin N) (hx : x ∈ residueClassesTuple p N s a)
        (hy : y ∈ residueClassesTuple p N s a) (hq : q x = q y) : x = y := by
      funext i
      exact residueQuotient_injective_on hp a
        ((Finset.mem_filter.mp hx).2 i) ((Finset.mem_filter.mp hy).2 i) (congrFun hq i)
    exact Prod.ext (hqinj xy.1 zw.1 hx hz (congrArg Prod.fst heq))
      (hqinj xy.2 zw.2 hy hw (congrArg Prod.snd heq))

#print axioms residue_classes_energy_le

end LambertDigits.Primes.ShortSums
