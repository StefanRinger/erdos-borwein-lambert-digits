import LambertDigits.Primes.ShortSums.PowerSumsFibers

/-!
# Mixed moment fibers in a shifted interval

The already established congruence count for canonical representatives
modulo `p^k` is transferred to the actual variables `1 ≤ x ≤ N ≤ p^k`.
The shift may be an arbitrary integer.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Canonical nonnegative representative of an integer. -/
def intResidueFin (m : ℕ) (hm : 0 < m) (a : ℤ) : Fin m :=
  ⟨(a % m).toNat, by
    have hnon : 0 ≤ a % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : a % (m : ℤ) < m := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
    omega⟩

theorem intResidueFin_modEq (m : ℕ) (hm : 0 < m) (a : ℤ) :
    ((intResidueFin m hm a).val : ℤ) ≡ a [ZMOD (m : ℤ)] := by
  have hnon : 0 ≤ a % (m : ℤ) := Int.emod_nonneg _ (by omega)
  change (((a % m).toNat : ℤ) % m) = a % m
  rw [Int.toNat_of_nonneg hnon, Int.emod_emod]

/-- An interval shifted by an integer, of length at most `m`,
remains injective modulo `m`. -/
theorem intervalResidue_injective {m N : ℕ} (hm : 0 < m) (hNm : N ≤ m)
    (a : ℤ) : Function.Injective
      (fun x : Fin N => intResidueFin m hm ((x.val : ℤ) + 1 - a)) := by
  intro x y hxy
  dsimp only at hxy
  have hmod : (x.val : ℤ) + 1 - a ≡ (y.val : ℤ) + 1 - a [ZMOD (m : ℤ)] :=
    (intResidueFin_modEq m hm _).symm.trans
      (by rw [hxy]; exact intResidueFin_modEq m hm _)
  have hc : (x.val : ℤ) ≡ y.val [ZMOD (m : ℤ)] := by
    have hh := hmod.add_right (a - 1)
    convert hh using 1 <;> ring
  have hxm : x.val < m := lt_of_lt_of_le x.isLt hNm
  have hym : y.val < m := lt_of_lt_of_le y.isLt hNm
  have heq := fin_eq_of_int_modEq (⟨x.val, hxm⟩ : Fin m) ⟨y.val, hym⟩ hc
  exact Fin.ext (congrArg (fun z : Fin m => z.val) heq)

theorem powerSum_modEq_of_pointwise {m s : ℕ} (x y : Fin s → ℤ)
    (hxy : ∀ i, x i ≡ y i [ZMOD (m : ℤ)]) (j : ℕ) :
    powerSum x j ≡ powerSum y j [ZMOD (m : ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  change (m : ℤ) ∣ (∑ i, y i ^ (j + 1)) - ∑ i, x i ^ (j + 1)
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => ((hxy i).pow (j + 1)).dvd

/-- A nonsingular mixed moment fiber within `1,…,N`. -/
def intervalMixedMomentFiber (p k N : ℕ) (a : ℤ) (c : Fin k → ℤ) :
    Finset (Fin k → Fin N) :=
  Finset.univ.filter fun x =>
    Function.Injective (fun i => ((x i).val + 1 : ZMod p)) ∧
      ∀ j : Fin k, powerSum (fun i => ((x i).val : ℤ) + 1 - a) j.val ≡
        c j [ZMOD (p : ℤ) ^ (j.val + 1)]

/-- The interval adapter loses no factor relative to the modular fiber bound. -/
theorem intervalMixedMomentFiber_card_le {p k N : ℕ}
    (hp : p.Prime) (hk : k < p) (hN : N ≤ p ^ k)
    (a : ℤ) (c : Fin k → ℤ) :
    (intervalMixedMomentFiber p k N a c).card ≤
      k.factorial * p ^ (k * (k - 1) / 2) := by
  classical
  by_cases hk0 : k = 0
  · subst k
    simpa using Finset.card_le_one_of_subsingleton
      (s := intervalMixedMomentFiber p 0 N a c)
  have hk1 : 1 ≤ k := by omega
  let f : (Fin k → Fin N) → (Fin k → Fin (p ^ k)) :=
    fun x i => intResidueFin (p ^ k) (pow_pos hp.pos k) (((x i).val : ℤ) + 1 - a)
  have hcong (x : Fin k → Fin N) (i : Fin k) :
      ((f x i).val : ℤ) ≡ ((x i).val : ℤ) + 1 - a [ZMOD (p : ℤ) ^ k] := by
    simpa only [Nat.cast_pow] using
      intResidueFin_modEq (p ^ k) (pow_pos hp.pos k) (((x i).val : ℤ) + 1 - a)
  have hmap : ∀ x ∈ intervalMixedMomentFiber p k N a c,
      f x ∈ nonsingularMixedMomentFiber p k c := by
    intro x hx
    obtain ⟨hxi, hxm⟩ := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i j hij
      change ((f x i).val : ZMod p) = ((f x j).val : ZMod p) at hij
      have heq (l : Fin k) : ((f x l).val : ZMod p) =
          ((x l).val : ZMod p) + 1 - (a : ZMod p) := by
        have hh := (hcong x l).of_dvd (pow_dvd_pow (p : ℤ) hk1)
        have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (by simpa using hh)
        simpa using hz
      apply hxi
      rw [heq i, heq j] at hij
      exact sub_left_injective hij
    · intro j
      have hm := powerSum_modEq_of_pointwise (m := p ^ k)
        (fun i => ((f x i).val : ℤ))
        (fun i => ((x i).val : ℤ) + 1 - a)
        (fun i => by simpa using hcong x i) j.val
      have hm' := hm.of_dvd (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt j.isLt))
      exact hm'.trans (hxm j)
  have hinj : Function.Injective f := by
    intro x y hxy
    funext i
    exact intervalResidue_injective (pow_pos hp.pos k) hN a (congrFun hxy i)
  exact (Finset.card_le_card_of_injOn f hmap
    (fun _ _ _ _ h => hinj h)).trans (nonsingularMixedMomentFiber_card_le hp hk c)

#print axioms intervalMixedMomentFiber_card_le

/-- Pairs with equal mixed moments; only the first tuple must
be nonsingular. -/
def intervalMixedMomentPairs (p k N : ℕ) (a : ℤ) :
    Finset ((Fin k → Fin N) × (Fin k → Fin N)) :=
  Finset.univ.filter fun xy =>
    Function.Injective (fun i => ((xy.1 i).val + 1 : ZMod p)) ∧
      ∀ j : Fin k,
        powerSum (fun i => ((xy.1 i).val : ℤ) + 1 - a) j.val ≡
          powerSum (fun i => ((xy.2 i).val : ℤ) + 1 - a) j.val
            [ZMOD (p : ℤ) ^ (j.val + 1)]

theorem intervalMixedMomentPairs_card_le {p k N : ℕ}
    (hp : p.Prime) (hk : k < p) (hN : N ≤ p ^ k) (a : ℤ) :
    (intervalMixedMomentPairs p k N a).card ≤
      N ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := by
  classical
  let S := intervalMixedMomentPairs p k N a
  have hmaps : (S : Set ((Fin k → Fin N) × (Fin k → Fin N))).MapsTo
      Prod.snd (Finset.univ : Finset (Fin k → Fin N)) := by
    intro x _
    exact Finset.mem_univ _
  have hfiber (y : Fin k → Fin N) : (S.filter fun xy => xy.2 = y).card ≤
      k.factorial * p ^ (k * (k - 1) / 2) := by
    let c : Fin k → ℤ := fun j =>
      powerSum (fun i => ((y i).val : ℤ) + 1 - a) j.val
    apply (Finset.card_le_card_of_injOn Prod.fst
      (s := S.filter fun xy => xy.2 = y)
      (t := intervalMixedMomentFiber p k N a c) ?_ ?_).trans
      (intervalMixedMomentFiber_card_le hp hk hN a c)
    · intro xy hxy
      obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hxy
      obtain ⟨hi, hm⟩ := (Finset.mem_filter.mp hs).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hi, ?_⟩
      intro j
      simpa only [heq] using hm j
    · intro xy hxy zw hzw heq
      exact Prod.ext heq ((Finset.mem_filter.mp hxy).2.trans
        (Finset.mem_filter.mp hzw).2.symm)
  calc
    S.card = ∑ y : Fin k → Fin N, (S.filter fun xy => xy.2 = y).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _y : Fin k → Fin N, k.factorial * p ^ (k * (k - 1) / 2) :=
      Finset.sum_le_sum fun y _ => hfiber y
    _ = N ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := by simp

#print axioms intervalMixedMomentPairs_card_le

end LambertDigits.Primes.ShortSums
