import LambertDigits.Sieve.SieveHelpersGeometry

/-!
# Relative sieve with prime-dependent local multiplicities

This is the form of the proved Hooley sieve needed for the squarefree
exact-core convention. It permits 0 ≤ q(p) ≤ m/p; selected primes may have
local density 1/p and unselected primes density m/p. The proof is adapted
from the general-sieve window theorem and uses the same proved
band assembly. There is no unproved sieve input.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks

open LambertDigits.Sieve LambertDigits.Sieve.RelativeSieve
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelBandExpansion LambertDigits.Arithmetic.Model.ModelBands
open LambertDigits.Arithmetic.Model.ModelBandError

set_option backward.isDefEq.respectTransparency false

/-- The complete prime window conclusion of the relative sieve.

The only sample specific hypothesis is explicitly the count of all prime
subsets S⊆P. It is later supplied by the actual CRT counts, not by a
probabilistic model contract. Natural shifts, a dyadic sample and an
initial modulus are not part of this generic statement. -/
theorem sieve_window_variable_density {Ω : Type}
    (N z : ℝ) (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N) (hz : 1 ≤ z)
    (k : ℕ) (hk : Even k) (m : ℕ) (hm : 1 ≤ m) (hkm : 2 * m ≤ k)
    (hε : sieveEpsilon m k ≤ 1)
    (hupper : z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹))
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ max (2 * (m : ℝ)) sieveThreshold < (p : ℝ) ∧
      (p : ℝ) ≤ z)
    (q : ℕ → ℝ) (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ (m : ℝ) / p)
    (I : Finset Ω) (hit : Ω → ℕ → Prop) (X : ℝ) (hX : 0 ≤ X)
    (hcnt : ∀ S : Finset ℕ, S ⊆ P →
      |(∑ n ∈ I, allHits S (hit n)) - X * ∏ p ∈ S, q p| ≤
        (m : ℝ) ^ S.card) :
    |((I.filter (fun n => ∀ p ∈ P, ¬ hit n p)).card : ℝ) -
      X * ∏ p ∈ P, (1 - q p)| ≤
        (sieveEpsilon m k / 2) * X * (∏ p ∈ P, (1 - q p)) +
          N ^ (1 / 4 : ℝ) * (Real.log N) ^ (m + 1) := by
  classical
  let K : ℕ := count z
  let B : Fin K → Finset ℕ := fun i => band P z i.val
  let kB : Fin K → ℕ := fun i => k + 2 * i.val
  have hsub (i : Fin K) : B i ⊆ P := band_subset P z i.val
  have hprime (i : Fin K) : ∀ p ∈ B i, p.Prime :=
    fun p hp => (hP p (hsub i hp)).1
  have hdis : Pairwise (fun i j : Fin K => Disjoint (B i) (B j)) := by
    intro i j hij
    exact bands_disjoint P hz (fun h => hij (Fin.ext h))
  have hcover : Finset.univ.biUnion B = P := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      exact hsub i hpi
    · intro p hp
      obtain ⟨i, hi, hpi⟩ := prime_window_covers P hz
        (fun p hp => ⟨by
          have hp2 : (2 : ℝ) < p :=
            sieve_threshold_ge_two.trans_lt ((le_max_right _ _).trans_lt (hP p hp).2.1)
          have hp2n : 2 < p := by exact_mod_cast hp2
          exact_mod_cast (show 3 ≤ p by omega), (hP p hp).2.2⟩) p hp
      exact Finset.mem_biUnion.mpr ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, hpi⟩
  have hq0 : ∀ i : Fin K, ∀ p ∈ B i, 0 ≤ q p := by
    intro i p hp
    exact (hq p (hsub i hp)).1
  have hqh : ∀ i : Fin K, ∀ p ∈ B i, q p ≤ 1 / 2 := by
    intro i p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime i p hp).pos
    have hbig := (le_max_left _ _).trans_lt (hP p (hsub i hp)).2.1
    exact (hq p (hsub i hp)).2.trans ((div_le_iff₀ hp0).mpr (by linarith))
  have hM : ∀ i : Fin K, (∑ p ∈ B i, q p) ≤ (m : ℝ) := by
    intro i
    have hband := sieve_threshold_band (B i) (bound z (i.val + 1))
      (bound_pos (zero_lt_one.trans_le hz) _).le (by
        intro p hp
        have hpb := (Finset.mem_filter.mp hp).2
        refine ⟨hprime i p hp, ?_, ?_⟩
        · exact max_lt_iff.mpr
            ⟨(le_max_right _ _).trans_lt (hP p (hsub i hp)).2.1, hpb.1⟩
        · rw [bound_square (zero_le_one.trans hz)]
          exact hpb.2)
    calc
      (∑ p ∈ B i, q p) ≤ ∑ p ∈ B i, (m : ℝ) / p :=
        Finset.sum_le_sum (fun p hp => (hq p (hsub i hp)).2)
      _ ≤ m := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.mul_sum]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hband (Nat.cast_nonneg m)
  have hkpos : 0 < k := by omega
  have hsum : (∑ i : Fin K, Real.exp (2 * (m : ℝ)) * (m : ℝ) ^ kB i /
      ((kB i).factorial : ℝ)) ≤ sieveEpsilon m k / 3 := by
    change (∑ i : Fin K, bandError m k i.val) ≤ _
    rw [Fin.sum_univ_eq_sum_range]
    apply (band_error_sum_le hkpos hkm (Finset.range K)).trans
    exact le_of_eq (by unfold sieveEpsilon; ring)
  have hcap : ∀ S ∈ bandSelection B kB,
      ((∏ p ∈ bandUnion S, p : ℕ) : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    intro S hS
    exact band_selection_modulus_budget P hN hz k K hupper S hS
  have hcntB : ∀ S ∈ bandSelection B kB,
      |(∑ n ∈ I, allHits (bandUnion S) (hit n)) -
        X * ∏ p ∈ bandUnion S, q p| ≤
          (m : ℝ) ^ (bandUnion S).card := by
    intro S hS
    have hSP : bandUnion S ⊆ P := by
      intro p hp
      have hp' : ∃ i : Fin K, p ∈ S i := by
        simpa only [bandUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] using hp
      obtain ⟨i, hpi⟩ := hp'
      exact hsub i (((mem_band_selection B kB S).mp hS i).1 hpi)
    exact hcnt (bandUnion S) hSP
  have hsieve := sieve_bands B kB q I hit m (N ^ (1 / 4 : ℝ)) X (sieveEpsilon m k)
    hm (Real.one_le_rpow hN (by norm_num)) hX (sieve_epsilon_nonneg _ _) hε
    hdis hprime (fun i => LambertDigits.Arithmetic.Model.ModelBonferroni.band_order_even k i.val hk)
    hq0 hqh hM hsum hcap hcntB
  have hV : (∏ i : Fin K, ∏ p ∈ B i, (1 - q p)) =
      ∏ p ∈ P, (1 - q p) := by
    rw [← hcover]
    symm
    exact Finset.prod_biUnion (fun i hi j hj hij => hdis hij)
  have havoid (n : Ω) :
      (∀ i : Fin K, ∀ p ∈ B i, ¬ hit n p) ↔ ∀ p ∈ P, ¬ hit n p := by
    constructor
    · intro h p hp
      rw [← hcover] at hp
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      exact h i p hpi
    · intro h i p hp
      exact h p (hsub i hp)
  rw [hV, Fintype.card_fin] at hsieve
  have hfinal := hsieve.trans (add_le_add le_rfl
    (additive_budget_le hN hlog m K hm (count_le_log_n_paper hN hz hlog k hupper)))
  convert hfinal using 1 <;> congr 4
  all_goals
    ext n
    simp only [Finset.mem_filter, havoid]

#print axioms sieve_window_variable_density

end LambertDigits.Resonance.ZeroBlocks
