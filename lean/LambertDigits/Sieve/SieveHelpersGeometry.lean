import LambertDigits.Sieve.SieveHelpersComposition
import LambertDigits.Arithmetic.Model.ModelBandGeometry
import LambertDigits.Sieve.ProgressionComparison

/-! # Actual prime windows, modulus budget and relative sieve -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Sieve.RelativeSieve
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.ModelBandExpansion
open LambertDigits.Arithmetic.Model.ModelBands
open LambertDigits.Arithmetic.Model.ModelBandError
set_option backward.isDefEq.respectTransparency false

/-- A single fixed Mertens band threshold that has already been established. -/
def sieveThreshold : ℝ := Classical.choose LambertDigits.Arithmetic.Model.mertens_partial_prime_band_threshold

theorem sieve_threshold_ge_two : 2 ≤ sieveThreshold :=
  (Classical.choose_spec LambertDigits.Arithmetic.Model.mertens_partial_prime_band_threshold).1

theorem sieve_threshold_band (P : Finset ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hP : ∀ p ∈ P, p.Prime ∧ max sieveThreshold x < (p : ℝ) ∧ (p : ℝ) ≤ x ^ 2) :
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 1 :=
  (Classical.choose_spec LambertDigits.Arithmetic.Model.mertens_partial_prime_band_threshold).2 P x hx hP

def sieveEpsilon (m k : ℕ) : ℝ :=
  4 * Real.exp (2 * (m : ℝ)) * (Real.exp 1 * m / k) ^ k

theorem sieve_epsilon_nonneg (m k : ℕ) : 0 ≤ sieveEpsilon m k := by
  unfold sieveEpsilon
  positivity

/-- Transporting products before specializing the finite index instances. -/
theorem band_union_prod {J A : Type*} [Fintype J]
    (S : J → Finset A) (q : A → ℝ)
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j))) :
    (∏ p ∈ bandUnion S, q p) = ∏ i, ∏ p ∈ S i, q p := by
  apply Finset.prod_biUnion
  intro i hi j hj hij
  exact hdis hij

/-- A finite union of bands does not exceed the geometric budget. -/
theorem band_selection_modulus_budget (P : Finset ℕ) {N z : ℝ}
    (hN : 1 ≤ N) (hz : 1 ≤ z) (k K : ℕ)
    (hupper : z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹))
    (S : Fin K → Finset ℕ)
    (hS : S ∈ bandSelection (fun i : Fin K => band P z i.val)
      (fun i : Fin K => k + 2 * i.val)) :
    ((∏ p ∈ bandUnion S, p : ℕ) : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
  classical
  have hdis : Pairwise (fun i j : Fin K => Disjoint (band P z i.val) (band P z j.val)) := by
    intro i j hij
    exact bands_disjoint P hz (fun h => hij (Fin.ext h))
  have hsub (i : Fin K) : S i ⊆ band P z i.val :=
    ((mem_band_selection _ _ _).mp hS i).1
  have hcard (i : Fin K) : (S i).card ≤ k + 2 * i.val :=
    ((mem_band_selection _ _ _).mp hS i).2
  have hlocal (i : Fin K) : (∏ p ∈ S i, (p : ℝ)) ≤ bound z i.val ^ (k + 2 * i.val) := by
    have hg : 1 ≤ bound z i.val :=
      Real.one_le_rpow hz (pow_nonneg (by norm_num) _)
    calc
      _ ≤ ∏ _p ∈ S i, bound z i.val :=
        Finset.prod_le_prod₀ (fun p hp => Nat.cast_nonneg p)
          (fun p hp => (Finset.mem_filter.mp (hsub i hp)).2.2)
      _ = bound z i.val ^ (S i).card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ hg (hcard i)
  have hprod : (∏ p ∈ bandUnion S, (p : ℝ)) =
      ∏ i : Fin K, ∏ p ∈ S i, (p : ℝ) := by
    exact band_union_prod S (fun p : ℕ => (p : ℝ))
      (fun i j hij => (hdis hij).mono (hsub i) (hsub j))
  rw [Nat.cast_prod, hprod]
  calc
    _ ≤ ∏ i : Fin K, bound z i.val ^ (k + 2 * i.val) :=
      Finset.prod_le_prod₀ (fun i hi => Finset.prod_nonneg (fun p hp => Nat.cast_nonneg p))
        (fun i hi => hlocal i)
    _ = ∏ i ∈ Finset.range K, bound z i ^ (k + 2 * i) :=
      Fin.prod_univ_eq_prod_range (fun i : ℕ => bound z i ^ (k + 2 * i)) K
    _ ≤ _ := modulus_budget_paper hN hz k K hupper

/-- The additive band budget has exactly the printed logarithmic majorant. -/
theorem additive_budget_le {N : ℝ} (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N)
    (m K : ℕ) (hm : 1 ≤ m) (hK : (K : ℝ) ≤ Real.log N) :
    ((K : ℝ) + 1) * N ^ (1 / 4 : ℝ) *
      (1 + Real.log (N ^ (1 / 4 : ℝ))) ^ (m - 1) ≤
      N ^ (1 / 4 : ℝ) * (Real.log N) ^ (m + 1) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  rw [Real.log_rpow hN0]
  have hb0 : 0 ≤ 1 + (1 / 4 : ℝ) * Real.log N := by linarith
  have hb : 1 + (1 / 4 : ℝ) * Real.log N ≤ Real.log N := by linarith
  have hpow := pow_le_pow_left₀ hb0 hb (m - 1)
  have hquad : (K : ℝ) + 1 ≤ (Real.log N) ^ 2 := by
    nlinarith [sq_nonneg (Real.log N - 1)]
  calc
    _ = N ^ (1 / 4 : ℝ) *
        (((K : ℝ) + 1) * (1 + (1 / 4 : ℝ) * Real.log N) ^ (m - 1)) := by ring
    _ ≤ N ^ (1 / 4 : ℝ) * ((Real.log N) ^ 2 * (Real.log N) ^ (m - 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hquad hpow (pow_nonneg hb0 _) (sq_nonneg _))
        (Real.rpow_nonneg hN0.le _)
    _ = _ := by rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]

/-- Lemma in the natural shift form needed for small atoms.
The modulus is arbitrary, and the bound is uniform in its initial class.
The main term uses the real length N/Q and does not require a nonempty
progression.
-/
theorem sieve_relative (N z : ℝ) (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N)
    (hz : 1 ≤ z) (k : ℕ) (hk : Even k) (T P : Finset ℕ)
    (hT : 0 < T.card) (hkT : 2 * T.card ≤ k)
    (hε : sieveEpsilon T.card k ≤ 1)
    (hupper : z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹))
    (hP : ∀ p ∈ P, p.Prime ∧ max (2 * (T.card : ℝ)) sieveThreshold < (p : ℝ) ∧
      (p : ℝ) ≤ z)
    (Q : ℕ) (hQ : 0 < Q) (hPQ : ∀ p ∈ P, p.Coprime Q)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (s : Fin Q) :
    |(((probe N Q s).filter (fun n => ∀ p ∈ P, ¬ LambertDigits.Sieve.primeHits T n p)).card : ℝ) -
      (N / Q) * ∏ p ∈ P, (1 - (T.card : ℝ) / p)| ≤
        (sieveEpsilon T.card k / 2) * (N / Q) *
          (∏ p ∈ P, (1 - (T.card : ℝ) / p)) +
            N ^ (1 / 4 : ℝ) * (Real.log N) ^ (T.card + 1) := by
  classical
  let K : ℕ := count z
  let B : Fin K → Finset ℕ := fun i => band P z i.val
  let kB : Fin K → ℕ := fun i => k + 2 * i.val
  let q : ℕ → ℝ := fun p => (T.card : ℝ) / p
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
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
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hqh : ∀ i : Fin K, ∀ p ∈ B i, q p ≤ 1 / 2 := by
    intro i p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime i p hp).pos
    have hbig := (le_max_left _ _).trans_lt (hP p (hsub i hp)).2.1
    exact (div_le_iff₀ hp0).mpr (by linarith)
  have hM : ∀ i : Fin K, (∑ p ∈ B i, q p) ≤ (T.card : ℝ) := by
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
    dsimp [q]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hband (Nat.cast_nonneg T.card)
  have hkpos : 0 < k := by omega
  have hsum : (∑ i : Fin K, Real.exp (2 * (T.card : ℝ)) * (T.card : ℝ) ^ kB i /
      ((kB i).factorial : ℝ)) ≤ sieveEpsilon T.card k / 3 := by
    change (∑ i : Fin K, bandError T.card k i.val) ≤ _
    rw [Fin.sum_univ_eq_sum_range]
    apply (band_error_sum_le hkpos hkT (Finset.range K)).trans
    exact le_of_eq (by unfold sieveEpsilon; ring)
  have hcap : ∀ S ∈ bandSelection B kB,
      ((∏ p ∈ bandUnion S, p : ℕ) : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    intro S hS
    exact band_selection_modulus_budget P hN hz k K hupper S hS
  have hcnt : ∀ S ∈ bandSelection B kB,
      |(∑ n ∈ probe N Q s, allHits (bandUnion S) (LambertDigits.Sieve.primeHits T n)) -
        (N / Q) * ∏ p ∈ bandUnion S, q p| ≤
          (T.card : ℝ) ^ (bandUnion S).card := by
    intro S hS
    have hSP : bandUnion S ⊆ P := by
      intro p hp
      have hp' : ∃ i : Fin K, p ∈ S i := by
        simpa only [bandUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] using hp
      obtain ⟨i, hpi⟩ := hp'
      exact hsub i (((mem_band_selection B kB S).mp hS i).1 hpi)
    exact LambertDigits.Sieve.all_hits_sum_error N hN0.le Q hQ T (bandUnion S)
      (fun p hp => (hP p (hSP hp)).1) (fun p hp => hPQ p (hSP hp))
      (fun p hp => hdiam p (hSP hp)) s
  have hsieve := sieve_bands B kB q (probe N Q s) (LambertDigits.Sieve.primeHits T)
    T.card (N ^ (1 / 4 : ℝ)) (N / Q) (sieveEpsilon T.card k)
    hT (Real.one_le_rpow hN (by norm_num)) (div_nonneg hN0.le hQ0.le)
    (sieve_epsilon_nonneg _ _) hε hdis hprime
    (fun i => LambertDigits.Arithmetic.Model.ModelBonferroni.band_order_even k i.val hk)
    hq0 hqh hM hsum hcap hcnt
  have hV : (∏ i : Fin K, ∏ p ∈ B i, (1 - q p)) =
      ∏ p ∈ P, (1 - (T.card : ℝ) / p) := by
    rw [← hcover]
    symm
    exact Finset.prod_biUnion (fun i hi j hj hij => hdis hij)
  have havoid (n : ℕ) :
      (∀ i : Fin K, ∀ p ∈ B i, ¬ LambertDigits.Sieve.primeHits T n p) ↔
        ∀ p ∈ P, ¬ LambertDigits.Sieve.primeHits T n p := by
    constructor
    · intro h p hp
      rw [← hcover] at hp
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      exact h i p hpi
    · intro h i p hp
      exact h p (hsub i hp)
  rw [hV, Fintype.card_fin] at hsieve
  have hfinal := hsieve.trans (add_le_add le_rfl
    (additive_budget_le hN hlog T.card K hT
      (count_le_log_n_paper hN hz hlog k hupper)))
  convert hfinal using 1 <;> congr 4
  all_goals
    ext n
    simp only [Finset.mem_filter, havoid]

#print axioms sieve_relative

end LambertDigits.Sieve.RelativeSieve
