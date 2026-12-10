import LambertDigits.Sieve.SieveHelpersGeometry
import LambertDigits.Rates.MertensReciprocalExplicit

/-! A genuinely explicit fixed threshold for the finite relative sieve. -/
namespace LambertDigits.Rates.EffectiveSieve
noncomputable section
open Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.ModelBandExpansion LambertDigits.Arithmetic.Model.ModelBands LambertDigits.Arithmetic.Model.ModelBandError
open LambertDigits.Sieve.RelativeSieve
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- An explicit replacement for the choice-based Mertens band threshold. -/
def explicitSieveThreshold : ℝ := exp 400

theorem explicit_sieve_threshold_ge_two : 2≤explicitSieveThreshold := by
  unfold explicitSieveThreshold
  linarith [add_one_le_exp (400:ℝ)]

/-- Every actual prime subset in a squared band has reciprocal mass at most one. -/
theorem explicit_sieve_threshold_band (P : Finset ℕ) (x : ℝ) (hx : 0≤x)
    (hP : ∀p∈P,p.Prime ∧ max explicitSieveThreshold x<(p:ℝ) ∧ (p:ℝ)≤x^2) :
    (∑p∈P,(p:ℝ)⁻¹)≤1 := by
  let y := max explicitSieveThreshold x
  have hyS : explicitSieveThreshold≤y := le_max_left _ _
  have hy3 : 3≤y := by
    have he := add_one_le_exp (400:ℝ)
    change exp 400≤y at hyS
    linarith
  have hy0 : 0<y := by linarith
  have hxy : x≤y := le_max_right _ _
  have hxx : x^2≤y^2 := pow_le_pow_left₀ hx hxy 2
  have hsub : P⊆(⌊y^2⌋₊).primesLE.filter (fun p:ℕ=>y<(p:ℝ)) := by
    intro p hp
    obtain ⟨hpp,hlo,hhi⟩ := hP p hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (sq_nonneg y)).mpr
      (hhi.trans hxx),hpp⟩,hlo⟩
  have hsum : (∑p∈P,(p:ℝ)⁻¹)≤primeWindow y (y^2) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>inv_nonneg.mpr (Nat.cast_nonneg p))
  have hm := primeWindow_explicit_bound hy3 (by nlinarith : y≤y^2)
  have hlog : 400≤log y := by
    have hh := log_le_log (exp_pos (400:ℝ)) hyS
    simpa only [explicitSieveThreshold,log_exp] using hh
  have hlog0 : 0<log y := by linarith
  have herr : 92/log y≤1/4 := (div_le_iff₀ hlog0).mpr (by linarith)
  have hbound := (abs_le.mp (hm.trans herr)).2
  rw [log_pow] at hbound
  norm_num only [Nat.cast_ofNat] at hbound
  rw [log_mul (by norm_num : (2:ℝ)≠0) hlog0.ne'] at hbound
  linarith [LambertDigits.Rates.erdos_log_two_upper]

/-- (Q1), the genuine finite relative sieve with the
explicit squared-band cutoff exp 400. -/
theorem relative_sieve_explicit (N z : ℝ) (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N)
    (hz : 1 ≤ z) (k : ℕ) (hk : Even k) (T P : Finset ℕ)
    (hT : 0 < T.card) (hkT : 2 * T.card ≤ k)
    (hε : sieveEpsilon T.card k ≤ 1)
    (hupper : z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹))
    (hP : ∀ p ∈ P, p.Prime ∧ max (2 * (T.card : ℝ)) explicitSieveThreshold < (p : ℝ) ∧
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
            explicit_sieve_threshold_ge_two.trans_lt ((le_max_right _ _).trans_lt (hP p hp).2.1)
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
    have hband := explicit_sieve_threshold_band (B i) (bound z (i.val + 1))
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

end
end LambertDigits.Rates.EffectiveSieve
