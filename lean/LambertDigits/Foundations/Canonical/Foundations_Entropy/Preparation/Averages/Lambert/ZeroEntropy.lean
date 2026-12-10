import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Approx
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.RotationDither
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Lemma: zero entropy of summable Lambert series

For `β = ∑_{q ≥ 2} c_q/(B^q - 1)` with `∑ |c_q|/q < ∞`:

`lim_{R→∞} limsup_{N→∞} H_R(ν_N(β))/R = 0` and
`lim_{R→∞} limsup_{X→∞} H_R(μ_X^pref(β))/R = 0`.

Since `H_R ≥ 0`, these are equivalent to the explicit forms proved here:
for every `ε > 0`, eventually in `R`, eventually in `N` (resp. `X`), `H_R ≤ ε R`.

The proof follows the paper (rational truncation, Lemma, Fano) with the shifted
partition of Lemma replaced by the rotation dither of `RotationDither.lean`.
-/

open Finset Filter Topology Real

namespace LambertDigits.Averages

variable {B : ℕ} {c : ℕ → ℤ}

/-! ### Denominator of the truncation -/

/-- `Q_M = ∏_{2 ≤ q ≤ M} (B^q - 1)`; `Q_M β^{(≤M)} ∈ ℤ`. -/
def truncDen (B M : ℕ) : ℕ := ∏ q ∈ Icc 2 M, (B ^ q - 1)

/-- The rational comparison denominator used in Lemma is positive.
-/
theorem truncDen_pos (hB : 2 ≤ B) (M : ℕ) : 0 < truncDen B M := by
  unfold truncDen
  refine prod_pos fun q hq => ?_
  have hq2 : 2 ≤ q := (mem_Icc.1 hq).1
  have h1 : 2 ^ q ≤ B ^ q := Nat.pow_le_pow_left hB q
  have h2 : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The comparison orbit in Lemma has a common integral denominator.
-/
theorem truncDen_mul_lambertTrunc (hB : 2 ≤ B) (c : ℕ → ℤ) (M : ℕ) :
    ∃ z : ℤ, (truncDen B M : ℝ) * lambertTrunc B c M = z := by
  unfold lambertTrunc
  rw [mul_sum]
  refine Finset.sum_induction _ (fun y : ℝ => ∃ z : ℤ, y = z) ?_ ⟨0, by simp⟩ ?_
  · rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    exact ⟨z₁ + z₂, by push_cast; ring⟩
  · intro q hq
    show ∃ z : ℤ, (truncDen B M : ℝ) * lambertTerm B c q = z
    unfold lambertTerm
    split_ifs with h2
    · have hmem : q ∈ Icc 2 M := mem_Icc.2 ⟨h2, by rw [mem_range] at hq; omega⟩
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun q => B ^ q - 1) hmem
      have hBq : 1 ≤ B ^ q := Nat.one_le_pow _ _ (by omega)
      have hD : ((B : ℝ) ^ q - 1) ≠ 0 := (pow_sub_one_pos hB (by omega)).ne'
      have hcast : (truncDen B M : ℝ) = ((B : ℝ) ^ q - 1) * t := by
        unfold truncDen
        rw [ht]
        push_cast [Nat.cast_sub hBq]
        rfl
      refine ⟨c q * t, ?_⟩
      rw [hcast]
      push_cast
      field_simp
    · exact ⟨0, by simp⟩

/-! ### `δ(M) → 0` and coprime grid sizes -/

/-- The approximation budget in Lemmas tends to zero.
-/
theorem tendsto_lambertDelta (hc : Summable fun q : ℕ => |(c q : ℝ)| / q) :
    Tendsto (lambertDelta c) atTop (𝓝 0) := by
  have heq : ∀ M : ℕ, lambertDelta c M =
      4 * ∑' k : ℕ, |(c (k + (M + 1)) : ℝ)| / ((k + (M + 1) : ℕ) : ℝ) := by
    intro M
    unfold lambertDelta
    congr 1
    have hs : Summable (fun q : ℕ => if M < q then |(c q : ℝ)| / q else 0) := by
      refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hc
      · split_ifs
        · positivity
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · positivity
    rw [← hs.sum_add_tsum_nat_add (M + 1)]
    have hzero : ∑ q ∈ range (M + 1), (if M < q then |(c q : ℝ)| / q else 0) = 0 :=
      sum_eq_zero fun q hq => by
        rw [mem_range] at hq
        rw [if_neg (by omega)]
    rw [hzero, zero_add]
    refine tsum_congr fun k => ?_
    rw [if_pos (by omega)]
  have h := tendsto_sum_nat_add (fun q : ℕ => |(c q : ℝ)| / q)
  have h2 := (h.comp (tendsto_add_atTop_nat 1)).const_mul 4
  rw [mul_zero] at h2
  exact h2.congr' (Eventually.of_forall fun M => (heq M).symm)

/-- Arbitrarily fine coprime rotation grids for the proof of Lemma.
-/
theorem exists_coprime_ge (hB : 2 ≤ B) (r : ℝ) :
    ∃ K : ℕ, 0 < K ∧ Nat.Coprime B K ∧ r ≤ K := by
  refine ⟨B * ⌈r⌉₊ + 1, by omega,
    (Nat.coprime_mul_left_add_right B 1 _).2 (Nat.coprime_one_right B), ?_⟩
  have h1 : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have hB1 : (1 : ℝ) ≤ B := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have h2 : (⌈r⌉₊ : ℝ) ≤ B * ⌈r⌉₊ + 1 := by
    have h0 : (0 : ℝ) ≤ ⌈r⌉₊ := Nat.cast_nonneg _
    nlinarith
  push_cast
  linarith

/-! ### The empirical samples -/

/-- The uniform sample on `(N, 2N]` (the dyadic measure `ν_N`). -/
noncomputable def dyadicSample (N : ℝ) (hN : 1 ≤ N) : Sample ℕ :=
  Sample.ofWeights (dyadicSet N) (fun _ => 1) (fun _ _ => zero_le_one) (by
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_pos.2 (dyadicSet_nonempty hN))

/-- The harmonic sample on `[1, X]` (the logarithmic prefix measure `μ_X^pref`). -/
noncomputable def prefSample (X : ℕ) (hX : 1 ≤ X) : Sample ℕ :=
  Sample.ofWeights (Icc 1 X) (fun m => (1 : ℝ) / m) (fun _ _ => by positivity) (harm_pos hX)

/-- The dyadic word entropy of Lemma equals the entropy of its finite sample.
-/
theorem blockEntropy_dyadicFreq_eq (hB : 0 < B) (R : ℕ) (α N : ℝ) (hN : 1 ≤ N) :
    blockEntropy B R (dyadicFreq B R α N) =
      (dyadicSample N hN).H (fun m => wordCode B R ((B : ℝ) ^ m * α)) := by
  rw [Sample.H_eq_sum_of_mapsTo _ _ (range (B ^ R))
    (fun m _ => mem_range.2 (wordCode_lt hB R _))]
  unfold blockEntropy
  congr 1
  refine sum_congr rfl fun v _ => ?_
  congr 1
  unfold dyadicSample
  rw [Sample.ofWeights_law]
  unfold dyadicFreq
  simp only [sum_const, nsmul_eq_mul, mul_one]

/-- The logarithmic prefix entropy of Lemma equals its finite-sample entropy.
-/
theorem blockEntropy_prefFreq_eq (hB : 0 < B) (R : ℕ) (α : ℝ) (X : ℕ) (hX : 1 ≤ X) :
    blockEntropy B R (prefFreq B R α X) =
      (prefSample X hX).H (fun m => wordCode B R ((B : ℝ) ^ m * α)) := by
  rw [Sample.H_eq_sum_of_mapsTo _ _ (range (B ^ R))
    (fun m _ => mem_range.2 (wordCode_lt hB R _))]
  unfold blockEntropy
  congr 1
  refine sum_congr rfl fun v _ => ?_
  congr 1
  simp only [prefFreq, Sample.law, prefSample, Sample.ofWeights, sum_div]

/-! ### From the rotation-dither bound to `H_R ≤ ε R` -/

/-- Packaging: if the mismatch rate `2B(η + 1/K)` is at most `τ`, and `τ` and `R` are
chosen as below, the word entropy is at most `ε R`. -/
theorem blockEntropy_le_of_choices (hB : 2 ≤ B) (S : Sample ℕ) (α ρ : ℝ) {Q : ℕ} (hQ : 0 < Q)
    (hρ : ∃ z : ℤ, (Q : ℝ) * ρ = z) (R : ℕ) (η : ℝ)
    (hη : ∀ j < R, ∑ m ∈ S.s, S.w m *
      circDist ((B : ℝ) ^ (m + j) * α) ((B : ℝ) ^ (m + j) * ρ) ≤ η)
    {K : ℕ} (hK : 0 < K) (hcop : Nat.Coprime B K) {τ ε : ℝ}
    (hp : 2 * B * (η + 1 / K) ≤ τ) (hτ : τ ≤ 1 / 2) (hη0 : 0 ≤ η)
    (hτε : binEntropy τ + τ * Real.log B ≤ ε / 2 * Real.log 2)
    (hR : Real.log 2 + Real.log Q ≤ ε / 2 * Real.log 2 * R) :
    S.H (fun m => wordCode B R ((B : ℝ) ^ m * α)) ≤ ε * R := by
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hp0 : 0 ≤ 2 * B * (η + 1 / K) := by positivity
  have hmain := wordEntropy_le_of_meanApprox hB S α ρ hQ hρ R η hη hK hcop (hp.trans hτ)
  have h1 : binEntropy (2 * B * (η + 1 / K)) ≤ binEntropy τ := binEntropy_le_of_le hp0 hp hτ
  have h2 : 2 * B * (η + 1 / K) * Real.log B ≤ τ * Real.log B :=
    mul_le_mul_of_nonneg_right hp hlogB
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h3 : (R : ℝ) * (binEntropy (2 * B * (η + 1 / K)) + 2 * B * (η + 1 / K) * Real.log B) ≤
      R * (ε / 2 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hR0
  have h4 : S.H (fun m => wordCode B R ((B : ℝ) ^ m * α)) * Real.log 2 ≤ ε * R * Real.log 2 := by
    nlinarith
  exact le_of_mul_le_mul_right h4 hlog2

/-- Choice of `R₀` with `log 2 + log Q ≤ (ε/2) log 2 · R` for `R ≥ R₀`. -/
theorem exists_R_large (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, Real.log 2 + Real.log Q ≤ ε / 2 * Real.log 2 * R := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < ε / 2 * Real.log 2 := by positivity
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge ((Real.log 2 + Real.log Q) / (ε / 2 * Real.log 2))
  refine ⟨R₀, fun R hR => ?_⟩
  have hRR : (R₀ : ℝ) ≤ R := by exact_mod_cast hR
  have := (div_le_iff₀ hc).1 (hR₀.trans hRR)
  linarith

/-! ### Lemma, dyadic
-/

/-- **Lemma**, dyadic part.
-/
theorem lemma_5_2_dyadic (hB : 2 ≤ B) (hc : Summable fun q : ℕ => |(c q : ℝ)| / q) :
    ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R (lambert B c) N) ≤ ε * R := by
  intro ε hε
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨τ, hτ0, hτ1, hτ⟩ :=
    exists_small_binEntropy (Real.log B) (show 0 < ε / 2 * Real.log 2 by positivity)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((tendsto_lambertDelta hc).eventually_lt_const (show (0 : ℝ) < τ / (12 * B) by positivity))
  set M := max M₀ 2 with hMdef
  have hM2 : 2 ≤ M := le_max_right _ _
  have hδM : lambertDelta c M < τ / (12 * B) := hM₀ M (le_max_left _ _)
  have hδ0 := lambertDelta_nonneg c M
  obtain ⟨K, hK, hcop, hKbig⟩ := exists_coprime_ge hB (4 * B / τ)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hp : 2 * B * (3 * lambertDelta c M + 1 / K) ≤ τ := by
    have h1 : 2 * B * (3 * lambertDelta c M) ≤ τ / 2 := by
      have := mul_lt_mul_of_pos_left hδM (show (0 : ℝ) < 6 * B by positivity)
      have h12 : 6 * (B : ℝ) * (τ / (12 * B)) = τ / 2 := by field_simp; ring
      linarith
    have h2 : 2 * (B : ℝ) * (1 / K) ≤ τ / 2 := by
      have h4 : 4 * (B : ℝ) ≤ τ * K := by
        rw [div_le_iff₀ hτ0] at hKbig
        linarith
      have h5 : 2 * (B : ℝ) * (1 / K) = 2 * B / K := by ring
      rw [h5, div_le_iff₀ hKpos]
      linarith
    linarith
  obtain ⟨R₀, hR₀⟩ := exists_R_large (truncDen B M) hε
  filter_upwards [eventually_ge_atTop R₀] with R hR
  filter_upwards [eventually_ge_atTop ((R : ℝ) + 3)] with N hN
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    linarith
  rw [blockEntropy_dyadicFreq_eq (by omega) R _ N hN1]
  refine blockEntropy_le_of_choices hB (dyadicSample N hN1) (lambert B c) (lambertTrunc B c M)
    (truncDen_pos hB M) (truncDen_mul_lambertTrunc hB c M) R (3 * lambertDelta c M) ?_ hK hcop
    hp hτ1 (by linarith) hτ (hR₀ R hR)
  
  intro j hj
  set P := dyadicSet N with hP
  have hPne := dyadicSet_nonempty hN1
  have hPcard := dyadicSet_card_ge hN1
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast card_pos.2 hPne
  set d : ℕ → ℝ := fun n =>
    circDist ((B : ℝ) ^ n * lambert B c) ((B : ℝ) ^ n * lambertTrunc B c M) with hd
  have hw : ∀ m ∈ (dyadicSample N hN1).s, (dyadicSample N hN1).w m = 1 / P.card := by
    intro m _
    simp [dyadicSample, Sample.ofWeights, hP]
  have hs : (dyadicSample N hN1).s = P := rfl
  
  have hshift : ∑ m ∈ P, d (m + j) ≤ ∑ n ∈ Icc 1 (⌊2 * N⌋₊ + j), d n := by
    have hmap : ∑ n ∈ P.map (addRightEmbedding j), d n = ∑ m ∈ P, d (m + j) := by
      simp only [sum_map, addRightEmbedding_apply]
    rw [← hmap]
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => circDist_nonneg _ _)
    rw [Finset.mem_map] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    rw [addRightEmbedding_apply, mem_Icc]
    have h1 := one_le_of_mem_dyadicSet hm
    have h2 : m ≤ ⌊2 * N⌋₊ := by
      rw [hP] at hm
      unfold dyadicSet at hm
      exact (mem_Ioc.1 hm).2
    omega
  have hfloor : 1 ≤ ⌊2 * N⌋₊ := by
    apply Nat.le_floor
    norm_num
    linarith
  have hsumd : ∑ n ∈ Icc 1 (⌊2 * N⌋₊ + j), d n ≤ lambertDelta c M * (⌊2 * N⌋₊ + j : ℕ) :=
    sum_circDist_lambert_le hB hc hM2 (by omega)
  have hfl : ((⌊2 * N⌋₊ + j : ℕ) : ℝ) ≤ 2 * N + R := by
    push_cast
    have h1 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
    have h2 : (j : ℝ) ≤ R := by exact_mod_cast hj.le
    linarith
  have hratio : 2 * N + R ≤ 3 * P.card := by linarith
  calc ∑ m ∈ (dyadicSample N hN1).s, (dyadicSample N hN1).w m *
        circDist ((B : ℝ) ^ (m + j) * lambert B c) ((B : ℝ) ^ (m + j) * lambertTrunc B c M)
      = (1 / P.card) * ∑ m ∈ P, d (m + j) := by
        rw [hs, mul_sum]
        refine sum_congr rfl fun m hm => ?_
        exact congrArg (· * d (m + j)) (hw m (hs ▸ hm))
    _ ≤ (1 / P.card) * (lambertDelta c M * (2 * N + R)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ m ∈ P, d (m + j) ≤ ∑ n ∈ Icc 1 (⌊2 * N⌋₊ + j), d n := hshift
          _ ≤ lambertDelta c M * (⌊2 * N⌋₊ + j : ℕ) := hsumd
          _ ≤ lambertDelta c M * (2 * N + R) := mul_le_mul_of_nonneg_left hfl hδ0
    _ ≤ 3 * lambertDelta c M := by
        rw [one_div, inv_mul_le_iff₀ hPpos]
        nlinarith

/-! ### Lemma, logarithmic prefix
-/

/-- Shifted reciprocal weights telescope to a harmonic-sum difference in Lemma.
-/
theorem sum_inv_shift (j : ℕ) :
    ∀ X : ℕ, ∑ m ∈ Icc 1 X, (1 : ℝ) / ((m : ℝ) + j) = harm (X + j) - harm j
  | 0 => by
    rw [Finset.Icc_eq_empty (by norm_num), sum_empty, zero_add, sub_self]
  | X + 1 => by
    rw [sum_Icc_succ_top (by omega), sum_inv_shift j X,
      show X + 1 + j = (X + j) + 1 by ring, harm_succ]
    push_cast
    ring

/-- **Lemma**, logarithmic prefix part.
-/
theorem lemma_5_2_prefix (hB : 2 ≤ B) (hc : Summable fun q : ℕ => |(c q : ℝ)| / q) :
    ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      blockEntropy B R (prefFreq B R (lambert B c) X) ≤ ε * R := by
  intro ε hε
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨τ, hτ0, hτ1, hτ⟩ :=
    exists_small_binEntropy (Real.log B) (show 0 < ε / 2 * Real.log 2 by positivity)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((tendsto_lambertDelta hc).eventually_lt_const (show (0 : ℝ) < τ / (6 * B) by positivity))
  set M := max M₀ 2 with hMdef
  have hM2 : 2 ≤ M := le_max_right _ _
  have hδM : lambertDelta c M < τ / (6 * B) := hM₀ M (le_max_left _ _)
  have hδ0 := lambertDelta_nonneg c M
  set δ := lambertDelta c M with hδdef
  obtain ⟨K, hK, hcop, hKbig⟩ := exists_coprime_ge hB (6 * B / τ)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨R₀, hR₀⟩ := exists_R_large (truncDen B M) hε
  filter_upwards [eventually_ge_atTop R₀] with R hR
  
  have hharm : Tendsto harm atTop atTop := by
    refine tendsto_atTop_mono (fun X => log_succ_le_harm X) ?_
    exact Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [hharm.eventually_ge_atTop ((R : ℝ) * (δ + 1) * K + 1), eventually_ge_atTop 1]
    with X hXh hX1
  have hHpos : 0 < harm X := harm_pos hX1
  set η := δ + R * (δ + 1) / harm X with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hp : 2 * B * (η + 1 / K) ≤ τ := by
    have hsmall : (R : ℝ) * (δ + 1) / harm X ≤ 1 / K := by
      rw [div_le_div_iff₀ hHpos hKpos, one_mul]
      linarith
    have h1 : 2 * (B : ℝ) * δ ≤ τ / 3 := by
      have := mul_lt_mul_of_pos_left hδM (show (0 : ℝ) < 2 * B by positivity)
      have h6 : 2 * (B : ℝ) * (τ / (6 * B)) = τ / 3 := by field_simp; ring
      linarith
    have h2 : 2 * (B : ℝ) * (2 / K) ≤ 2 * τ / 3 := by
      have h4 : 6 * (B : ℝ) ≤ τ * K := by
        rw [div_le_iff₀ hτ0] at hKbig
        linarith
      rw [show 2 * (B : ℝ) * (2 / K) = 4 * B / K by ring, div_le_iff₀ hKpos]
      nlinarith
    have h3 : 2 * (B : ℝ) * (η + 1 / K) ≤ 2 * B * δ + 2 * B * (2 / K) := by
      have : η + 1 / K ≤ δ + 2 / K := by
        rw [hηdef]
        have : (2 : ℝ) / K = 1 / K + 1 / K := by ring
        linarith
      nlinarith
    linarith
  rw [blockEntropy_prefFreq_eq (by omega) R _ X hX1]
  refine blockEntropy_le_of_choices hB (prefSample X hX1) (lambert B c) (lambertTrunc B c M)
    (truncDen_pos hB M) (truncDen_mul_lambertTrunc hB c M) R η ?_ hK hcop
    hp hτ1 hη0 hτ (hR₀ R hR)
  
  intro j hj
  set d : ℕ → ℝ := fun n =>
    circDist ((B : ℝ) ^ n * lambert B c) ((B : ℝ) ^ n * lambertTrunc B c M) with hd
  have hd0 : ∀ n, 0 ≤ d n := fun n => circDist_nonneg _ _
  have hd12 : ∀ n, d n ≤ 1 / 2 := fun n => circDist_le_half _ _
  have hs : (prefSample X hX1).s = Icc 1 X := rfl
  have hw : ∀ m ∈ Icc 1 X, (prefSample X hX1).w m = (1 / (m : ℝ)) / harm X := fun _ _ => rfl
  
  have hA : ∑ m ∈ Icc 1 X, d (m + j) / ((m + j : ℕ) : ℝ) ≤ δ * (harm X + j) := by
    have h1 : ∑ m ∈ Icc 1 X, d (m + j) / ((m + j : ℕ) : ℝ) ≤
        ∑ n ∈ Icc 1 (X + j), d n / n := by
      have hmap : ∑ n ∈ (Icc 1 X).map (addRightEmbedding j), d n / n =
          ∑ m ∈ Icc 1 X, d (m + j) / ((m + j : ℕ) : ℝ) := by
        simp only [sum_map, addRightEmbedding_apply]
      rw [← hmap]
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => by
        have := hd0 n
        positivity)
      rw [Finset.mem_map] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      rw [addRightEmbedding_apply, mem_Icc]
      rw [mem_Icc] at hm
      omega
    have h2 := abel_prefix d hd0 δ
      (fun N hN => sum_circDist_lambert_le hB hc hM2 hN) (X + j)
    have h3 := harm_add_le X j
    have h4 : δ * harm (X + j) ≤ δ * (harm X + j) := mul_le_mul_of_nonneg_left h3 hδ0
    linarith
  have hBsum : ∑ m ∈ Icc 1 X, (1 / (m : ℝ) - 1 / ((m : ℝ) + j)) ≤ j := by
    rw [sum_sub_distrib, sum_inv_shift j X]
    have h1 : ∑ m ∈ Icc 1 X, (1 : ℝ) / m = harm X := rfl
    have h5 : harm X ≤ harm (X + j) :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
        (fun _ _ _ => by positivity)
    have h6 : harm j ≤ j := by
      have h7 := harm_add_le 0 j
      rw [zero_add, harm_zero, zero_add] at h7
      exact h7
    rw [h1]
    linarith
  have hC : ∑ m ∈ Icc 1 X, d (m + j) * (1 / (m : ℝ) - 1 / ((m : ℝ) + j)) ≤ j / 2 := by
    calc ∑ m ∈ Icc 1 X, d (m + j) * (1 / (m : ℝ) - 1 / ((m : ℝ) + j))
        ≤ ∑ m ∈ Icc 1 X, (1 / 2) * (1 / (m : ℝ) - 1 / ((m : ℝ) + j)) := by
          refine sum_le_sum fun m hm => ?_
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
          have hnn : 0 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + j) := by
            rw [sub_nonneg]
            exact one_div_le_one_div_of_le (by linarith) (by
              have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
              linarith)
          exact mul_le_mul_of_nonneg_right (hd12 _) hnn
      _ = (1 / 2) * ∑ m ∈ Icc 1 X, (1 / (m : ℝ) - 1 / ((m : ℝ) + j)) := by rw [mul_sum]
      _ ≤ j / 2 := by linarith
  have hsplit : ∑ m ∈ Icc 1 X, (1 / (m : ℝ)) * d (m + j) =
      ∑ m ∈ Icc 1 X, d (m + j) / ((m + j : ℕ) : ℝ) +
        ∑ m ∈ Icc 1 X, d (m + j) * (1 / (m : ℝ) - 1 / ((m : ℝ) + j)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
    have hm0 : (m : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < m).ne'
    have hmj : (m : ℝ) + j ≠ 0 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact (by linarith : (0 : ℝ) < m + j).ne'
    push_cast
    field_simp
    ring
  have hjR : (j : ℝ) ≤ R := by exact_mod_cast hj.le
  have htot : ∑ m ∈ Icc 1 X, (1 / (m : ℝ)) * d (m + j) ≤ δ * harm X + R * (δ + 1) := by
    rw [hsplit]
    have : δ * (j : ℝ) + j / 2 ≤ R * (δ + 1) := by nlinarith
    nlinarith
  calc ∑ m ∈ (prefSample X hX1).s, (prefSample X hX1).w m *
        circDist ((B : ℝ) ^ (m + j) * lambert B c) ((B : ℝ) ^ (m + j) * lambertTrunc B c M)
      = (∑ m ∈ Icc 1 X, (1 / (m : ℝ)) * d (m + j)) / harm X := by
        rw [hs, sum_div]
        refine sum_congr rfl fun m hm => ?_
        rw [hw m hm]
        simp only [hd]
        ring
    _ ≤ (δ * harm X + R * (δ + 1)) / harm X := div_le_div_of_nonneg_right htot hHpos.le
    _ = η := by
        rw [hηdef, add_div, mul_div_assoc, div_self hHpos.ne', mul_one]

end LambertDigits.Averages
