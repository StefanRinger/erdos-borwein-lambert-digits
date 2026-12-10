import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.Digits
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Binary
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin

/-! # Rotation dither: word entropy of a point close in mean to a rational

This replaces the shifted-partition argument of Lemma of the paper.  Instead of
shifting the partition we shift the *point* by a grid rotation `σ = k/K` with
`gcd(K, B) = 1`:

* rotating costs at most one bit: `code_R(x)` takes at most two values once
  `code_R(x + σ)` is known (`wordCode_eq_cand`);
* coordinate `j` of `x + σ` sees the shift `B^j σ (mod 1)`, which runs through the whole
  grid `{0, 1/K, …, (K-1)/K}` as `k` does, so the fraction of grid shifts producing a
  digit mismatch between two points at circle distance `d` is at most `2B(d + 1/K)`
  (`card_shift_ne_le`);
* the rational comparison point has at most `Q` orbit points, and the coordinatewise
  mismatches are handled by the Fano-type bound and Jensen.

Main result (`wordEntropy_le_of_meanApprox`), stated in nats:
`H(code_R(B^m α)) log 2 ≤ log 2 + log Q + R (h(p*) + p* log B)` with
`p* = 2B(η + 1/K)`, whenever the weighted mean of `d_𝕋(B^{m+j} α, B^{m+j} ρ)` is at most
`η` for every `j < R` and `Q ρ ∈ ℤ`.
-/

open Finset Real

namespace LambertDigits.Averages

/-! ### Counting grid points -/

/-- At most `L + 1` natural numbers lie in a half-open real interval of length `L`. -/
theorem card_le_of_subset_Ico_real (s : Finset ℕ) (a L : ℝ) (hL : 0 ≤ L)
    (h : ∀ u ∈ s, a ≤ u ∧ (u : ℝ) < a + L) : (s.card : ℝ) ≤ L + 1 := by
  have hsub : s ⊆ Ico ⌈a⌉₊ ⌈a + L⌉₊ := by
    intro u hu
    obtain ⟨h1, h2⟩ := h u hu
    rw [mem_Ico]
    exact ⟨Nat.ceil_le.2 h1, Nat.lt_ceil.2 h2⟩
  have hcard : s.card ≤ ⌈a + L⌉₊ - ⌈a⌉₊ := (card_le_card hsub).trans (Nat.card_Ico _ _).le
  have hceil : ⌈a + L⌉₊ ≤ ⌈a⌉₊ + ⌈L⌉₊ := Nat.ceil_add_le a L
  have hL1 : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  have h3 : s.card ≤ ⌈L⌉₊ := by omega
  have h4 : (s.card : ℝ) ≤ ⌈L⌉₊ := by exact_mod_cast h3
  linarith

/-- Among the grid shifts `u/K`, at most `2B(Ke + 1)` change the first digit of
`x + u/K` when `e ≥ 0` is added. -/
theorem card_digit_ne_le {B K : ℕ} (hB : 2 ≤ B) (hK : 0 < K) (x e : ℝ) (he : 0 ≤ e) :
    ((((range K).filter fun u : ℕ =>
        digit B (x + (u : ℝ) / K) ≠ digit B (x + (u : ℝ) / K + e)).card : ℕ) : ℝ) ≤
      2 * B * (K * e + 1) := by
  set S := (range K).filter fun u : ℕ =>
    digit B (x + (u : ℝ) / K) ≠ digit B (x + (u : ℝ) / K + e) with hSdef
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := by linarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hcardK : (S.card : ℝ) ≤ K := by
    have : S.card ≤ K := (card_filter_le _ _).trans (card_range K).le
    exact_mod_cast this
  by_cases hbig : 1 < (B : ℝ) * e
  · have hKe : (K : ℝ) ≤ K * ((B : ℝ) * e) := by nlinarith
    nlinarith
  push Not at hbig
  set z₀ : ℤ := ⌊(B : ℝ) * x⌋ with hz₀
  set I : Finset ℤ := Icc (z₀ + 1) (z₀ + (B : ℤ) + 1) with hI
  set T : ℤ → Finset ℕ := fun i => (range K).filter fun u : ℕ =>
    (i : ℝ) - B * e ≤ B * (x + (u : ℝ) / K) ∧ B * (x + (u : ℝ) / K) < i with hT
  have hcover : S ⊆ I.biUnion T := by
    intro u hu
    obtain ⟨huK, hne⟩ := mem_filter.1 hu
    have hlt := floor_lt_of_digit_ne (by omega : 0 < B) he hne
    have hu' : (u : ℝ) < K := by exact_mod_cast mem_range.1 huK
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    have hfrac0 : 0 ≤ (u : ℝ) / K := div_nonneg hu0 hKpos.le
    have hfrac1 : (u : ℝ) / K < 1 := (div_lt_one hKpos).2 hu'
    set i : ℤ := ⌊(B : ℝ) * (x + (u : ℝ) / K + e)⌋ with hi
    rw [mem_biUnion]
    refine ⟨i, ?_, ?_⟩
    · rw [hI, mem_Icc]
      constructor
      · have hmono : z₀ ≤ ⌊(B : ℝ) * (x + (u : ℝ) / K)⌋ :=
          Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hBpos.le)
        omega
      · have hile : (i : ℝ) ≤ B * (x + u / K + e) := Int.floor_le _
        have hz : (B : ℝ) * x < z₀ + 1 := Int.lt_floor_add_one _
        have hBu : (B : ℝ) * ((u : ℝ) / K) < B := by nlinarith
        have hlt2 : (i : ℝ) < z₀ + B + 2 := by nlinarith
        have hlt3 : i < z₀ + (B : ℤ) + 2 := by exact_mod_cast hlt2
        omega
    · refine mem_filter.2 ⟨huK, ?_, ?_⟩
      · have hile : (i : ℝ) ≤ B * (x + u / K + e) := Int.floor_le _
        nlinarith
      · have h1 : ⌊(B : ℝ) * (x + (u : ℝ) / K)⌋ + 1 ≤ i := hlt
        have h2 : (B : ℝ) * (x + u / K) < ⌊(B : ℝ) * (x + (u : ℝ) / K)⌋ + 1 :=
          Int.lt_floor_add_one _
        have h3 : ((⌊(B : ℝ) * (x + (u : ℝ) / K)⌋ + 1 : ℤ) : ℝ) ≤ i := by exact_mod_cast h1
        push_cast at h3
        linarith
  have hTcard : ∀ i ∈ I, ((T i).card : ℝ) ≤ K * e + 1 := by
    intro i _
    refine card_le_of_subset_Ico_real (T i) ((K : ℝ) * ((i : ℝ) - B * e - B * x) / B)
      (K * e) (by positivity) fun u hu => ?_
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hu
    have hu : (u : ℝ) = K * ((u : ℝ) / K) := by field_simp
    set v := (u : ℝ) / K with hv
    constructor
    · rw [hu, div_le_iff₀ hBpos]
      nlinarith
    · rw [hu]
      have hrw : (K : ℝ) * ((i : ℝ) - B * e - B * x) / B + K * e =
          K * (((i : ℝ) - B * x) / B) := by
        field_simp
        ring
      rw [hrw]
      apply mul_lt_mul_of_pos_left _ hKpos
      rw [lt_div_iff₀ hBpos]
      linarith
  have hIcard : I.card = B + 1 := by
    rw [hI, Int.card_Icc]
    omega
  calc (S.card : ℝ) ≤ ((I.biUnion T).card : ℝ) := by exact_mod_cast card_le_card hcover
    _ ≤ ∑ i ∈ I, ((T i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ I, ((K : ℝ) * e + 1) := sum_le_sum hTcard
    _ = ((B : ℝ) + 1) * (K * e + 1) := by
        rw [sum_const, hIcard, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 2 * B * (K * e + 1) := by
        have : (0 : ℝ) ≤ K * e := mul_nonneg hKpos.le he
        nlinarith

/-- Reduction of `B^j k / K` to the grid point `((B^j k) mod K)/K`. -/
theorem digit_add_grid (B K j k : ℕ) (hK : 0 < K) (y : ℝ) :
    digit B (y + (B : ℝ) ^ j * k / K) = digit B (y + ((B ^ j * k % K : ℕ) : ℝ) / K) := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have hm : ((B ^ j * k : ℕ) : ℝ) =
      K * ((B ^ j * k / K : ℕ) : ℝ) + ((B ^ j * k % K : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (B ^ j * k) K).symm
  have hrw : y + (B : ℝ) ^ j * k / K =
      (y + ((B ^ j * k % K : ℕ) : ℝ) / K) + (((B ^ j * k / K : ℕ) : ℤ) : ℝ) := by
    push_cast at hm
    rw [Int.cast_natCast, hm]
    field_simp
    ring
  rw [hrw, digit_add_intCast]

/-- Grid rotations: among `k < K` (with `gcd(B, K) = 1`), at most `2B(K d_𝕋(a,b) + 1)`
produce different first digits of `a + B^j k/K` and `b + B^j k/K`. -/
theorem card_shift_ne_le {B K : ℕ} (hB : 2 ≤ B) (hK : 0 < K) (hcop : Nat.Coprime B K)
    (j : ℕ) (a b : ℝ) :
    ((((range K).filter fun k : ℕ =>
        digit B (a + (B : ℝ) ^ j * k / K) ≠ digit B (b + (B : ℝ) ^ j * k / K)).card : ℕ) : ℝ) ≤
      2 * B * (K * circDist a b + 1) := by
  
  set e₀ : ℝ := a - b - (round (a - b) : ℝ) with he₀
  have hcd : circDist a b = |e₀| := rfl
  have hb : ∀ u : ℕ, digit B (b + (u : ℝ) / K) = digit B (a + (u : ℝ) / K - e₀) := by
    intro u
    have hrw : a + (u : ℝ) / K - e₀ = (b + (u : ℝ) / K) + ((round (a - b) : ℤ) : ℝ) := by
      rw [he₀]
      ring
    rw [hrw, digit_add_intCast]
  have hu_count : ((((range K).filter fun u : ℕ =>
      digit B (a + (u : ℝ) / K) ≠ digit B (b + (u : ℝ) / K)).card : ℕ) : ℝ) ≤
        2 * B * (K * circDist a b + 1) := by
    rcases le_or_gt 0 e₀ with hpos | hneg
    · have h := card_digit_ne_le hB hK (a - e₀) e₀ hpos
      rw [hcd, abs_of_nonneg hpos]
      have hset : ((range K).filter fun u : ℕ =>
            digit B (a + (u : ℝ) / K) ≠ digit B (b + (u : ℝ) / K)) =
          (range K).filter fun u : ℕ =>
            digit B (a - e₀ + (u : ℝ) / K) ≠ digit B (a - e₀ + (u : ℝ) / K + e₀) := by
        refine filter_congr fun u _ => ?_
        rw [hb u]
        have h1 : a - e₀ + (u : ℝ) / K + e₀ = a + (u : ℝ) / K := by ring
        have h2 : a - e₀ + (u : ℝ) / K = a + (u : ℝ) / K - e₀ := by ring
        rw [h1, h2, ne_comm]
      rw [hset]
      exact h
    · have h := card_digit_ne_le hB hK a (-e₀) (by linarith)
      rw [hcd, abs_of_neg hneg]
      have hset : ((range K).filter fun u : ℕ =>
            digit B (a + (u : ℝ) / K) ≠ digit B (b + (u : ℝ) / K)) =
          (range K).filter fun u : ℕ =>
            digit B (a + (u : ℝ) / K) ≠ digit B (a + (u : ℝ) / K + -e₀) := by
        refine filter_congr fun u _ => ?_
        rw [hb u, sub_eq_add_neg]
      rw [hset]
      exact h
  
  refine le_trans ?_ hu_count
  have hle : ((range K).filter fun k : ℕ =>
        digit B (a + (B : ℝ) ^ j * k / K) ≠ digit B (b + (B : ℝ) ^ j * k / K)).card ≤
      ((range K).filter fun u : ℕ =>
        digit B (a + (u : ℝ) / K) ≠ digit B (b + (u : ℝ) / K)).card := by
    refine card_le_card_of_injOn (fun k => B ^ j * k % K) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, mem_filter] at hk ⊢
      refine ⟨mem_range.2 (Nat.mod_lt _ hK), ?_⟩
      rw [← digit_add_grid B K j k hK a, ← digit_add_grid B K j k hK b]
      exact hk.2
    · intro k₁ hk₁ k₂ hk₂ heq
      have hk₁' := mem_range.1 (mem_filter.1 (Finset.mem_coe.1 hk₁)).1
      have hk₂' := mem_range.1 (mem_filter.1 (Finset.mem_coe.1 hk₂)).1
      have hmod : B ^ j * k₁ ≡ B ^ j * k₂ [MOD K] := heq
      have hcop' : Nat.gcd K (B ^ j) = 1 := (Nat.Coprime.pow_left j hcop).symm
      have := Nat.ModEq.cancel_left_of_coprime hcop' hmod
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hk₁', Nat.mod_eq_of_lt hk₂'] at this
  exact_mod_cast hle

/-! ### Rotation costs one bit -/

/-- Knowing `code_R(x + σ)`, the code `code_R(x)` is one of two explicit values. -/
theorem wordCode_eq_cand {B : ℕ} (hB : 0 < B) (R : ℕ) (x σ : ℝ) :
    ∃ β ∈ ({0, 1} : Finset ℤ), wordCode B R x =
      ((⌊(wordCode B R (x + σ) : ℝ) - (B : ℝ) ^ R * Int.fract σ⌋ + β) %
        ((B ^ R : ℕ) : ℤ)).toNat := by
  have hBR : (0 : ℝ) < (B : ℝ) ^ R := pow_pos (by exact_mod_cast hB) R
  obtain ⟨z, hz⟩ := Int.fract_add x σ
  set c := wordCode B R (x + σ) with hc
  set t : ℝ := (c : ℝ) - (B : ℝ) ^ R * Int.fract σ with ht
  have hv_nn : 0 ≤ (B : ℝ) ^ R * Int.fract (x + σ) := mul_nonneg hBR.le (Int.fract_nonneg _)
  have hc_le : (c : ℝ) ≤ (B : ℝ) ^ R * Int.fract (x + σ) := Nat.floor_le hv_nn
  have hc_lt : (B : ℝ) ^ R * Int.fract (x + σ) < c + 1 := Nat.lt_floor_add_one _
  set θ : ℝ := (B : ℝ) ^ R * Int.fract (x + σ) - c with hθ
  have hFu : (B : ℝ) ^ R * Int.fract x = (t + θ) - (((B ^ R : ℕ) * z : ℤ) : ℝ) := by
    have hfx : Int.fract x = Int.fract (x + σ) - Int.fract σ - z := by linarith
    rw [hfx, ht, hθ]
    push_cast
    ring
  have hu_nn : 0 ≤ (B : ℝ) ^ R * Int.fract x := mul_nonneg hBR.le (Int.fract_nonneg _)
  have hwc : (wordCode B R x : ℤ) = ⌊t + θ⌋ - (B ^ R : ℕ) * z := by
    unfold wordCode
    rw [Int.natCast_floor_eq_floor hu_nn, hFu, Int.floor_sub_intCast]
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hb_lo : ⌊t⌋ ≤ ⌊t + θ⌋ := Int.floor_mono (by linarith)
  have hb_hi : ⌊t + θ⌋ ≤ ⌊t⌋ + 1 := by
    have h2 : ⌊t + θ⌋ < ⌊t⌋ + 2 := by
      rw [Int.floor_lt]
      push_cast
      have := Int.lt_floor_add_one t
      linarith
    omega
  refine ⟨⌊t + θ⌋ - ⌊t⌋, ?_, ?_⟩
  · simp only [mem_insert, mem_singleton]
    omega
  · have hlt : (wordCode B R x : ℤ) < (B ^ R : ℕ) := by exact_mod_cast wordCode_lt hB R x
    have hge : (0 : ℤ) ≤ wordCode B R x := Int.natCast_nonneg _
    have hmod : (wordCode B R x : ℤ) = (⌊t⌋ + (⌊t + θ⌋ - ⌊t⌋)) % ((B ^ R : ℕ) : ℤ) := by
      calc (wordCode B R x : ℤ) = (wordCode B R x : ℤ) % ((B ^ R : ℕ) : ℤ) :=
            (Int.emod_eq_of_lt hge hlt).symm
        _ = (⌊t + θ⌋ - (B ^ R : ℕ) * z) % ((B ^ R : ℕ) : ℤ) := by rw [hwc]
        _ = ⌊t + θ⌋ % ((B ^ R : ℕ) : ℤ) := by
            rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
        _ = (⌊t⌋ + (⌊t + θ⌋ - ⌊t⌋)) % ((B ^ R : ℕ) : ℤ) := by
            congr 1
            ring
    have hX : 0 ≤ (⌊t⌋ + (⌊t + θ⌋ - ⌊t⌋)) % ((B ^ R : ℕ) : ℤ) := hmod ▸ hge
    have h' : (((⌊t⌋ + (⌊t + θ⌋ - ⌊t⌋)) % ((B ^ R : ℕ) : ℤ)).toNat : ℤ) =
        (wordCode B R x : ℤ) := by
      rw [Int.toNat_of_nonneg hX, hmod]
    exact_mod_cast h'.symm

/-! ### Digits of a rational orbit -/

/-- Modular error digits reconstruct the original digit in the proof of Lemma.
-/
theorem digit_recon {B d₁ d₂ : ℕ} (h₁ : d₁ < B) (h₂ : d₂ ≤ B) :
    (d₂ + (d₁ + B - d₂) % B) % B = d₁ := by
  rw [Nat.add_mod_mod, show d₂ + (d₁ + B - d₂) = d₁ + B by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt h₁]

/-- The modular error digit vanishes exactly on agreement, as used in Lemma.
-/
theorem errDigit_eq_zero_iff {B d₁ d₂ : ℕ} (h₁ : d₁ < B) (h₂ : d₂ < B) :
    (d₁ + B - d₂) % B = 0 ↔ d₁ = d₂ := by
  constructor
  · intro h
    have h' := digit_recon h₁ h₂.le
    rw [h, add_zero, Nat.mod_eq_of_lt h₂] at h'
    exact h'.symm
  · rintro rfl
    rw [Nat.add_sub_cancel_left, Nat.mod_self]

/-- If `Q ρ ∈ ℤ`, the rotated digits of `B^m ρ` are those of one of the `Q` grid points. -/
theorem digits_rational_eq {B Q : ℕ} (hQ : 0 < Q) {ρ : ℝ} (hρ : ∃ z : ℤ, (Q : ℝ) * ρ = z)
    (σ : ℝ) (m : ℕ) :
    ∃ r < Q, ∀ j : ℕ, digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * ρ + σ)) =
      digit B ((B : ℝ) ^ j * ((r : ℝ) / Q + σ)) := by
  obtain ⟨z, hz⟩ := hρ
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQz : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  set n : ℤ := (B : ℤ) ^ m * z % (Q : ℤ) with hn
  have hn0 : 0 ≤ n := Int.emod_nonneg _ hQz
  have hnQ : n < Q := Int.emod_lt_of_pos _ (by exact_mod_cast hQ)
  refine ⟨n.toNat, by omega, fun j => ?_⟩
  have hBρ : (B : ℝ) ^ m * ρ = (((B : ℤ) ^ m * z : ℤ) : ℝ) / Q := by
    push_cast
    rw [← hz]
    field_simp
  have hfr : Int.fract ((B : ℝ) ^ m * ρ) = (n : ℝ) / Q := by
    rw [hBρ, Int.fract_div_intCast_eq_div_intCast_mod]
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn0
  have hint : (B : ℝ) ^ j * ((B : ℝ) ^ m * ρ + σ) =
      (B : ℝ) ^ j * (Int.fract ((B : ℝ) ^ m * ρ) + σ) +
        (((B : ℤ) ^ j * ⌊(B : ℝ) ^ m * ρ⌋ : ℤ) : ℝ) := by
    rw [← Int.self_sub_floor ((B : ℝ) ^ m * ρ)]
    push_cast
    ring
  rw [hint, digit_add_intCast, hfr, hcast]

/-! ### The grid rotation with few mismatches -/

/-- A grid rotation attains the mean mismatch bound needed for Lemma.
-/
theorem exists_good_shift {B : ℕ} (hB : 2 ≤ B) (S : Sample ℕ) (α ρ : ℝ) (R : ℕ) (η : ℝ)
    (hη : ∀ j < R, ∑ m ∈ S.s, S.w m *
      circDist ((B : ℝ) ^ (m + j) * α) ((B : ℝ) ^ (m + j) * ρ) ≤ η)
    {K : ℕ} (hK : 0 < K) (hcop : Nat.Coprime B K) :
    ∃ k ∈ range K, ∑ j ∈ range R, ∑ m ∈ S.s, S.w m *
      (if digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * α + (k : ℝ) / K)) ≠
          digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * ρ + (k : ℝ) / K)) then (1 : ℝ) else 0) ≤
        R * (2 * B * (η + 1 / K)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hBr : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hpt : ∀ (m j k : ℕ) (y : ℝ), (B : ℝ) ^ j * ((B : ℝ) ^ m * y + (k : ℝ) / K) =
      (B : ℝ) ^ (m + j) * y + (B : ℝ) ^ j * k / K := by
    intro m j k y
    rw [pow_add]
    ring
  set d : ℕ → ℕ → ℝ := fun j m =>
    circDist ((B : ℝ) ^ (m + j) * α) ((B : ℝ) ^ (m + j) * ρ) with hd
  have hcount : ∀ j m, ((((range K).filter fun k : ℕ =>
      digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * α + (k : ℝ) / K)) ≠
        digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * ρ + (k : ℝ) / K))).card : ℕ) : ℝ) ≤
      2 * B * (K * d j m + 1) := by
    intro j m
    simp only [hpt]
    exact card_shift_ne_le hB hK hcop j _ _
  have htotal : ∑ k ∈ range K, (∑ j ∈ range R, ∑ m ∈ S.s, S.w m *
      (if digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * α + (k : ℝ) / K)) ≠
          digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * ρ + (k : ℝ) / K)) then (1 : ℝ) else 0)) ≤
      ∑ _k ∈ range K, R * (2 * B * (η + 1 / K)) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    calc _ = ∑ j ∈ range R, ∑ m ∈ S.s, S.w m *
            ((((range K).filter fun k : ℕ =>
              digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * α + (k : ℝ) / K)) ≠
                digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * ρ + (k : ℝ) / K))).card : ℕ) : ℝ) := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun m _ => ?_
          rw [← mul_sum, sum_boole]
      _ ≤ ∑ j ∈ range R, ∑ m ∈ S.s, S.w m * (2 * B * (K * d j m + 1)) :=
          sum_le_sum fun j _ => sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_left (hcount j m) (S.w_nonneg m hm)
      _ = ∑ j ∈ range R, (2 * B * K * (∑ m ∈ S.s, S.w m * d j m) +
            2 * B * (∑ m ∈ S.s, S.w m)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun m _ => by ring
      _ ≤ ∑ _j ∈ range R, (2 * B * K * η + 2 * B) := by
          refine sum_le_sum fun j hj => ?_
          rw [S.sum_w, mul_one]
          have h1 : ∑ m ∈ S.s, S.w m * d j m ≤ η := hη j (mem_range.1 hj)
          have h2 : (0 : ℝ) ≤ 2 * B * K := by positivity
          nlinarith
      _ = K * (R * (2 * B * (η + 1 / K))) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨k, hk, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hK.ne') htotal
  exact ⟨k, hk, hle⟩

/-! ### Main estimate -/

/-- **Rotation-dither word-entropy bound** (nats). -/
theorem wordEntropy_le_of_meanApprox {B : ℕ} (hB : 2 ≤ B) (S : Sample ℕ) (α ρ : ℝ) {Q : ℕ}
    (hQ : 0 < Q) (hρ : ∃ z : ℤ, (Q : ℝ) * ρ = z) (R : ℕ) (η : ℝ)
    (hη : ∀ j < R, ∑ m ∈ S.s, S.w m *
      circDist ((B : ℝ) ^ (m + j) * α) ((B : ℝ) ^ (m + j) * ρ) ≤ η)
    {K : ℕ} (hK : 0 < K) (hcop : Nat.Coprime B K)
    (hsmall : 2 * B * (η + 1 / K) ≤ 1 / 2) :
    S.H (fun m => wordCode B R ((B : ℝ) ^ m * α)) * Real.log 2 ≤
      Real.log 2 + Real.log Q +
        R * (binEntropy (2 * B * (η + 1 / K)) + 2 * B * (η + 1 / K) * Real.log B) := by
  have hB0 : 0 < B := by omega
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  set pstar : ℝ := 2 * B * (η + 1 / K) with hpstar
  obtain ⟨k, -, hk⟩ := exists_good_shift hB S α ρ R η hη hK hcop
  set σ : ℝ := (k : ℝ) / K with hσ
  set X : ℕ → ℕ := fun m => wordCode B R ((B : ℝ) ^ m * α) with hX
  set X' : ℕ → ℕ := fun m => wordCode B R ((B : ℝ) ^ m * α + σ) with hX'
  set Dα : ℕ → Fin R → ℕ := fun m j =>
    digit B ((B : ℝ) ^ (j : ℕ) * ((B : ℝ) ^ m * α + σ)) with hDα
  set Dρ : ℕ → Fin R → ℕ := fun m j =>
    digit B ((B : ℝ) ^ (j : ℕ) * ((B : ℝ) ^ m * ρ + σ)) with hDρ
  set E : ℕ → Fin R → ℕ := fun m j => (Dα m j + B - Dρ m j) % B with hE
  
  have ha : S.H X ≤ S.H (fun m => (X m, X' m)) := by
    refine S.H_le_of_determined X _ fun i _ j _ h => ?_
    simp only [Prod.mk.injEq] at h
    exact h.1
  
  set cand : ℕ → ℤ → ℕ := fun c β =>
    ((⌊(c : ℝ) - (B : ℝ) ^ R * Int.fract σ⌋ + β) % ((B ^ R : ℕ) : ℤ)).toNat with hcand
  have hfib1 : ∀ c, ((S.s.image fun m => (X m, X' m)).filter fun p => p.2 = c).card ≤ 2 := by
    intro c
    have hsub : ((S.s.image fun m => (X m, X' m)).filter fun p => p.2 = c) ⊆
        ({(cand c 0, c), (cand c 1, c)} : Finset (ℕ × ℕ)) := ?_
    · exact (card_le_card hsub).trans card_le_two
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨m, _, rfl⟩ := mem_image.1 hp1
    simp only at hp2
    obtain ⟨β, hβ, hXm⟩ := wordCode_eq_cand hB0 R ((B : ℝ) ^ m * α) σ
    simp only [mem_insert, mem_singleton] at hβ ⊢
    rcases hβ with rfl | rfl
    · left
      rw [Prod.mk.injEq]
      exact ⟨by rw [← hp2]; exact hXm, hp2⟩
    · right
      rw [Prod.mk.injEq]
      exact ⟨by rw [← hp2]; exact hXm, hp2⟩
  have hb : S.H (fun m => (X m, X' m)) * Real.log 2 ≤ S.H X' * Real.log 2 + Real.log 2 := by
    have h := S.H_pair_le X X' 2 hfib1
    push_cast at h
    exact h
  
  have hc : S.H X' ≤ S.H Dα := by
    refine S.H_le_of_determined X' Dα fun i _ j _ h => ?_
    exact wordCode_eq_of_digit_eq B R _ _ fun l hl => congrFun h ⟨l, hl⟩
  
  have hrecon : ∀ m (l : Fin R), Dα m l = (Dρ m l + E m l) % B := fun m l =>
    (digit_recon (digit_lt hB0 _) (digit_lt hB0 _).le).symm
  have hd : S.H Dα ≤ S.H (fun m => (Dρ m, E m)) := by
    refine S.H_le_of_determined Dα _ fun i _ j _ h => ?_
    simp only [Prod.mk.injEq] at h
    funext l
    rw [hrecon j l, hrecon i l, h.1, h.2]
  
  set g : ℕ → Fin R → ℕ := fun r j => digit B ((B : ℝ) ^ (j : ℕ) * ((r : ℝ) / Q + σ)) with hg
  have hDρmem : ∀ m, Dρ m ∈ (range Q).image g := by
    intro m
    obtain ⟨r, hr, hdig⟩ := digits_rational_eq (B := B) hQ hρ σ m
    exact mem_image.2 ⟨r, mem_range.2 hr, funext fun j => (hdig j).symm⟩
  have hfib2 : ∀ e, ((S.s.image fun m => (Dρ m, E m)).filter fun p => p.2 = e).card ≤ Q := by
    intro e
    have hsub : ((S.s.image fun m => (Dρ m, E m)).filter fun p => p.2 = e) ⊆
        ((range Q).image g) ×ˢ {e} := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨m, _, rfl⟩ := mem_image.1 hp1
      simp only at hp2
      rw [mem_product, mem_singleton]
      exact ⟨hDρmem m, hp2⟩
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_singleton, mul_one]
    exact card_image_le.trans (card_range Q).le
  have he : S.H (fun m => (Dρ m, E m)) * Real.log 2 ≤ S.H E * Real.log 2 + Real.log Q :=
    S.H_pair_le Dρ E Q hfib2
  
  have hf : S.H E * Real.log 2 ≤ ∑ j : Fin R, S.H (fun m => E m j) * Real.log 2 :=
    S.H_pi_le_sum E
  
  set p : Fin R → ℝ := fun j => ∑ m ∈ S.s with ¬E m j = 0, S.w m with hp
  have hg' : ∀ j : Fin R, S.H (fun m => E m j) * Real.log 2 ≤
      binEntropy (p j) + p j * Real.log B := fun j =>
    S.H_le_binEntropy (fun m => E m j) hB0 (fun m _ => Nat.mod_lt _ hB0)
  
  have hpj : ∀ j : Fin R, p j = ∑ m ∈ S.s, S.w m *
      (if digit B ((B : ℝ) ^ (j : ℕ) * ((B : ℝ) ^ m * α + (k : ℝ) / K)) ≠
          digit B ((B : ℝ) ^ (j : ℕ) * ((B : ℝ) ^ m * ρ + (k : ℝ) / K)) then (1 : ℝ) else 0) := by
    intro j
    simp only [hp]
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    have hiff : ¬E m j = 0 ↔
        digit B ((B : ℝ) ^ (j : ℕ) * ((B : ℝ) ^ m * α + (k : ℝ) / K)) ≠
          digit B ((B : ℝ) ^ (j : ℕ) * ((B : ℝ) ^ m * ρ + (k : ℝ) / K)) := by
      show ¬(Dα m j + B - Dρ m j) % B = 0 ↔ Dα m j ≠ Dρ m j
      rw [errDigit_eq_zero_iff (digit_lt hB0 _) (digit_lt hB0 _)]
    by_cases h : digit B ((B : ℝ) ^ (j : ℕ) * ((B : ℝ) ^ m * α + (k : ℝ) / K)) ≠
        digit B ((B : ℝ) ^ (j : ℕ) * ((B : ℝ) ^ m * ρ + (k : ℝ) / K))
    · rw [if_pos (hiff.2 h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero]
  have hpsum : ∑ j : Fin R, p j ≤ R * pstar := by
    have h1 : ∑ j : Fin R, p j = ∑ j ∈ range R, ∑ m ∈ S.s, S.w m *
        (if digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * α + (k : ℝ) / K)) ≠
            digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * ρ + (k : ℝ) / K)) then (1 : ℝ) else 0) := by
      rw [sum_congr rfl (fun j _ => hpj j)]
      exact Fin.sum_univ_eq_sum_range (fun j => ∑ m ∈ S.s, S.w m *
        (if digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * α + (k : ℝ) / K)) ≠
            digit B ((B : ℝ) ^ j * ((B : ℝ) ^ m * ρ + (k : ℝ) / K)) then (1 : ℝ) else 0)) R
    rw [h1]
    exact hk
  have hp01 : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    refine ⟨sum_nonneg fun m hm => S.w_nonneg m (mem_filter.1 hm).1, ?_⟩
    rw [← S.sum_w]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m hm _ => S.w_nonneg m hm
  
  have hJ : ∑ j : Fin R, (binEntropy (p j) + p j * Real.log B) ≤
      R * (binEntropy pstar + pstar * Real.log B) := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      simp
    · have hR' : (0 : ℝ) < R := by exact_mod_cast hR
      rw [sum_add_distrib, ← sum_mul]
      have hmean0 : 0 ≤ (∑ j, p j) / R := div_nonneg (sum_nonneg fun j _ => (hp01 j).1) hR'.le
      have hmean : (∑ j, p j) / R ≤ pstar := by
        rw [div_le_iff₀ hR']
        linarith
      have h1 := sum_binEntropy_le hR p hp01
      have h2 := binEntropy_le_of_le hmean0 hmean hsmall
      have h3 : (∑ j, p j) * Real.log B ≤ R * pstar * Real.log B :=
        mul_le_mul_of_nonneg_right hpsum hlogB
      nlinarith
  
  have hsumg : ∑ j : Fin R, S.H (fun m => E m j) * Real.log 2 ≤
      ∑ j : Fin R, (binEntropy (p j) + p j * Real.log B) := sum_le_sum fun j _ => hg' j
  have ha' := mul_le_mul_of_nonneg_right ha hlog2.le
  have hc' := mul_le_mul_of_nonneg_right hc hlog2.le
  have hd' := mul_le_mul_of_nonneg_right hd hlog2.le
  linarith

end LambertDigits.Averages
