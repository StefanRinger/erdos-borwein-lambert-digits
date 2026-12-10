import LambertDigits.Thin.RankinAnalysis
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Rankin's estimate and equation (9.8)

The prime-factor bound is used as an actual arithmetic hypothesis.
The finite Euler-product estimate comes from Mathlib's proved Euler
product for `Nat.factoredNumbers`.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

private def natNegRpowHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by
    simpa only [Nat.cast_mul] using
      Real.mul_rpow (show 0 ≤ (m : ℝ) by positivity)
        (show 0 ≤ (n : ℝ) by positivity)

/-- The finite Euler-product step in Rankin's argument. -/
theorem rankin_finite_product {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t)
    (A P : Finset ℕ) (hA : ∀ n ∈ A, n ∈ Nat.factoredNumbers P)
    (ht : ∀ n ∈ A, (n : ℝ) ≤ t) :
    (A.card : ℝ) ≤ t ^ s * ∏ p ∈ P with p.Prime,
      (1 - (p : ℝ) ^ (-s))⁻¹ := by
  let f := natNegRpowHom s
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ (-s)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have heuler := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hf P
  let lift : {n // n ∈ A} → Nat.factoredNumbers P :=
    fun n => ⟨n.1, hA n.1 n.2⟩
  have hlift : Function.Injective lift := by
    intro n m h
    apply Subtype.ext
    exact congrArg (fun z : Nat.factoredNumbers P => (z : ℕ)) h
  have hsum : (∑ n ∈ A, (n : ℝ) ^ (-s)) ≤
      ∏ p ∈ P with p.Prime, (1 - (p : ℝ) ^ (-s))⁻¹ := by
    have h := sum_le_hasSum (A.attach.map ⟨lift, hlift⟩)
      (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) (-s)) heuler.2
    rw [Finset.sum_map] at h
    change (∑ n ∈ A.attach, ((n : ℕ) : ℝ) ^ (-s)) ≤
      ∏ p ∈ P with p.Prime, (1 - (p : ℝ) ^ (-s))⁻¹ at h
    rw [Finset.sum_attach A (fun n : ℕ => (n : ℝ) ^ (-s))] at h
    exact h
  have hterm : ∀ n ∈ A, (1 : ℝ) ≤ t ^ s * (n : ℝ) ^ (-s) := by
    intro n hn
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (hA n hn).1
    rw [Real.rpow_neg hnpos.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hnpos s)).2
      (Real.rpow_le_rpow hnpos.le (ht n hn) hs.le)
  calc
    (A.card : ℝ) = ∑ n ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ A, t ^ s * (n : ℝ) ^ (-s) := Finset.sum_le_sum hterm
    _ = t ^ s * ∑ n ∈ A, (n : ℝ) ^ (-s) := by rw [Finset.mul_sum]
    _ ≤ t ^ s * ∏ p ∈ P with p.Prime, (1 - (p : ℝ) ^ (-s))⁻¹ :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg ht0 _)

/-- Rankin's literal bound for an arbitrary finite set of positive
`y`-smooth numbers up to `t`. In particular, it holds for their full set. -/
theorem rankin_bound {s t y : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ht : 1 ≤ t) (hy : 1 ≤ y) (A : Finset ℕ)
    (hpos : ∀ n ∈ A, 0 < n) (hAt : ∀ n ∈ A, (n : ℝ) ≤ t)
    (hprime : ∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y) :
    (A.card : ℝ) ≤ t ^ s *
      Real.exp ((1 + y ^ (1 - s) / (1 - s)) / (1 - (2 : ℝ) ^ (-s))) := by
  let P := Icc 1 ⌊y⌋₊
  have hfact : ∀ n ∈ A, n ∈ Nat.factoredNumbers P := by
    intro n hn
    apply Nat.mem_factoredNumbers_iff_forall_le.mpr
    refine ⟨(hpos n hn).ne', fun p _ hp hpn => ?_⟩
    exact Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor (hprime n hn p hp hpn)⟩
  have hPy : ∀ p ∈ P, p.Prime → (p : ℝ) ≤ y := by
    intro p hp _
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hp).2).trans
      (Nat.floor_le (zero_le_one.trans hy))
  exact (rankin_finite_product hs (zero_le_one.trans ht) A P hfact hAt).trans
    (mul_le_mul_of_nonneg_left (rankin_product_le_exp hs hs1 hy P hPy)
      (Real.rpow_nonneg (zero_le_one.trans ht) _))

/-- The finitely many exceptions to the prime-factor bound are counted
additively; they do not disappear from the statement. -/
theorem supportCount_le_rankin_with_exceptions {s t y : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (ht : 1 ≤ t) (hy : 1 ≤ y)
    (S : Set ℕ) (A : ℕ)
    (hprime : ∀ n : ℕ, n ∈ S → A ≤ n → (n : ℝ) ≤ t →
      ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y) :
    (supportCount S t : ℝ) ≤ (A : ℝ) + t ^ s *
      Real.exp ((1 + y ^ (1 - s) / (1 - s)) / (1 - (2 : ℝ) ^ (-s))) := by
  let F := (Icc 1 ⌊t⌋₊).filter (· ∈ S)
  let G := F.filter (fun n => A ≤ n)
  have hsub : F ⊆ range A ∪ G := by
    intro n hn
    by_cases ha : A ≤ n
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, ha⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (lt_of_not_ge ha))
  have hcard : (supportCount S t : ℝ) ≤ (A : ℝ) + (G.card : ℝ) := by
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le (range A) G)
    simp only [Finset.card_range] at hh
    change (F.card : ℝ) ≤ (A : ℝ) + (G.card : ℝ)
    exact_mod_cast hh
  have hpos : ∀ n ∈ G, 0 < n := by
    intro n hn
    have hnF := (Finset.mem_filter.mp hn).1
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hnF).1).1
  have hGt : ∀ n ∈ G, (n : ℝ) ≤ t := by
    intro n hn
    have hnF := (Finset.mem_filter.mp hn).1
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hnF).1).2).trans
      (Nat.floor_le (zero_le_one.trans ht))
  have hGp : ∀ n ∈ G, ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y := by
    intro n hn p hp hpn
    obtain ⟨hnF, hAn⟩ := Finset.mem_filter.mp hn
    exact hprime n (Finset.mem_filter.mp hnF).2 hAn (hGt n hn) p hp hpn
  exact hcard.trans (add_le_add (le_refl (A : ℝ))
    (rankin_bound hs hs1 ht hy G hpos hGt hGp))

/-- Equation (9.8) from the prime-factor bound of Corollary.
The threshold is fixed, and the counting bound then holds for all real `t ≥ 1`.
-/
theorem thin_count_of_eventually_prime_bound (B : ℕ) (hB : 2 ≤ B)
    (S : Set ℕ)
    (hbound : ∃ A : ℕ, ∀ a : ℕ, a ∈ S → A ≤ a →
      ∀ p : ℕ, p.Prime → p ∣ a →
        (p : ℝ) ≤ 65 * Real.logb (B : ℝ) (a : ℝ)) :
    HasSparseSupport S := by
  obtain ⟨A, hA⟩ := hbound
  have hB1 : 1 < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos hB1
  let k : ℝ := 65 / Real.log (B : ℝ)
  have hk : 0 < k := div_pos (by norm_num) hlogB
  have hy_eq (t : ℝ) : 65 * Real.logb (B : ℝ) t = k * Real.log t := by
    dsimp [Real.logb, k]
    ring
  obtain ⟨C₀, hC₀, hCe⟩ := rankin_logarithmic_eventually k hk
  have hylarge : ∀ᶠ t : ℝ in atTop, 1 ≤ k * Real.log t := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 / k)] with t ht
    have hh := mul_le_mul_of_nonneg_left ht hk.le
    simpa only [mul_one_div_cancel hk.ne'] using hh
  have hevent : ∀ᶠ t : ℝ in atTop,
      1 ≤ t ∧ (supportCount S t : ℝ) ≤ (A : ℝ) + C₀ * t ^ ((1 : ℝ) / 10) := by
    filter_upwards [hCe, hylarge, eventually_ge_atTop (1 : ℝ)] with t hct hyt ht
    refine ⟨ht, ?_⟩
    have hpr : ∀ n : ℕ, n ∈ S → A ≤ n → (n : ℝ) ≤ t →
        ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ k * Real.log t := by
      intro n hn hAn hnt p hp hpn
      have hn0 : 0 < (n : ℝ) := by
        by_contra hn0
        have hnzero : n = 0 := by exact_mod_cast (le_antisymm (not_lt.mp hn0) (Nat.cast_nonneg n))
        subst n
        have hp2 := hA 0 hn hAn 2 Nat.prime_two (dvd_zero 2)
        simp only [Nat.cast_zero, Real.logb_zero, mul_zero, Nat.cast_ofNat] at hp2
        norm_num at hp2
      calc
        (p : ℝ) ≤ 65 * Real.logb (B : ℝ) (n : ℝ) := hA n hn hAn p hp hpn
        _ ≤ 65 * Real.logb (B : ℝ) t :=
          mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le hB1 hn0 hnt) (by norm_num)
        _ = k * Real.log t := hy_eq t
    have hrc := supportCount_le_rankin_with_exceptions (s := (1 : ℝ) / 20)
      (by norm_num) (by norm_num) ht hyt S A hpr
    exact hrc.trans (add_le_add le_rfl (by simpa only [neg_div] using hct))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hevent
  let C : ℝ := (A : ℝ) + C₀ + max T 1 + 1
  have hC : 0 < C := by
    dsimp [C]
    have hAT : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
    have hTm : 1 ≤ max T 1 := le_max_right _ _
    linarith
  refine ⟨C, hC, fun t ht => ?_⟩
  have hp : 1 ≤ t ^ ((1 : ℝ) / 10) := Real.one_le_rpow ht (by norm_num)
  have hp0 : 0 ≤ t ^ ((1 : ℝ) / 10) := zero_le_one.trans hp
  have hAC : (A : ℝ) + C₀ ≤ C := by
    dsimp [C]
    have hTm : 1 ≤ max T 1 := le_max_right _ _
    linarith
  by_cases htT : T ≤ t
  · calc
      (supportCount S t : ℝ) ≤ (A : ℝ) + C₀ * t ^ ((1 : ℝ) / 10) := (hT t htT).2
      _ ≤ ((A : ℝ) + C₀) * t ^ ((1 : ℝ) / 10) := by
        have := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg A)
        nlinarith
      _ ≤ C * t ^ ((1 : ℝ) / 10) := mul_le_mul_of_nonneg_right hAC hp0
  · have htC : t ≤ C := by
      have htT' : t < T := lt_of_not_ge htT
      have hTm : T ≤ max T 1 := le_max_left _ _
      have hAT : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
      dsimp [C]
      linarith
    exact (supportCount_le (zero_le_one.trans ht)).trans
      (htC.trans (by nlinarith [mul_le_mul_of_nonneg_left hp hC.le]))

end LambertDigits.Thin
