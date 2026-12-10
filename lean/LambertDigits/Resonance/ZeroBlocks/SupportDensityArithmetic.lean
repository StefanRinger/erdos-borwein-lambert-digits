import LambertDigits.Resonance.ZeroBlocks.CoefficientsFoundations
import LambertDigits.Resonance.ZeroBlocks.SupportDensityLimit
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

/-!
# Periodic arithmetic approximations to the actual support

Paper: `lem:zero:support`.  A periodic approximation tests finitely many
capped prime valuations.  The only disagreements with the literal support
are high powers of small primes and squares of larger primes.  Their
positive-prefix counts use exact floor counts, so there is no additive
one-per-prime error.

The three elementary capped-valuation proofs use no sieve-model hypothesis.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

set_option backward.isDefEq.respectTransparency false

/-- The prime-power cutoff exceeds `w²`. -/
def supportExponent (w p : ℕ) : ℕ := Nat.log p (w ^ 2) + 1

def supportModulus (w : ℕ) : ℕ := ∏ p ∈ w.primesLE, p ^ supportExponent w p

/-- The residue-zero class is treated by capped divisibility, not by
`Nat.factorization 0`, which is zero by convention. -/
def cappedValuation (p e n : ℕ) : ℕ :=
  ((Icc 1 (e - 1)).filter (fun v => p ^ v ∣ n)).card

@[simp] theorem cappedValuation_zero (p e : ℕ) : cappedValuation p e 0 = e - 1 := by
  simp [cappedValuation]

theorem cappedValuation_eq_min {p e n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    cappedValuation p e n = min (n.factorization p) (e - 1) := by
  have hset : (Icc 1 (e - 1)).filter (fun v => p ^ v ∣ n) =
      Icc 1 (min (n.factorization p) (e - 1)) := by
    ext v
    simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hn, le_min_iff]
    tauto
  simp only [cappedValuation, hset, Nat.card_Icc]
  omega

theorem cappedValuation_eq_factorization {p e n : ℕ}
    (hp : Nat.Prime p) (hn : n ≠ 0) (he : 0 < e) (hno : ¬p ^ e ∣ n) :
    cappedValuation p e n = n.factorization p := by
  have hlt : n.factorization p < e :=
    lt_of_not_ge (fun h => hno ((hp.pow_dvd_iff_le_factorization hn).mpr h))
  rw [cappedValuation_eq_min hp hn, min_eq_left (by omega)]

theorem cappedValuation_eq_of_modEq {p e Q m n : ℕ}
    (hQ : p ^ e ∣ Q) (hmod : Nat.ModEq Q m n) :
    cappedValuation p e m = cappedValuation p e n := by
  unfold cappedValuation
  congr 1
  apply filter_congr
  intro v hv
  have hve : v ≤ e := (mem_Icc.mp hv).2.trans (Nat.sub_le e 1)
  exact hmod.dvd_iff ((pow_dvd_pow p hve).trans hQ)

theorem supportExponent_pos (w p : ℕ) : 0 < supportExponent w p := by
  unfold supportExponent
  omega

theorem supportExponent_power_gt (w : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    w ^ 2 < p ^ supportExponent w p := by
  exact Nat.lt_pow_succ_log_self hp.one_lt (w ^ 2)

/-- On the paper's range w≥2 this is exactly the least allowed exponent. -/
theorem supportExponent_le_iff {w p e : ℕ} (hw : 0 < w) (hp : Nat.Prime p) :
    supportExponent w p ≤ e ↔ w ^ 2 < p ^ e := by
  simpa only [supportExponent, Nat.add_one_le_iff] using
    (Nat.log_lt_iff_lt_pow hp.one_lt (pow_ne_zero 2 (Nat.ne_of_gt hw)) :
      Nat.log p (w ^ 2) < e ↔ w ^ 2 < p ^ e)

theorem supportModulus_pos (w : ℕ) : 0 < supportModulus w := by
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem supportExponent_power_dvd {w p : ℕ} (hp : p ∈ w.primesLE) :
    p ^ supportExponent w p ∣ supportModulus w :=
  dvd_prod_of_mem (fun p => p ^ supportExponent w p) hp

/-- The finite local test, defined for every residue including zero. -/
def truncatedSupport {a : ℕ} (d : MStarData a) (w n : ℕ) : Prop :=
  ∀ p ∈ w.primesLE, d.localFactor p (cappedValuation p (supportExponent w p) n) ≠ 0

def truncatedSupportDensity {a : ℕ} (d : MStarData a) (w : ℕ) : ℝ :=
  predicateResidueDensity (truncatedSupport d w) (supportModulus w)

def truncatedSupportProportion {a : ℕ} (d : MStarData a) (w N : ℕ) : ℝ :=
  predicateProportion (truncatedSupport d w) N

theorem truncatedSupport_modEq {a w m n : ℕ} (d : MStarData a)
    (hmod : Nat.ModEq (supportModulus w) m n) :
    truncatedSupport d w m ↔ truncatedSupport d w n := by
  unfold truncatedSupport
  have he : ∀ p ∈ w.primesLE,
      cappedValuation p (supportExponent w p) m =
        cappedValuation p (supportExponent w p) n := by
    intro p hp
    exact cappedValuation_eq_of_modEq (supportExponent_power_dvd hp) hmod
  constructor
  · intro h p hp
    rw [← he p hp]
    exact h p hp
  · intro h p hp
    rw [he p hp]
    exact h p hp

theorem truncatedSupport_periodic {a : ℕ} (d : MStarData a) (w n : ℕ) :
    truncatedSupport d w (n + supportModulus w) ↔ truncatedSupport d w n := by
  apply truncatedSupport_modEq
  simp [Nat.ModEq]

theorem truncatedSupportProportion_tendsto {a : ℕ} (d : MStarData a) (w : ℕ) :
    Tendsto (truncatedSupportProportion d w) atTop (𝓝 (truncatedSupportDensity d w)) :=
  predicateProportion_tendsto_of_periodic (truncatedSupport d w)
    (supportModulus_pos w) (truncatedSupport_periodic d w)

/-- For a sufficiently large cutoff, support and periodic support agree
outside the explicitly named divisibility exceptions. -/
theorem support_iff_truncatedSupport {a : ℕ} (d : MStarData a)
    {w n : ℕ} (hn : 0 < n) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (hsmall : ∀ p ∈ w.primesLE, ¬p ^ supportExponent w p ∣ n)
    (hlarge : ∀ p : ℕ, Nat.Prime p → w < p → ¬p ^ 2 ∣ n) :
    d.coeff n ≠ 0 ↔ truncatedSupport d w n := by
  rw [d.coeff_ne_zero_iff]
  constructor
  · intro h p hp
    rw [cappedValuation_eq_factorization (Nat.prime_of_mem_primesLE hp)
      (Nat.ne_of_gt hn) (supportExponent_pos w p) (hsmall p hp)]
    exact h p (Nat.prime_of_mem_primesLE hp)
  · intro h p hp
    by_cases hpw : p ≤ w
    · have hp' : p ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hpw, hp⟩
      have hv := cappedValuation_eq_factorization hp (Nat.ne_of_gt hn)
        (supportExponent_pos w p) (hsmall p hp')
      simpa only [hv] using h p hp'
    · have hnotS : p ∉ d.S₀ := fun hmem => hpw (hS p hmem)
      have hv : n.factorization p < 2 := by
        apply lt_of_not_ge
        intro hge
        exact hlarge p hp (lt_of_not_ge hpw)
          ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mpr hge)
      have hv01 : n.factorization p = 0 ∨ n.factorization p = 1 := by omega
      rcases hv01 with hv0 | hv1
      · simpa only [hv0] using d.localFactor_zero_ne_zero hp
      · simpa only [hv1] using d.localFactor_one_ne_zero hp hnotS

/-- The exact floor count removes the potentially fatal additive error for
small divisibility atoms. -/
theorem positive_divisibility_fraction_le {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    ((((Ioc 0 N).filter (fun n => k ∣ n)).card : ℝ) / N) ≤ (1 : ℝ) / k := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ ≤ ((N : ℝ) / k) / N :=
      div_le_div_of_nonneg_right (Nat.cast_div_le (m := N) (n := k)) hNr.le
    _ = _ := by field_simp

theorem positive_divisibility_union_fraction_le {N : ℕ} (hN : 0 < N)
    (P : Finset ℕ) (k : ℕ → ℕ) (hk : ∀ p ∈ P, 0 < k p) :
    ((((Ioc 0 N).filter (fun n => ∃ p ∈ P, k p ∣ n)).card : ℝ) / N) ≤
      ∑ p ∈ P, (1 : ℝ) / k p := by
  let U := fun p => (Ioc 0 N).filter (fun n => k p ∣ n)
  have heq : (Ioc 0 N).filter (fun n => ∃ p ∈ P, k p ∣ n) = P.biUnion U := by
    ext n
    simp only [U, mem_filter, mem_biUnion]
    tauto
  rw [heq]
  have hc : ((P.biUnion U).card : ℝ) ≤ ∑ p ∈ P, ((U p).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (P.biUnion U).card ≤ ∑ p ∈ P, (U p).card)
  calc
    _ ≤ (∑ p ∈ P, ((U p).card : ℝ)) / N :=
      div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)
    _ = ∑ p ∈ P, ((U p).card : ℝ) / N := by rw [sum_div]
    _ ≤ _ := sum_le_sum (fun p hp => positive_divisibility_fraction_le hN (hk p hp))

theorem primesLE_card_le (w : ℕ) : w.primesLE.card ≤ w := by
  have hs : w.primesLE ⊆ Ioc 0 w := by
    intro p hp
    have h := Nat.mem_primesLE.mp hp
    exact mem_Ioc.mpr ⟨h.2.pos, h.1⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hs

theorem supportSmallPowerMass_le {w : ℕ} (hw : 0 < w) :
    (∑ p ∈ w.primesLE, (1 : ℝ) / (p ^ supportExponent w p : ℕ)) ≤ (1 : ℝ) / w := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  calc
    _ ≤ ∑ _p ∈ w.primesLE, (1 : ℝ) / (w : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le (sq_pos_of_pos hwr)
      exact_mod_cast (supportExponent_power_gt w (Nat.prime_of_mem_primesLE hp)).le
    _ = (w.primesLE.card : ℝ) / (w : ℝ) ^ 2 := by simp [div_eq_mul_inv]
    _ ≤ (w : ℝ) / (w : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast primesLE_card_le w) (sq_nonneg _)
    _ = _ := by field_simp

theorem supportLargeSquareMass_le {w N : ℕ} (hw : 0 < w) :
    (∑ p ∈ N.primesLE.filter (fun p => w < p), (1 : ℝ) / (p : ℝ) ^ 2) ≤
      (1 : ℝ) / w := by
  have hs : N.primesLE.filter (fun p => w < p) ⊆ Ioc w (max w N) := by
    intro p hp
    have hm := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨hm.2, (Nat.mem_primesLE.mp hm.1).1.trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ p ∈ Ioc w (max w N), (1 : ℝ) / (p : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun p hp hnot => by positivity)
    _ ≤ (w : ℝ)⁻¹ - ((max w N : ℕ) : ℝ)⁻¹ := by
      simpa only [one_div] using
        (sum_Ioc_inv_sq_le_sub (α := ℝ) (Nat.ne_of_gt hw) (le_max_left w N))
    _ ≤ _ := by
      simp only [one_div]
      exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- A finite set can change its predicate only on the exceptional subset. -/
theorem abs_filter_card_sub_le {ι : Type*} (s : Finset ι) (P Q R : ι → Prop)
    (hagrees : ∀ n ∈ s, ¬R n → (P n ↔ Q n)) :
    |((s.filter P).card : ℝ) - ((s.filter Q).card : ℝ)| ≤ ((s.filter R).card : ℝ) := by
  have hsub₁ : s.filter P ⊆ s.filter Q ∪ s.filter R := by
    intro n hn
    obtain ⟨hns, hnP⟩ := mem_filter.mp hn
    by_cases hnR : R n
    · exact mem_union_right _ (mem_filter.mpr ⟨hns, hnR⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hns, (hagrees n hns hnR).mp hnP⟩)
  have hsub₂ : s.filter Q ⊆ s.filter P ∪ s.filter R := by
    intro n hn
    obtain ⟨hns, hnQ⟩ := mem_filter.mp hn
    by_cases hnR : R n
    · exact mem_union_right _ (mem_filter.mpr ⟨hns, hnR⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hns, (hagrees n hns hnR).mpr hnQ⟩)
  have h₁ : ((s.filter P).card : ℝ) ≤
      ((s.filter Q).card : ℝ) + ((s.filter R).card : ℝ) := by
    exact_mod_cast (card_le_card hsub₁).trans (card_union_le _ _)
  have h₂ : ((s.filter Q).card : ℝ) ≤
      ((s.filter P).card : ℝ) + ((s.filter R).card : ℝ) := by
    exact_mod_cast (card_le_card hsub₂).trans (card_union_le _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform positive-prefix approximation for the literal coefficients.
The explicit error tends to zero with the cutoff and is independent of N. -/
theorem supportProportion_truncated_error {a : ℕ} (d : MStarData a)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    {w N : ℕ} (hw : 0 < w) (hS : ∀ p ∈ d.S₀, p ≤ w) :
    |supportProportion g N - truncatedSupportProportion d w N| ≤ 2 / (w : ℝ) := by
  by_cases hN : N = 0
  · simp [supportProportion, truncatedSupportProportion, predicateProportion, hN]
    positivity
  have hNp : 0 < N := Nat.pos_of_ne_zero hN
  let small : ℕ → Prop := fun n => ∃ p ∈ w.primesLE, p ^ supportExponent w p ∣ n
  let large : ℕ → Prop := fun n =>
    ∃ p ∈ N.primesLE.filter (fun p => w < p), p ^ 2 ∣ n
  have hagrees : ∀ n ∈ Ioc 0 N, ¬(small n ∨ large n) →
      (g n ≠ 0 ↔ truncatedSupport d w n) := by
    intro n hn hgood
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
    rw [hg n hn0]
    apply support_iff_truncatedSupport d hn0 hS
    · intro p hp hdiv
      exact hgood (Or.inl ⟨p, hp, hdiv⟩)
    · intro p hp hpw hdiv
      have hpdiv : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
      have hpN : p ≤ N := (Nat.le_of_dvd hn0 hpdiv).trans hnN
      have hpF : p ∈ N.primesLE.filter (fun p => w < p) :=
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN, hp⟩, hpw⟩
      exact hgood (Or.inr ⟨p, hpF, hdiv⟩)
  have hc := abs_filter_card_sub_le (Ioc 0 N) (fun n => g n ≠ 0)
    (truncatedSupport d w) (fun n => small n ∨ large n) hagrees
  have hbad : (((Ioc 0 N).filter (fun n => small n ∨ large n)).card : ℝ) ≤
      (((Ioc 0 N).filter small).card : ℝ) + (((Ioc 0 N).filter large).card : ℝ) := by
    have heq : (Ioc 0 N).filter (fun n => small n ∨ large n) =
        (Ioc 0 N).filter small ∪ (Ioc 0 N).filter large := by
      ext n
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hn, hs | hl⟩
        · exact Or.inl ⟨hn, hs⟩
        · exact Or.inr ⟨hn, hl⟩
      · rintro (⟨hn, hs⟩ | ⟨hn, hl⟩)
        · exact ⟨hn, Or.inl hs⟩
        · exact ⟨hn, Or.inr hl⟩
    rw [heq]
    exact_mod_cast card_union_le ((Ioc 0 N).filter small) ((Ioc 0 N).filter large)
  have hs := positive_divisibility_union_fraction_le hNp w.primesLE
    (fun p => p ^ supportExponent w p)
    (fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _)
  have hl := positive_divisibility_union_fraction_le hNp
    (N.primesLE.filter (fun p => w < p)) (fun p => p ^ 2)
    (fun p hp => pow_pos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos _)
  change (((Ioc 0 N).filter small).card : ℝ) / N ≤ _ at hs
  change (((Ioc 0 N).filter large).card : ℝ) / N ≤ _ at hl
  simp only [Nat.cast_pow] at hl
  have hsc := hs.trans (supportSmallPowerMass_le hw)
  have hlc := hl.trans (supportLargeSquareMass_le hw)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNp
  unfold supportProportion truncatedSupportProportion predicateProportion
  rw [← sub_div, abs_div, abs_of_pos hNr]
  have hcombined : |(((Ioc 0 N).filter (fun n => g n ≠ 0)).card : ℝ) -
      (((Ioc 0 N).filter (truncatedSupport d w)).card : ℝ)| ≤
      (((Ioc 0 N).filter small).card : ℝ) + (((Ioc 0 N).filter large).card : ℝ) := by
    have hc' : |(((Ioc 0 N).filter (fun n => g n ≠ 0)).card : ℝ) -
        (((Ioc 0 N).filter (truncatedSupport d w)).card : ℝ)| ≤
        (((Ioc 0 N).filter (fun n => small n ∨ large n)).card : ℝ) := by
      convert hc using 1 <;> congr
    exact hc'.trans hbad
  have he := div_le_div_of_nonneg_right hcombined hNr.le
  rw [add_div] at he
  calc
    _ ≤ (((Ioc 0 N).filter small).card : ℝ) / N +
        (((Ioc 0 N).filter large).card : ℝ) / N := he
    _ ≤ (1 : ℝ) / w + (1 : ℝ) / w := add_le_add hsc hlc
    _ = 2 / (w : ℝ) := by ring

#print axioms supportProportion_truncated_error

end LambertDigits.Resonance.ZeroBlocks
