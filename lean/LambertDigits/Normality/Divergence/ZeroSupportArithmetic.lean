import LambertDigits.Normality.Divergence.ZeroSupportBasics
import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic

/-! # The actual support density for the divergence data -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
def truncatedSupport {a : ℕ} (d : MStarDataDiv a) (w n : ℕ) : Prop :=
  ∀ p ∈ w.primesLE, d.localFactor p (cappedValuation p (supportExponent w p) n) ≠ 0

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
def truncatedSupportDensity {a : ℕ} (d : MStarDataDiv a) (w : ℕ) : ℝ :=
  predicateResidueDensity (truncatedSupport d w) (supportModulus w)

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
def truncatedSupportProportion {a : ℕ} (d : MStarDataDiv a) (w N : ℕ) : ℝ :=
  predicateProportion (truncatedSupport d w) N

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem truncatedSupport_modEq {a w m n : ℕ} (d : MStarDataDiv a)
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

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem truncatedSupport_periodic {a : ℕ} (d : MStarDataDiv a) (w n : ℕ) :
    truncatedSupport d w (n + supportModulus w) ↔ truncatedSupport d w n := by
  apply truncatedSupport_modEq
  simp [Nat.ModEq]

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem truncatedSupportProportion_tendsto {a : ℕ} (d : MStarDataDiv a) (w : ℕ) :
    Tendsto (truncatedSupportProportion d w) atTop (𝓝 (truncatedSupportDensity d w)) :=
  predicateProportion_tendsto_of_periodic (truncatedSupport d w)
    (supportModulus_pos w) (truncatedSupport_periodic d w)

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem support_iff_truncatedSupport {a : ℕ} (d : MStarDataDiv a)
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

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportProportion_truncated_error {a : ℕ} (d : MStarDataDiv a)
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

#check @truncatedSupport
#print axioms truncatedSupport
#check @truncatedSupportDensity
#print axioms truncatedSupportDensity
#check @truncatedSupportProportion
#print axioms truncatedSupportProportion
#check @truncatedSupport_modEq
#print axioms truncatedSupport_modEq
#check @truncatedSupport_periodic
#print axioms truncatedSupport_periodic
#check @truncatedSupportProportion_tendsto
#print axioms truncatedSupportProportion_tendsto
#check @support_iff_truncatedSupport
#print axioms support_iff_truncatedSupport
#check @supportProportion_truncated_error
#print axioms supportProportion_truncated_error

end LambertDigits.Normality.Divergence
