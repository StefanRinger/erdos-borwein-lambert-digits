import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ResidueMixture
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CeilingDyadicCount
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APCountNormalization

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:tail (Lemma F.5), the literal support of the arithmetic
    residue mixture used in the paper. -/
theorem residueMixture_mem {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (ω : Σ _a : ℕ, ℕ) :
    ω ∈ (residueMixtureSample N Q hQ hN).s ↔
      ω.1 < Q ∧ (N < ω.2 ∧ ω.2 ≤ 2 * N) ∧ Nat.ModEq Q ω.2 ω.1 := by
  change ω ∈ (range Q).sigma (fun a => LambertDigits.Digits.Foundation.Resonant.apClass N Q a) ↔ _
  simp only [mem_sigma, mem_range, LambertDigits.Digits.Foundation.Resonant.apClass,
    mem_filter, mem_Ioc]

/-- Paper: lem:tail (Lemma F.5), the actual source weights are at most
    twice the reciprocal sample scale. -/
theorem residueMixture_weight_le {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (ω : Σ _a : ℕ, ℕ) :
    (residueMixtureSample N Q hQ hN).w ω ≤ 2 / (N : ℝ) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  change (1 / (Q : ℝ)) *
    (1 / ((LambertDigits.Digits.Foundation.Resonant.apClass N Q ω.1).card : ℝ)) ≤ _
  calc
    _ ≤ (1 / (Q : ℝ)) * (2 * (Q : ℝ) / N) :=
      mul_le_mul_of_nonneg_left
        (LambertDigits.Digits.Foundation.Resonant.apClass_inv_card_le hQ hN ω.1) (by positivity)
    _ = _ := by field_simp

/-- Paper: lem:tail (Lemma F.5), the chosen residue is uniquely
    determined by the sampled integer on the actual finite support. -/
theorem residueMixture_second_injOn {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) :
    Set.InjOn (fun ω : Σ _a : ℕ, ℕ => ω.2)
      ((residueMixtureSample N Q hQ hN).s : Set (Σ _a : ℕ, ℕ)) := by
  rintro ⟨a, n⟩ ha ⟨b, k⟩ hb hnk
  obtain ⟨haQ, _, haMod⟩ := (residueMixture_mem hQ hN ⟨a, n⟩).mp ha
  obtain ⟨hbQ, _, hbMod⟩ := (residueMixture_mem hQ hN ⟨b, k⟩).mp hb
  change n = k at hnk
  change n % Q = a % Q at haMod
  change k % Q = b % Q at hbMod
  rw [Nat.mod_eq_of_lt haQ] at haMod
  rw [Nat.mod_eq_of_lt hbQ] at hbMod
  have hab : a = b :=
    haMod.symm.trans ((congrArg (fun x : ℕ => x % Q) hnk).trans hbMod)
  subst b
  subst k
  rfl

/-- Paper: lem:tail (Lemma F.5), ceiling dilation never increases a
    positive integer when the dilation is a positive integer. -/
theorem ceilIndex_le_index {e : ℕ} (he : 0 < e) (n : ℕ) :
    ceilIndex e n ≤ n := by
  unfold ceilIndex
  apply Nat.ceil_le.mpr
  exact div_le_self (Nat.cast_nonneg n)
    (show (1 : ℝ) ≤ e by exact_mod_cast he)

/-- Paper: lem:tail (Lemma F.5), the literal ceiling map has at most
    e preimages on every injectively indexed positive finite source. -/
theorem ceilIndex_fiber_card_le {Ω : Type*} (s : Finset Ω)
    (n : Ω → ℕ) (hn : ∀ ω ∈ s, 0 < n ω)
    (hinj : Set.InjOn n (s : Set Ω)) {e : ℕ} (he : 0 < e) (k : ℕ) :
    (s.filter (fun ω => ceilIndex e (n ω) = k)).card ≤ e := by
  have her : (0 : ℝ) < e := by exact_mod_cast he
  by_cases hk : k = 0
  · subst k
    have hempty : s.filter (fun ω => ceilIndex e (n ω) = 0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      obtain ⟨hω, hz⟩ := mem_filter.mp hω
      have hnr : (0 : ℝ) < n ω := by exact_mod_cast hn ω hω
      have hpos : 1 ≤ ceilIndex e (n ω) :=
        Nat.one_le_ceil_iff.mpr (div_pos hnr her)
      omega
    simp [hempty]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hmap : Set.MapsTo n
      (s.filter (fun ω => ceilIndex e (n ω) = k) : Set Ω)
      (Ioc (e * (k - 1)) (e * k) : Set ℕ) := by
    intro ω hω
    obtain ⟨hω, hceil⟩ := mem_filter.mp hω
    have hbounds := (Nat.ceil_eq_iff hk).mp hceil
    have hlo := (lt_div_iff₀ her).mp hbounds.1
    have hhi := (div_le_iff₀ her).mp hbounds.2
    apply mem_Ioc.mpr
    constructor
    · have hlowR : (e : ℝ) * ((k - 1 : ℕ) : ℝ) < n ω := by nlinarith
      exact_mod_cast hlowR
    · have huppR : (n ω : ℝ) ≤ (e : ℝ) * k := by nlinarith
      exact_mod_cast huppR
  have hcard := card_le_card_of_injOn n hmap
    (fun ω hω τ hτ heq => hinj (mem_filter.mp hω).1 (mem_filter.mp hτ).1 heq)
  have hmul : e * k = e * (k - 1) + e := by
    calc
      e * k = e * ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk1]
      _ = _ := by ring
  have hsize : (Ioc (e * (k - 1)) (e * k)).card = e := by
    simp only [Nat.card_Ioc]
    omega
  exact hcard.trans_eq hsize

/-- Paper: lem:tail (Lemma F.5), the genuine arithmetic residue mixture
    satisfies the required ceiling-fiber bound without a sampling axiom. -/
theorem residueMixture_ceil_fiber_card_le {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) {e : ℕ} (he : 0 < e) (k : ℕ) :
    ((residueMixtureSample N Q hQ hN).s.filter
      (fun ω => ceilIndex e ω.2 = k)).card ≤ e := by
  refine ceilIndex_fiber_card_le (residueMixtureSample N Q hQ hN).s
    (fun ω : Σ _a : ℕ, ℕ => ω.2) ?_
    (residueMixture_second_injOn hQ hN) he k
  intro ω hω
  have h := (residueMixture_mem hQ hN ω).mp hω
  exact lt_of_le_of_lt (Nat.zero_le N) h.2.1.1

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.residueMixture_mem
#print axioms LambertDigits.Normality.Divergence.residueMixture_mem
#check LambertDigits.Normality.Divergence.residueMixture_weight_le
#print axioms LambertDigits.Normality.Divergence.residueMixture_weight_le
#check LambertDigits.Normality.Divergence.residueMixture_second_injOn
#print axioms LambertDigits.Normality.Divergence.residueMixture_second_injOn
#check LambertDigits.Normality.Divergence.ceilIndex_le_index
#print axioms LambertDigits.Normality.Divergence.ceilIndex_le_index
#check LambertDigits.Normality.Divergence.ceilIndex_fiber_card_le
#print axioms LambertDigits.Normality.Divergence.ceilIndex_fiber_card_le
#check LambertDigits.Normality.Divergence.residueMixture_ceil_fiber_card_le
#print axioms LambertDigits.Normality.Divergence.residueMixture_ceil_fiber_card_le
