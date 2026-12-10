import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic

/-! # The regularity exception, Step 1

These are the literal prime-power conditions on all shifted integers in the
window. The estimate uses positive-prefix divisibility counts, so it incurs
no additive error for each sieving prime.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.ZeroBlocks

/-- The local regularity condition.
-/
def regularSite (w m : ℕ) : Prop :=
  (∀ p ∈ w.primesLE, m.factorization p < supportExponent w p) ∧
    ∀ p : ℕ, p.Prime → w < p → ¬p ^ 2 ∣ m

/-- Every one of the next `S` sites is regular at the prime cutoff `w`. -/
def IsRegular (w S n : ℕ) : Prop :=
  ∀ j ∈ Ioc 0 S, regularSite w (n + j)

theorem regularSite_iff_primePowers {w m : ℕ} (hm : 0 < m) :
    regularSite w m ↔
      (∀ p ∈ w.primesLE, ¬p ^ supportExponent w p ∣ m) ∧
        ∀ p : ℕ, p.Prime → w < p → ¬p ^ 2 ∣ m := by
  unfold regularSite
  apply and_congr_left
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [(Nat.prime_of_mem_primesLE hp).pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)]
  exact lt_iff_not_ge

/-- The fraction of irregular positive integers up to `X` is at most `2/w`.
Both parts are estimated by exact counts of multiples in a positive prefix. -/
theorem irregular_prefix_fraction_le {w X : ℕ} (hw : 0 < w) :
    ((((Ioc 0 X).filter (fun m => ¬regularSite w m)).card : ℝ) / X) ≤
      2 / (w : ℝ) := by
  by_cases hX : X = 0
  · simp [hX]
    positivity
  have hXp : 0 < X := Nat.pos_of_ne_zero hX
  let small : ℕ → Prop := fun m => ∃ p ∈ w.primesLE, p ^ supportExponent w p ∣ m
  let large : ℕ → Prop := fun m =>
    ∃ p ∈ X.primesLE.filter (fun p => w < p), p ^ 2 ∣ m
  have hsub : (Ioc 0 X).filter (fun m => ¬regularSite w m) ⊆
      (Ioc 0 X).filter small ∪ (Ioc 0 X).filter large := by
    intro m hm
    obtain ⟨hmX, hbad⟩ := mem_filter.mp hm
    obtain ⟨hm0, hmle⟩ := mem_Ioc.mp hmX
    by_contra hout
    have hs : ¬small m := by
      intro hs
      exact hout (mem_union_left _ (mem_filter.mpr ⟨hmX, hs⟩))
    have hl : ¬large m := by
      intro hl
      exact hout (mem_union_right _ (mem_filter.mpr ⟨hmX, hl⟩))
    apply hbad
    apply (regularSite_iff_primePowers hm0).mpr
    constructor
    · intro p hp hdiv
      exact hs ⟨p, hp, hdiv⟩
    · intro p hp hpw hdiv
      have hpdiv : p ∣ m := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
      have hpX : p ≤ X := (Nat.le_of_dvd hm0 hpdiv).trans hmle
      exact hl ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpX, hp⟩, hpw⟩, hdiv⟩
  have hc : (((Ioc 0 X).filter (fun m => ¬regularSite w m)).card : ℝ) ≤
      (((Ioc 0 X).filter small).card : ℝ) + (((Ioc 0 X).filter large).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hs := positive_divisibility_union_fraction_le hXp w.primesLE
    (fun p => p ^ supportExponent w p)
    (fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _)
  have hl := positive_divisibility_union_fraction_le hXp
    (X.primesLE.filter (fun p => w < p)) (fun p => p ^ 2)
    (fun p hp => pow_pos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos _)
  change (((Ioc 0 X).filter small).card : ℝ) / X ≤ _ at hs
  change (((Ioc 0 X).filter large).card : ℝ) / X ≤ _ at hl
  simp only [Nat.cast_pow] at hl
  have hsc := hs.trans (supportSmallPowerMass_le hw)
  have hlc := hl.trans (supportLargeSquareMass_le hw)
  calc
    _ ≤ ((((Ioc 0 X).filter small).card : ℝ) +
        (((Ioc 0 X).filter large).card : ℝ)) / X :=
      div_le_div_of_nonneg_right hc (Nat.cast_nonneg X)
    _ = (((Ioc 0 X).filter small).card : ℝ) / X +
        (((Ioc 0 X).filter large).card : ℝ) / X := by rw [add_div]
    _ ≤ (1 : ℝ) / w + (1 : ℝ) / w := add_le_add hsc hlc
    _ = 2 / (w : ℝ) := by ring

theorem irregular_prefix_card_le {w X : ℕ} (hw : 0 < w) :
    (((Ioc 0 X).filter (fun m => ¬regularSite w m)).card : ℝ) ≤
      2 * (X : ℝ) / w := by
  by_cases hX : X = 0
  · simp [hX]
  have hXr : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
  have h := (div_le_iff₀ hXr).mp (irregular_prefix_fraction_le (X := X) hw)
  calc
    _ ≤ (2 / (w : ℝ)) * X := by
      convert h using 1 <;> congr
    _ = _ := by ring

private theorem irregular_shift_card_le {w N S j : ℕ}
    (hS : S ≤ N) (hj : j ≤ S) :
    ((Ioc N (2 * N)).filter (fun n => ¬regularSite w (n + j))).card ≤
      ((Ioc 0 (3 * N)).filter (fun m => ¬regularSite w m)).card := by
  apply card_le_card_of_injOn (fun n : ℕ => n + j)
  · intro n hn
    change n + j ∈ _
    obtain ⟨hnI, hnreg⟩ := mem_filter.mp hn
    obtain ⟨hnN, hn2N⟩ := mem_Ioc.mp hnI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hnreg⟩
  · intro n hn m hm heq
    change n + j = m + j at heq
    omega

/-- A uniform finite dyadic exception bound for all shifts `1 ≤ j ≤ S`.
The only scale restriction is `S ≤ N`; there is no prime-by-prime `1/N` error. -/
theorem irregular_dyadicFrequency_le {w S N : ℕ} (hw : 0 < w) (hS : S ≤ N) :
    dyadicFrequency (fun n => ¬IsRegular w S n) N ≤ 6 * (S : ℝ) / w := by
  by_cases hN : N = 0
  · simp [dyadicFrequency, hN]
    positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  let U := fun j => (Ioc N (2 * N)).filter (fun n => ¬regularSite w (n + j))
  let T := (Ioc 0 (3 * N)).filter (fun m => ¬regularSite w m)
  have hsub : (Ioc N (2 * N)).filter (fun n => ¬IsRegular w S n) ⊆
      (Ioc 0 S).biUnion U := by
    intro n hn
    obtain ⟨hnI, hbad⟩ := mem_filter.mp hn
    simp only [IsRegular, not_forall, Classical.not_imp_iff_and_not] at hbad
    obtain ⟨j, hj, hbadj⟩ := hbad
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hnI, hbadj⟩⟩
  have hcN : ((Ioc N (2 * N)).filter (fun n => ¬IsRegular w S n)).card ≤
      S * T.card := by
    calc
      _ ≤ ((Ioc 0 S).biUnion U).card := card_le_card hsub
      _ ≤ ∑ j ∈ Ioc 0 S, (U j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ Ioc 0 S, T.card := by
        apply sum_le_sum
        intro j hj
        exact irregular_shift_card_le hS (mem_Ioc.mp hj).2
      _ = S * T.card := by simp
  have hc : (((Ioc N (2 * N)).filter (fun n => ¬IsRegular w S n)).card : ℝ) ≤
      (S : ℝ) * (T.card : ℝ) := by exact_mod_cast hcN
  have hT : (T.card : ℝ) ≤ 2 * ((3 * N : ℕ) : ℝ) / w :=
    irregular_prefix_card_le hw
  have hfirst : dyadicFrequency (fun n => ¬IsRegular w S n) N ≤
      ((S : ℝ) * (T.card : ℝ)) / N := by
    unfold dyadicFrequency
    convert div_le_div_of_nonneg_right hc hNr.le using 1 <;> congr
  calc
    _ ≤ ((S : ℝ) * (T.card : ℝ)) / N := hfirst
    _ ≤ ((S : ℝ) * (2 * ((3 * N : ℕ) : ℝ) / w)) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg S)) hNr.le
    _ = 6 * (S : ℝ) / w := by
      push_cast
      field_simp
      <;> ring

/-- Regularity fails on a vanishing dyadic fraction whenever `S(N)/w(N) → 0`.
All scale conditions occur explicitly in the statement. -/
theorem irregular_dyadicFrequency_tendsto_zero {w S : ℕ → ℕ}
    (hw : ∀ᶠ N : ℕ in atTop, 0 < w N)
    (hS : ∀ᶠ N : ℕ in atTop, S N ≤ N)
    (hratio : Tendsto (fun N : ℕ => (S N : ℝ) / w N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => dyadicFrequency (fun n => ¬IsRegular (w N) (S N) n) N)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun N : ℕ => 6 * (S N : ℝ) / w N) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hratio.const_mul 6
  apply squeeze_zero' (Eventually.of_forall (fun N => dyadicFrequency_nonneg _ N)) _ hupper
  filter_upwards [hw, hS] with N hwN hSN
  exact irregular_dyadicFrequency_le hwN hSN

#print axioms irregular_prefix_fraction_le
#print axioms irregular_dyadicFrequency_le
#print axioms irregular_dyadicFrequency_tendsto_zero

end LambertDigits.Resonance.ZeroBlocks
