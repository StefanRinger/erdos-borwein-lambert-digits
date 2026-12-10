import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Profile
import Mathlib.Data.Nat.ModEq

/-!
# Capped small-prime profiles on literal arithmetic progressions

The residue representative may be zero. We count positive prime-power
divisibilities below the cap, rather than assigning a false value v_p(0)=0.
Agreement with the ordinary factorization is used only for a nonzero
integer outside the explicitly stated overflow event.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

def cappedValuation (p e m : ℕ) : ℕ :=
  ((Icc 1 (e - 1)).filter (fun k => p ^ k ∣ m)).card

theorem cappedValuation_zero (p e : ℕ) : cappedValuation p e 0 = e - 1 := by
  simp [cappedValuation]

theorem cappedValuation_eq_min {p e m : ℕ} (hp : Nat.Prime p) (hm : m ≠ 0) :
    cappedValuation p e m = min (m.factorization p) (e - 1) := by
  have hset : (Icc 1 (e - 1)).filter (fun k => p ^ k ∣ m) =
      Icc 1 (min (m.factorization p) (e - 1)) := by
    ext k
    simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hm, le_min_iff]
    tauto
  simp only [cappedValuation, hset, Nat.card_Icc]
  omega

theorem cappedValuation_eq_factorization {p e m : ℕ}
    (hp : Nat.Prime p) (hm : m ≠ 0) (he : 0 < e) (hno : ¬p ^ e ∣ m) :
    cappedValuation p e m = m.factorization p := by
  have hlt : m.factorization p < e :=
    lt_of_not_ge (fun h => hno ((hp.pow_dvd_iff_le_factorization hm).mpr h))
  rw [cappedValuation_eq_min hp hm, min_eq_left (by omega)]

/-- Congruence determines the capped valuation, even at the residue zero. -/
theorem cappedValuation_eq_of_modEq {p e Q m a : ℕ}
    (hQ : p ^ e ∣ Q) (hmod : Nat.ModEq Q m a) :
    cappedValuation p e m = cappedValuation p e a := by
  unfold cappedValuation
  congr 1
  apply filter_congr
  intro k hk
  have hke : k ≤ e := (mem_Icc.mp hk).2.trans (Nat.sub_le e 1)
  exact hmod.dvd_iff ((pow_dvd_pow p hke).trans hQ)

theorem factorization_eq_capped_of_modEq {p e Q m a : ℕ}
    (hp : Nat.Prime p) (hm : m ≠ 0) (he : 0 < e) (hno : ¬p ^ e ∣ m)
    (hQ : p ^ e ∣ Q) (hmod : Nat.ModEq Q m a) :
    m.factorization p = cappedValuation p e a := by
  rw [← cappedValuation_eq_factorization hp hm he hno]
  exact cappedValuation_eq_of_modEq hQ hmod

def smallPrimeWindow (T : ℕ) : Finset ℕ := middleWindow 0 T

theorem mem_smallPrimeWindow {p T : ℕ} :
    p ∈ smallPrimeWindow T ↔ Nat.Prime p ∧ p ≤ T := by
  simp only [smallPrimeWindow, middleWindow, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨_hpos, hT⟩, hp⟩
    exact ⟨hp, hT⟩
  · rintro ⟨hp, hT⟩
    exact ⟨⟨hp.pos, hT⟩, hp⟩

def SmallPrimeModulus (T : ℕ) (e : ℕ → ℕ) (Q : ℕ) : Prop :=
  ∀ p ∈ smallPrimeWindow T, 0 < e p ∧ p ^ e p ∣ Q

def NoSmallOverflow (T : ℕ) (e : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ p ∈ smallPrimeWindow T, ¬p ^ e p ∣ m

def cappedSmallSingles (T : ℕ) (e : ℕ → ℕ) (a : ℕ) : Finset ℕ :=
  (smallPrimeWindow T).filter (fun p => cappedValuation p (e p) a = 1)

def cappedSmallRepeated (T : ℕ) (e : ℕ → ℕ) (a : ℕ) : Finset ℕ :=
  (smallPrimeWindow T).filter (fun p => 2 ≤ cappedValuation p (e p) a)

def cappedSmallRemainder (G : ℕ → ℕ) (T : ℕ) (e : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∏ p ∈ cappedSmallRepeated T e a, G (cappedValuation p (e p) a)

def cappedSmallExponent (r T : ℕ) (e : ℕ → ℕ) (a : ℕ) : ℕ :=
  r * (cappedSmallSingles T e a).card

def cappedSmallHeight (G : ℕ → ℕ) (c T : ℕ) (e : ℕ → ℕ) (a : ℕ) : ℕ :=
  Nat.clog c (max 1 (cappedSmallRemainder G T e a))

theorem small_factorization_eq_capped {T Q m a : ℕ} {e : ℕ → ℕ}
    (hm : m ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q m a)
    (hno : NoSmallOverflow T e m) :
    ∀ p ∈ smallPrimeWindow T, m.factorization p = cappedValuation p (e p) a := by
  intro p hp
  exact factorization_eq_capped_of_modEq (mem_smallPrimeWindow.mp hp).1 hm
    (hQ p hp).1 (hno p hp) (hQ p hp).2 hmod

theorem mem_smallSingles_iff {m T p : ℕ} (hm : m ≠ 0) :
    p ∈ smallSingles m T ↔ Nat.Prime p ∧ p ≤ T ∧ m.factorization p = 1 := by
  constructor
  · intro hp
    have h := mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors_of_ne_zero hm).mp h.1 |>.1, h.2.1, h.2.2⟩
  · rintro ⟨hp, hT, hv⟩
    apply mem_filter.mpr
    refine ⟨(Nat.mem_primeFactors_of_ne_zero hm).mpr ⟨hp, ?_⟩, hT, hv⟩
    exact (hp.dvd_iff_one_le_factorization hm).mpr (by omega)

theorem mem_smallRepeated_iff {m T p : ℕ} (hm : m ≠ 0) :
    p ∈ smallRepeated m T ↔ Nat.Prime p ∧ p ≤ T ∧ 2 ≤ m.factorization p := by
  constructor
  · intro hp
    have h := mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors_of_ne_zero hm).mp h.1 |>.1,
      h.2.1, smallRepeated_valuation_ge_two hp⟩
  · rintro ⟨hp, hT, hv⟩
    apply mem_filter.mpr
    refine ⟨(Nat.mem_primeFactors_of_ne_zero hm).mpr ⟨hp, ?_⟩, hT, by omega⟩
    exact (hp.dvd_iff_one_le_factorization hm).mpr (by omega)

theorem smallSingles_eq_capped {T Q m a : ℕ} {e : ℕ → ℕ}
    (hm : m ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q m a)
    (hno : NoSmallOverflow T e m) :
    smallSingles m T = cappedSmallSingles T e a := by
  have hv := small_factorization_eq_capped hm hQ hmod hno
  ext p
  rw [mem_smallSingles_iff hm]
  change (_ ∧ _ ∧ _) ↔ p ∈ (smallPrimeWindow T).filter _
  rw [mem_filter]
  constructor
  · rintro ⟨hp, hT, hval⟩
    have hmem := mem_smallPrimeWindow.mpr ⟨hp, hT⟩
    exact ⟨hmem, by rw [← hv p hmem]; exact hval⟩
  · rintro ⟨hmem, hval⟩
    exact ⟨(mem_smallPrimeWindow.mp hmem).1, (mem_smallPrimeWindow.mp hmem).2,
      by rw [hv p hmem]; exact hval⟩

theorem smallRepeated_eq_capped {T Q m a : ℕ} {e : ℕ → ℕ}
    (hm : m ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q m a)
    (hno : NoSmallOverflow T e m) :
    smallRepeated m T = cappedSmallRepeated T e a := by
  have hv := small_factorization_eq_capped hm hQ hmod hno
  ext p
  rw [mem_smallRepeated_iff hm]
  change (_ ∧ _ ∧ _) ↔ p ∈ (smallPrimeWindow T).filter _
  rw [mem_filter]
  constructor
  · rintro ⟨hp, hT, hval⟩
    have hmem := mem_smallPrimeWindow.mpr ⟨hp, hT⟩
    exact ⟨hmem, by rw [← hv p hmem]; exact hval⟩
  · rintro ⟨hmem, hval⟩
    exact ⟨(mem_smallPrimeWindow.mp hmem).1, (mem_smallPrimeWindow.mp hmem).2,
      by rw [hv p hmem]; exact hval⟩

theorem smallRemainder_eq_capped (G : ℕ → ℕ) {T Q m a : ℕ} {e : ℕ → ℕ}
    (hm : m ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q m a)
    (hno : NoSmallOverflow T e m) :
    smallRemainder G m T = cappedSmallRemainder G T e a := by
  unfold smallRemainder cappedSmallRemainder
  rw [smallRepeated_eq_capped hm hQ hmod hno]
  apply prod_congr rfl
  intro p hp
  rw [small_factorization_eq_capped hm hQ hmod hno p (mem_filter.mp hp).1]

theorem smallExponent_eq_capped (r : ℕ) {T Q m a : ℕ} {e : ℕ → ℕ}
    (hm : m ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q m a)
    (hno : NoSmallOverflow T e m) :
    smallExponent r m T = cappedSmallExponent r T e a := by
  unfold smallExponent cappedSmallExponent
  rw [smallSingles_eq_capped hm hQ hmod hno]

theorem smallHeight_eq_capped (G : ℕ → ℕ) (c : ℕ) {T Q m a : ℕ} {e : ℕ → ℕ}
    (hm : m ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q m a)
    (hno : NoSmallOverflow T e m) :
    smallHeight G c m T = cappedSmallHeight G c T e a := by
  unfold smallHeight cappedSmallHeight
  rw [smallRemainder_eq_capped G hm hQ hmod hno]

/-- The actual shifted arithmetic profile on a residue class, outside only
the named prime-power overflow event. The representative `a+j` may be zero. -/
theorem small_profile_const_on_progression (G : ℕ → ℕ) (c r : ℕ)
    {T Q n a j : ℕ} {e : ℕ → ℕ}
    (hnj : n + j ≠ 0) (hQ : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q n a)
    (hno : NoSmallOverflow T e (n + j)) :
    smallRemainder G (n + j) T = cappedSmallRemainder G T e (a + j) ∧
      smallExponent r (n + j) T = cappedSmallExponent r T e (a + j) ∧
      smallHeight G c (n + j) T = cappedSmallHeight G c T e (a + j) := by
  have hjmod := hmod.add_right j
  exact ⟨smallRemainder_eq_capped G hnj hQ hjmod hno,
    smallExponent_eq_capped r hnj hQ hjmod hno,
    smallHeight_eq_capped G c hnj hQ hjmod hno⟩

end LambertDigits.Digits.Foundation.Resonant
