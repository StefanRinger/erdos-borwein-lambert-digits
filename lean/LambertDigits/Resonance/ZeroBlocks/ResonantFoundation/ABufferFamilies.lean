import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Subfamilies
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AWindowSums
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RemainderCounts

/-!
# The actual truncated buffer families and kernel-dependent small marks

The null coefficient has an empty hit family and zero mark.  The small-tail
mark retains the essential positive-branch condition.  Every family contains
literal finite prime cores, with a cardinality and a prime-product cutoff.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def aCoreFamily (P : Finset ℕ) (cap : ℕ) (cut : ℝ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun d => d.card ≤ cap ∧ (primeProduct d : ℝ) ≤ cut)

theorem mem_aCoreFamily {P d : Finset ℕ} {cap : ℕ} {cut : ℝ} :
    d ∈ aCoreFamily P cap cut ↔ d ⊆ P ∧ d.card ≤ cap ∧ (primeProduct d : ℝ) ≤ cut := by
  simp only [aCoreFamily, mem_filter, mem_powerset]

theorem aCoreFamily_card_le (P : Finset ℕ) (cap : ℕ) (cut : ℝ)
    (hP : ∀ p ∈ P, Nat.Prime p) : (aCoreFamily P cap cut).card ≤ ⌊cut⌋₊ := by
  exact family_card_le_product_cutoff P _ _ hP
    (fun d hd => (mem_aCoreFamily.mp hd).1)
    (fun d hd => Nat.le_floor (mem_aCoreFamily.mp hd).2.2)

noncomputable def aHitFamily (P : Finset ℕ) (cap : ℕ) (cut : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) (j : ℕ) : Finset (Finset ℕ) :=
  if u j = 0 then ∅ else (aCoreFamily P cap cut).filter
    (fun d => bufferedHit (t * j) (E j) r d.card width (h j) Δ)

theorem mem_aHitFamily {P d : Finset ℕ} {cap : ℕ} {cut : ℝ}
    {t r width Δ j : ℕ} {u E h : ℕ → ℕ} :
    d ∈ aHitFamily P cap cut t r width Δ u E h j ↔
      u j ≠ 0 ∧ d ∈ aCoreFamily P cap cut ∧
        bufferedHit (t * j) (E j) r d.card width (h j) Δ := by
  by_cases hu : u j = 0 <;> simp [aHitFamily, hu]

theorem aHitFamily_subset (P : Finset ℕ) (cap : ℕ) (cut : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) (j : ℕ) :
    aHitFamily P cap cut t r width Δ u E h j ⊆ aCoreFamily P cap cut := by
  intro d hd
  exact (mem_aHitFamily.mp hd).2.1

noncomputable def aSmallMark (c : ℝ) (t r width Δ : ℕ)
    (u E h : ℕ → ℕ) (j : ℕ) (d : Finset ℕ) : ℝ :=
  if u j = 0 then 0 else aSmallTailWeight c t (E j) r d.card width (h j) Δ j

theorem aSmallMark_bounds {c : ℝ} (hc : 1 ≤ c) (t r width Δ : ℕ)
    (u E h : ℕ → ℕ) (j : ℕ) (d : Finset ℕ) :
    0 ≤ aSmallMark c t r width Δ u E h j d ∧
      aSmallMark c t r width Δ u E h j d ≤ 1 := by
  unfold aSmallMark
  split_ifs
  · norm_num
  · exact aSmallTailWeight_bounds hc _ _ _ _ _ _ _ _

theorem aSmallMark_eq_zero_of_null (c : ℝ) (t r width Δ : ℕ)
    (u E h : ℕ → ℕ) (j : ℕ) (d : Finset ℕ) (hu : u j = 0) :
    aSmallMark c t r width Δ u E h j d = 0 := by simp [aSmallMark, hu]

theorem core_card_le_of_positive_branch {r t j cap E K : ℕ}
    (hr : 1 ≤ r) (hcap : t * j ≤ cap) (hbranch : E + r * K < t * j) : K ≤ cap := by
  have hK : K ≤ r * K := by simpa only [one_mul] using Nat.mul_le_mul_right K hr
  omega

theorem trueHit_mem_aHitFamily {P d : Finset ℕ} {cap : ℕ} {cut : ℝ}
    {t r width Δ j F : ℕ} {u E h : ℕ → ℕ}
    (hr : 1 ≤ r) (hcap : t * j ≤ cap) (hu : u j ≠ 0)
    (hd : d ⊆ P) (hprod : (primeProduct d : ℝ) ≤ cut)
    (hF : F ≤ Δ) (hhit : trueHit (t * j) (E j) r d.card F width (h j)) :
    d ∈ aHitFamily P cap cut t r width Δ u E h j := by
  have hb := bufferedHit_of_trueHit hhit hF
  apply mem_aHitFamily.mpr
  refine ⟨hu, mem_aCoreFamily.mpr ⟨hd, ?_, hprod⟩, hb⟩
  exact core_card_le_of_positive_branch (E := E j) hr hcap (by have := hb.1; omega)

theorem small_branch_mem_aCoreFamily {P d : Finset ℕ} {cap : ℕ} {cut : ℝ}
    {t r width j F E h : ℕ} (hr : 1 ≤ r) (hcap : t * j ≤ cap)
    (hd : d ⊆ P) (hprod : (primeProduct d : ℝ) ≤ cut)
    (hsmall : E + r * d.card + r * F + width + h < t * j) :
    d ∈ aCoreFamily P cap cut := by
  exact mem_aCoreFamily.mpr ⟨hd,
    core_card_le_of_positive_branch (E := E) hr hcap (by omega), hprod⟩

namespace ArithmeticSieveData

noncomputable def aHitData (D : ArithmeticSieveData) (cap : ℕ) (cut : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) : ArithmeticSieveData :=
  D.withFamilies (aHitFamily D.primes cap cut t r width Δ u E h)
    (fun _j _hj _d hd => (mem_aCoreFamily.mp (mem_aHitFamily.mp hd).2.1).1)

noncomputable def aCoreData (D : ArithmeticSieveData) (cap : ℕ) (cut : ℝ) :
    ArithmeticSieveData :=
  D.withFamilies (fun _ => aCoreFamily D.primes cap cut)
    (fun _j _hj _d hd => (mem_aCoreFamily.mp hd).1)

theorem aHitData_raw (D : ArithmeticSieveData) (cap : ℕ) (cut : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) (k : ℕ) (ε R : ℝ)
    (hraw : (D.aCoreData cap cut).RawExactPatternEstimate k ε R) :
    (D.aHitData cap cut t r width Δ u E h).RawExactPatternEstimate k ε R := by
  exact (D.aCoreData cap cut).raw_withFamilies _ _
    (fun j hj => aHitFamily_subset D.primes cap cut t r width Δ u E h j) k ε R hraw

theorem no_true_hit_of_zero_hitNumber (D : ArithmeticSieveData) (cap : ℕ) (cut : ℝ)
    (t r width Δ : ℕ) (u E h : ℕ → ℕ) (hr : 1 ≤ r) (n : ℕ)
    (hzero : (D.aHitData cap cut t r width Δ u E h).hitNumber n = 0)
    {j F : ℕ} {d : Finset ℕ} (hj : j ∈ D.shifts) (hcap : t * j ≤ cap)
    (hcore : D.core n j = some d) (hprod : (primeProduct d : ℝ) ≤ cut)
    (hF : F ≤ Δ) :
    u j = 0 ∨ ¬trueHit (t * j) (E j) r d.card F width (h j) := by
  by_cases hu : u j = 0
  · exact Or.inl hu
  · refine Or.inr (fun hhit => ?_)
    have hd := trueHit_mem_aHitFamily hr hcap hu (exactCore_some_subset hcore) hprod hF hhit
    exact ((D.aHitData cap cut t r width Δ u E h).hitNumber_eq_zero_iff n).mp hzero j hj d hd hcore

end ArithmeticSieveData
end LambertDigits.Digits.Foundation.Resonant
