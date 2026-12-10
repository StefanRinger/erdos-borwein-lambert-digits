import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APCountNormalization
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.MarkedPatterns
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RemainderCounts

/-!
# Literal fixed-tuple sieve counts and their probability adapters

The named classical inputs below quantify over actual squarefree exactCore
patterns with explicit prime-product and cardinality cutoffs. Their main
normalization is N/Q. The adapters pay the local integer-class-size error
before invoking any moment theorem. No joint moment is an input.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def exactPatternCount (N Q a : ℕ) (P u : Finset ℕ)
    (d : u → Finset ℕ) : ℕ :=
  ((apClass N Q a).filter (fun n => ∀ j : u, exactCore P (n + j) = some (d j))).card

noncomputable def extraPatternCount (N Q a : ℕ) (P u : Finset ℕ)
    (d : u → Finset ℕ) (i p : ℕ) : ℕ :=
  ((apClass N Q a).filter (fun n =>
    (∀ j : u, exactCore P (n + j) = some (d j)) ∧ p ∣ n + i)).card

def FixedCoreConstraints (P : Finset ℕ) (cap : ℕ) (cut : ℝ)
    (u : Finset ℕ) (d : u → Finset ℕ) : Prop :=
  ∀ j : u, d j ⊆ P ∧ (d j).card ≤ cap ∧ (primeProduct (d j) : ℝ) ≤ cut

/-- A raw classical counting statement, uniform in the residue and all
allowed exact patterns. The relative error includes its Euler comparison. -/
def FixedTupleSieve (N Q : ℕ) (J P : Finset ℕ) (cap maxOrder : ℕ) (cut : ℝ)
    (relative absolute : ℕ → ℝ) : Prop :=
  ∀ a ∈ range Q, ∀ r ≤ maxOrder, ∀ u ∈ J.powersetCard r,
    ∀ d : u → Finset ℕ, FixedCoreConstraints P cap cut u d →
      ArithmeticSieveData.DisjointPattern u d →
      |(exactPatternCount N Q a P u d : ℝ) -
          ((N : ℝ) / Q) * (∏ j : u, coreWeight P (d j))| ≤
        ((N : ℝ) / Q) * relative r * (∏ j : u, coreWeight P (d j)) + absolute r

/-- The additional prime is a literal divisibility event at one selected
coordinate. Only the prescribed order M, not twice that order, is used. -/
def FixedTupleExtraPrimeSieve (N Q : ℕ) (J P Qextra : Finset ℕ) (cap M : ℕ)
    (cut relative absolute : ℝ) : Prop :=
  ∀ a ∈ range Q, ∀ u ∈ J.powersetCard M, ∀ d : u → Finset ℕ,
    FixedCoreConstraints P cap cut u d → ArithmeticSieveData.DisjointPattern u d →
      ∀ i ∈ u, ∀ p ∈ Qextra,
        (extraPatternCount N Q a P u d i p : ℝ) ≤
          ((N : ℝ) / Q) * (1 + relative) * (∏ j : u, coreWeight P (d j)) / p + absolute

theorem apSieveData_extraPatternMass (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J P : Finset ℕ) (F : ℕ → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, Nat.Prime p) (hF : ∀ j ∈ J, ∀ d ∈ F j, d ⊆ P)
    (hsep : ∀ p ∈ P, ∀ i ∈ J, ∀ j ∈ J, max i j - min i j < p)
    (u : Finset ℕ) (d : u → Finset ℕ) (i p : ℕ) :
    let S := apSieveData N Q a hQ hN J P F hP hF hsep
    patternMass S.sample (fun n => S.weight n * if p ∣ n + i then 1 else 0)
      (fun n (j : u) => S.core n j) d =
        (extraPatternCount N Q a P u d i p : ℝ) / (apClass N Q a).card := by
  dsimp only [patternMass, apSieveData, ArithmeticSieveData.core]
  calc
    _ = (1 / ((apClass N Q a).card : ℝ)) *
        (∑ n ∈ apClass N Q a,
          if (∀ j : u, exactCore P (n + j) = some (d j)) ∧ p ∣ n + i then (1 : ℝ) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      simp only [ite_and, mul_ite, mul_one, mul_zero]
    _ = _ := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one, extraPatternCount]
      ring

namespace FixedTupleSieve

theorem to_raw {N Q cap maxOrder : ℕ} {J P : Finset ℕ} {cut : ℝ}
    {relative absolute : ℕ → ℝ}
    (H : FixedTupleSieve N Q J P cap maxOrder cut relative absolute)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (a : ℕ) (ha : a ∈ range Q)
    (K : Finset ℕ) (F : ℕ → Finset (Finset ℕ)) (hK : K ⊆ J)
    (hP : ∀ p ∈ P, Nat.Prime p) (hF : ∀ j ∈ K, ∀ d ∈ F j, d ⊆ P)
    (hsep : ∀ p ∈ P, ∀ i ∈ K, ∀ j ∈ K, max i j - min i j < p)
    (hcut : ∀ j ∈ K, ∀ d ∈ F j, d.card ≤ cap ∧ (primeProduct d : ℝ) ≤ cut)
    (r : ℕ) (hr : r ≤ maxOrder) (hε : 0 ≤ relative r) (hA : 0 ≤ absolute r) :
    (apSieveData N Q a hQ hN K P F hP hF hsep).RawExactPatternEstimate r
      (relative r + (relative r + 1) * (2 * (Q : ℝ) / N))
      ((2 * (Q : ℝ) / N) * absolute r) := by
  intro u hu d hd hg
  have huK := (mem_powersetCard.mp hu).1
  have huJ : u ∈ J.powersetCard r :=
    mem_powersetCard.mpr ⟨huK.trans hK, (mem_powersetCard.mp hu).2⟩
  have hconstraints : FixedCoreConstraints P cap cut u d := by
    intro j
    have hj := Fintype.mem_piFinset.mp hd j
    exact ⟨hF j (huK j.property) (d j) hj, hcut j (huK j.property) (d j) hj⟩
  have hc := H a ha r hr u huJ d hconstraints hg
  have hm : 0 ≤ ∏ j : u, coreWeight P (d j) :=
    prod_nonneg fun j hj => coreWeight_nonneg (fun p hp => (hP p hp).one_lt.le)
  have hn : (0 : ℝ) < (apClass N Q a).card := by
    exact_mod_cast card_pos.mpr (apClass_nonempty hQ hN)
  have hXY : |(N : ℝ) / Q - ((apClass N Q a).card : ℝ)| ≤ 1 := by
    rw [abs_sub_comm]
    exact (apClass_card_error hQ).le
  have hnormalized := normalize_pattern_count hn hXY hm hε hA (apClass_inv_card_le hQ hN a) hc
  rw [apSieveData_patternMass N Q a hQ hN K P F hP hF hsep u d]
  exact hnormalized

end FixedTupleSieve

namespace FixedTupleExtraPrimeSieve

theorem to_raw {N Q cap M : ℕ} {J P Qextra : Finset ℕ} {cut relative absolute : ℝ}
    (H : FixedTupleExtraPrimeSieve N Q J P Qextra cap M cut relative absolute)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (a : ℕ) (ha : a ∈ range Q)
    (K : Finset ℕ) (F : ℕ → Finset (Finset ℕ)) (hK : K ⊆ J)
    (hP : ∀ p ∈ P, Nat.Prime p) (hF : ∀ j ∈ K, ∀ d ∈ F j, d ⊆ P)
    (hsep : ∀ p ∈ P, ∀ i ∈ K, ∀ j ∈ K, max i j - min i j < p)
    (hcut : ∀ j ∈ K, ∀ d ∈ F j, d.card ≤ cap ∧ (primeProduct d : ℝ) ≤ cut)
    (hε : 0 ≤ relative) (hA : 0 ≤ absolute) :
    (apSieveData N Q a hQ hN K P F hP hF hsep).RawExtraPrimePatternUpper M Qextra
      (relative + (relative + 1) * (2 * (Q : ℝ) / N))
      ((2 * (Q : ℝ) / N) * absolute) := by
  intro u hu d hd hg i hi p hp
  have huK := (mem_powersetCard.mp hu).1
  have huJ : u ∈ J.powersetCard M :=
    mem_powersetCard.mpr ⟨huK.trans hK, (mem_powersetCard.mp hu).2⟩
  have hconstraints : FixedCoreConstraints P cap cut u d := by
    intro j
    have hj := Fintype.mem_piFinset.mp hd j
    exact ⟨hF j (huK j.property) (d j) hj, hcut j (huK j.property) (d j) hj⟩
  have hc := H a ha u huJ d hconstraints hg i hi p hp
  have hc' : (extraPatternCount N Q a P u d i p : ℝ) ≤
      ((N : ℝ) / Q) * (1 + relative) * ((∏ j : u, coreWeight P (d j)) / p) + absolute := by
    simpa only [div_eq_mul_inv, mul_assoc] using hc
  have hm : 0 ≤ (∏ j : u, coreWeight P (d j)) / (p : ℝ) :=
    div_nonneg (prod_nonneg fun j hj => coreWeight_nonneg
      (fun p hp => (hP p hp).one_lt.le)) (Nat.cast_nonneg p)
  have hn : (0 : ℝ) < (apClass N Q a).card := by
    exact_mod_cast card_pos.mpr (apClass_nonempty hQ hN)
  have hXY : |(N : ℝ) / Q - ((apClass N Q a).card : ℝ)| ≤ 1 := by
    rw [abs_sub_comm]
    exact (apClass_card_error hQ).le
  have hnormalized := normalize_extra_count hn hXY hm hε hA (apClass_inv_card_le hQ hN a) hc'
  rw [apSieveData_extraPatternMass N Q a hQ hN K P F hP hF hsep u d i p]
  simpa only [apSieveData, div_eq_mul_inv, mul_assoc] using hnormalized

end FixedTupleExtraPrimeSieve

namespace ArithmeticSieveData

theorem rawExactPatternEstimate_mono (D : ArithmeticSieveData) {r : ℕ}
    {ε₀ ε₁ R₀ R₁ : ℝ} (H : D.RawExactPatternEstimate r ε₀ R₀)
    (hε : ε₀ ≤ ε₁) (hR : R₀ ≤ R₁) : D.RawExactPatternEstimate r ε₁ R₁ := by
  intro u hu d hd hg
  exact (H u hu d hd hg).trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (prod_nonneg fun j hj => D.coreWeight_nonneg (d j))) hR)

theorem rawExtraPrimePatternUpper_mono (D : ArithmeticSieveData) {r : ℕ} {Q : Finset ℕ}
    {ε₀ ε₁ R₀ R₁ : ℝ} (H : D.RawExtraPrimePatternUpper r Q ε₀ R₀)
    (hε : ε₀ ≤ ε₁) (hR : R₀ ≤ R₁) : D.RawExtraPrimePatternUpper r Q ε₁ R₁ := by
  intro u hu d hd hg i hi p hp
  exact (H u hu d hd hg i hi p hp).trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hε)
      (prod_nonneg fun j hj => D.coreWeight_nonneg (d j))) (Nat.cast_nonneg p)) hR)

end ArithmeticSieveData
end LambertDigits.Digits.Foundation.Resonant
