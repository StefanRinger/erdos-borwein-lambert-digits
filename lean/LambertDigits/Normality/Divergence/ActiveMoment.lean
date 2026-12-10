import LambertDigits.Normality.Divergence.Class
import LambertDigits.Normality.Divergence.ActiveProfile
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Paper: tail:eta, the specified common tail exponent.
-/
def MStarDataDiv.tailExponent {a : ℕ} (d : MStarDataDiv a) : ℝ :=
  Real.log (3 / 2) / Real.log d.K

/-- Paper: tail:eta, the specified common tail exponent.
-/
theorem MStarDataDiv.tailExponent_pos {a : ℕ} (d : MStarDataDiv a) :
    0 < d.tailExponent := by
  have hK : 1 < d.K := by linarith [d.two_le_K]
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos hK)

/-- Paper: tail:eta, the specified common tail exponent.
-/
theorem MStarDataDiv.tailExponent_le_one {a : ℕ} (d : MStarDataDiv a) :
    d.tailExponent ≤ 1 := by
  have hK : 1 < d.K := by linarith [d.two_le_K]
  unfold MStarDataDiv.tailExponent
  apply (div_le_one (Real.log_pos hK)).mpr
  exact Real.log_le_log (by norm_num) (by linarith [d.two_le_K])

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem MStarDataDiv.growth_rpow_tailExponent {a : ℕ}
    (d : MStarDataDiv a) (v : ℕ) :
    (d.K ^ v) ^ d.tailExponent = (3 / 2 : ℝ) ^ v := by
  have hK0 : 0 < d.K := by linarith [d.two_le_K]
  have hK1 : d.K ≠ 1 := by linarith [d.two_le_K]
  have hnorm : d.K ^ d.tailExponent = (3 / 2 : ℝ) := by
    simpa only [MStarDataDiv.tailExponent, Real.logb] using
      Real.rpow_logb hK0 hK1 (by norm_num : (0 : ℝ) < 3 / 2)
  rw [← Real.rpow_natCast_mul hK0.le, mul_comm (v : ℝ) d.tailExponent,
    Real.rpow_mul_natCast hK0.le, hnorm]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem MStarDataDiv.ordinaryMoment_le_activeWeight {a : ℕ}
    (d : MStarDataDiv a) {p : ℕ} (hp : p.Prime) (hpS : p ∉ d.S₀)
    (v : ℕ) :
    (d.G p v : ℝ) ^ d.tailExponent ≤
      activeWeight ((d.S₀ : Set ℕ) ∪ d.P₀) p v := by
  have hgrow : (d.G p v : ℝ) ^ d.tailExponent ≤ (3 / 2 : ℝ) ^ v := by
    calc
      _ ≤ (d.K ^ v) ^ d.tailExponent :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (d.G_growth p hp hpS v)
          d.tailExponent_pos.le
      _ = _ := d.growth_rpow_tailExponent v
  by_cases hv0 : v = 0
  · subst v
    simp [d.G_zero p hp hpS]
  by_cases hv1 : v = 1
  · subst v
    by_cases hpP : p ∈ d.P₀
    · simpa [activeWeight, hpP] using hgrow
    · simp [activeWeight, hpS, hpP, d.G_one_inactive p hp hpS hpP]
  · simpa only [activeWeight, if_neg hv0, if_neg hv1] using hgrow

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem MStarDataDiv.exceptionalMoment_le_activeWeight {a : ℕ}
    (d : MStarDataDiv a) {p : ℕ} (hpS : p ∈ d.S₀) (v : ℕ) :
    |(d.H p v : ℝ)| ^ d.tailExponent ≤
      (d.C p) ^ d.tailExponent *
        activeWeight ((d.S₀ : Set ℕ) ∪ d.P₀) p v := by
  have hC : 0 ≤ d.C p := le_trans (by norm_num) (d.one_le_C p hpS)
  have hK : 0 ≤ d.K := by linarith [d.two_le_K]
  have hweight : activeWeight ((d.S₀ : Set ℕ) ∪ d.P₀) p v =
      (3 / 2 : ℝ) ^ v := by
    by_cases hv0 : v = 0
    · simp [hv0]
    by_cases hv1 : v = 1
    · simp [hv1, activeWeight, hpS]
    · simp only [activeWeight, if_neg hv0, if_neg hv1]
  calc
    _ ≤ (d.C p * d.K ^ v) ^ d.tailExponent :=
      Real.rpow_le_rpow (abs_nonneg _) (d.H_growth p hpS v)
        d.tailExponent_pos.le
    _ = (d.C p) ^ d.tailExponent * (3 / 2 : ℝ) ^ v := by
      rw [Real.mul_rpow hC (pow_nonneg hK v), d.growth_rpow_tailExponent]
    _ = _ := by rw [hweight]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem factorizationProduct_split (S : Finset ℕ) (n : ℕ)
    (W : ℕ → ℕ → ℝ) (hW0 : ∀ p, W p 0 = 1) :
    (∏ p ∈ S, W p (n.factorization p)) *
      (∏ p ∈ n.factorization.support \ S, W p (n.factorization p)) =
      ∏ p ∈ n.factorization.support, W p (n.factorization p) := by
  have hsmall : (∏ p ∈ S ∩ n.factorization.support, W p (n.factorization p)) =
      ∏ p ∈ S, W p (n.factorization p) := by
    apply prod_subset inter_subset_left
    intro p hp hnp
    have hn : p ∉ n.factorization.support := by
      intro h
      exact hnp (mem_inter.mpr ⟨hp, h⟩)
    rw [Finsupp.notMem_support_iff.mp hn, hW0]
  rw [← hsmall, inter_comm]
  exact prod_inter_mul_prod_sdiff _ _ _

/-- Paper: lem:active-mean (Lemma F.4), the actual unnormalized data. -/
theorem coefficientMoment_le_activeProfile {a : ℕ}
    (d : MStarDataDiv a) {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ^ (Real.log (3 / 2) / Real.log d.K) ≤
      (∏ p ∈ d.S₀, d.C p) ^ (Real.log (3 / 2) / Real.log d.K) *
        primeProfile (activeWeight ((d.S₀ : Set ℕ) ∪ d.P₀)) n := by
  let W := activeWeight ((d.S₀ : Set ℕ) ∪ d.P₀)
  have hC : ∀ p ∈ d.S₀, 0 ≤ d.C p :=
    fun p hp => le_trans (by norm_num) (d.one_le_C p hp)
  have hc : |(d.coeff n : ℝ)| =
      (∏ p ∈ d.S₀, |(d.H p (n.factorization p) : ℝ)|) *
        (∏ p ∈ n.factorization.support \ d.S₀,
          (d.G p (n.factorization p) : ℝ)) := by
    simp [MStarDataDiv.coeff, abs_mul, Finset.abs_prod]
  have hH : (∏ p ∈ d.S₀,
      |(d.H p (n.factorization p) : ℝ)| ^ d.tailExponent) ≤
      (∏ p ∈ d.S₀, (d.C p) ^ d.tailExponent) *
        (∏ p ∈ d.S₀, W p (n.factorization p)) := by
    calc
      _ ≤ ∏ p ∈ d.S₀, (d.C p) ^ d.tailExponent *
          W p (n.factorization p) := by
        apply prod_le_prod₀
        · intro p _
          exact Real.rpow_nonneg (abs_nonneg _) _
        · intro p hp
          exact d.exceptionalMoment_le_activeWeight hp _
      _ = _ := prod_mul_distrib
  have hG : (∏ p ∈ n.factorization.support \ d.S₀,
      (d.G p (n.factorization p) : ℝ) ^ d.tailExponent) ≤
      ∏ p ∈ n.factorization.support \ d.S₀, W p (n.factorization p) := by
    apply prod_le_prod₀
    · intro p _
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors
        (by simpa only [Nat.support_factorization] using (mem_sdiff.mp hp).1)
      exact d.ordinaryMoment_le_activeWeight hpp (mem_sdiff.mp hp).2 _
  change |(d.coeff n : ℝ)| ^ d.tailExponent ≤
    (∏ p ∈ d.S₀, d.C p) ^ d.tailExponent * primeProfile W n
  rw [hc, Real.mul_rpow
      (prod_nonneg (fun _ _ => abs_nonneg _))
      (prod_nonneg (fun _ _ => Nat.cast_nonneg _)),
    ← Real.finsetProd_rpow _ _ (fun _ _ => abs_nonneg _),
    ← Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  calc
    _ ≤ ((∏ p ∈ d.S₀, (d.C p) ^ d.tailExponent) *
          (∏ p ∈ d.S₀, W p (n.factorization p))) *
        (∏ p ∈ n.factorization.support \ d.S₀, W p (n.factorization p)) :=
      mul_le_mul hH hG
        (prod_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg
          (prod_nonneg (fun p hp => Real.rpow_nonneg (hC p hp) _))
          (prod_nonneg (fun p _ => activeWeight_nonneg _ p _)))
    _ = _ := by
      rw [mul_assoc, factorizationProduct_split d.S₀ n W
        (activeWeight_zero _), Real.finsetProd_rpow _ _ hC,
        primeProfile_apply_ne_zero _ (Nat.ne_of_gt hn)]
      rfl

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.MStarDataDiv.tailExponent_pos
#print axioms LambertDigits.Normality.Divergence.MStarDataDiv.tailExponent_pos
#check LambertDigits.Normality.Divergence.MStarDataDiv.tailExponent_le_one
#print axioms LambertDigits.Normality.Divergence.MStarDataDiv.tailExponent_le_one
#check LambertDigits.Normality.Divergence.MStarDataDiv.growth_rpow_tailExponent
#print axioms LambertDigits.Normality.Divergence.MStarDataDiv.growth_rpow_tailExponent
#check LambertDigits.Normality.Divergence.MStarDataDiv.ordinaryMoment_le_activeWeight
#print axioms LambertDigits.Normality.Divergence.MStarDataDiv.ordinaryMoment_le_activeWeight
#check LambertDigits.Normality.Divergence.MStarDataDiv.exceptionalMoment_le_activeWeight
#print axioms LambertDigits.Normality.Divergence.MStarDataDiv.exceptionalMoment_le_activeWeight
#check LambertDigits.Normality.Divergence.factorizationProduct_split
#print axioms LambertDigits.Normality.Divergence.factorizationProduct_split
#check LambertDigits.Normality.Divergence.coefficientMoment_le_activeProfile
#print axioms LambertDigits.Normality.Divergence.coefficientMoment_le_activeProfile
