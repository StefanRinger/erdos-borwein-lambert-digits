import LambertDigits.Additive.Model.TDefinitions
import LambertDigits.Additive.Model.TEuler
import LambertDigits.Resonance.ZeroBlocks.Coefficients
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupportDensityFormula
import Mathlib.Data.Nat.Squarefree

/-! # The exact natural density of the source set T

T allows valuations 0, 1, and 2 at the prime 2, and only 0 and 1 at every
other prime. The existing support-density formula and the Euler product
from `TEuler` give density 7 / pi^2 without an additional assumption.
-/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

/-- Local data with exponent bound 2 at 2 and 1 elsewhere. -/
def T_starData : MStarData 2 :=
  { tauData.toStar with
    G := fun p v => if v ≤ (if p = 2 then 2 else 1) then v + 1 else 0
    G_zero := by intro p hp hS; simp
    G_one_active := by
      intro p hp
      by_cases h : p = 2 <;> simp [h]
    G_one_inactive := by
      intro p hp hS hP
      exact (hP hp).elim
    G_growth := by
      intro p hp hS v
      by_cases h : v ≤ (if p = 2 then 2 else 1)
      · rw [if_pos h]
        exact tauData.growth v
      · rw [if_neg h]
        simp only [Nat.cast_zero]
        exact pow_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans
          tauData.toStar.two_le_K) v }

theorem T_localFactor_ne_zero_iff (p v : ℕ) :
    T_starData.localFactor p v ≠ 0 ↔ v ≤ (if p = 2 then 2 else 1) := by
  by_cases h : v ≤ (if p = 2 then 2 else 1)
  · have hv : (v : ℤ) + 1 ≠ 0 := by omega
    simp [MStarData.localFactor, T_starData, MData.toStar, h, hv]
  · simp [MStarData.localFactor, T_starData, MData.toStar, h]

/-- The literal source set is determined by its prime valuations. -/
theorem T_iff_factorization {n : ℕ} (hn : n ≠ 0) :
    T n ↔ ∀ p : ℕ, p.Prime → n.factorization p ≤ (if p = 2 then 2 else 1) := by
  constructor
  · intro hT p hp
    rcases hT with hsf | ⟨r, hrOdd, hrSf, rfl⟩
    · exact (hsf.natFactorization_le_one p).trans (by split_ifs <;> omega)
    · have hr0 : r ≠ 0 := hrSf.ne_zero
      have hr2 : r.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hrOdd.not_two_dvd_nat
      have hfour : (4 : ℕ).factorization = Finsupp.single 2 2 := by
        simpa using (Nat.prime_two.factorization_pow (k := 2))
      rw [Nat.factorization_mul (by decide : (4 : ℕ) ≠ 0) hr0,
        hfour, Finsupp.add_apply]
      by_cases hp2 : p = 2
      · subst p
        simp [hr2]
      · simpa [hp2, Ne.symm hp2] using hrSf.natFactorization_le_one p
  · intro hv
    have h2 : n.factorization 2 ≤ 2 := by simpa using hv 2 Nat.prime_two
    by_cases h21 : n.factorization 2 ≤ 1
    · left
      apply Nat.squarefree_of_factorization_le_one hn
      intro p
      by_cases hp : p.Prime
      · by_cases hp2 : p = 2
        · simpa [hp2] using h21
        · simpa [hp2] using hv p hp
      · simp [Nat.factorization_eq_zero_of_not_prime n hp]
    · have hν2 : n.factorization 2 = 2 := by omega
      right
      refine ⟨ordCompl[2] n, ?_, ?_, ?_⟩
      · apply Nat.not_even_iff_odd.mp
        intro he
        exact Nat.not_dvd_ordCompl Nat.prime_two hn he.two_dvd
      · apply Nat.squarefree_of_factorization_le_one (Nat.ordCompl_pos 2 hn).ne'
        intro p
        rw [Nat.factorization_ordCompl]
        by_cases hp2 : p = 2
        · subst p
          simp
        · rw [Finsupp.erase_ne hp2]
          by_cases hp : p.Prime
          · simpa [hp2] using hv p hp
          · simp [Nat.factorization_eq_zero_of_not_prime n hp]
      · have he := Nat.ordProj_mul_ordCompl_eq_self n 2
        simpa only [hν2, Nat.reducePow] using he.symm

theorem T_star_support {n : ℕ} (hn : n ≠ 0) :
    T_starData.coeff n ≠ 0 ↔ T n := by
  rw [MStarData.coeff_ne_zero_iff, T_iff_factorization hn]
  simp only [T_localFactor_ne_zero_iff]

private theorem tsum_powers_le (q : ℝ) (j : ℕ) :
    (∑' v : ℕ, if v ≤ j then q ^ v else 0) = ∑ v ∈ range (j + 1), q ^ v := by
  calc
    _ = ∑ v ∈ range (j + 1), if v ≤ j then q ^ v else 0 := by
      apply tsum_eq_sum
      intro v hv
      have hv' : ¬ v ≤ j := by simpa only [mem_range, Nat.lt_succ_iff] using hv
      exact if_neg hv'
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      exact if_pos (by simpa only [mem_range, Nat.lt_succ_iff] using hv)

theorem T_localSupportFactor (p : ℕ) :
    localSupportFactor T_starData p = T_eulerFactor p := by
  unfold localSupportFactor
  simp_rw [T_localFactor_ne_zero_iff]
  rw [tsum_powers_le]
  by_cases hp : p = 2
  · subst p
    norm_num [T_eulerFactor, Finset.sum_range_succ]
  · simp [T_eulerFactor, hp, Finset.sum_range_succ]
    ring

theorem T_eulerSupportDensity :
    eulerSupportDensity T_starData = 7 / Real.pi ^ 2 := by
  unfold eulerSupportDensity
  simp_rw [T_localSupportFactor]
  exact T_euler_hasProd.tprod_eq

theorem Tcount_supportProportion (N : ℕ) :
    (Tcount N : ℝ) / N = supportProportion T_starData.coeff N := by
  have hf : (Icc 1 N).filter T =
      (Ioc 0 N).filter (fun n => T_starData.coeff n ≠ 0) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨hn, hN⟩, hT⟩
      exact ⟨⟨by omega, hN⟩, (T_star_support (by omega)).mpr hT⟩
    · rintro ⟨⟨hn, hN⟩, hc⟩
      exact ⟨⟨by omega, hN⟩, (T_star_support (by omega)).mp hc⟩
  rw [Tcount, hf]
  rfl

/-- The exact natural density 7/pi^2 from Component 3 of Theorem.
-/
theorem Tcount_tendsto :
    Tendsto (fun N : ℕ => (Tcount N : ℝ) / N) atTop (𝓝 (7 / Real.pi ^ 2)) := by
  have ht : Tendsto (supportProportion T_starData.coeff) atTop
      (𝓝 (eulerSupportDensity T_starData)) :=
    supportProportion_tendsto_euler T_starData (fun _ _ => rfl)
  have he : supportProportion T_starData.coeff =
      (fun N : ℕ => (Tcount N : ℝ) / N) := by
    funext N
    exact (Tcount_supportProportion N).symm
  rw [he, T_eulerSupportDensity] at ht
  exact ht

#print axioms T_iff_factorization
#print axioms T_eulerSupportDensity
#print axioms Tcount_tendsto

end LambertDigits.Additive.Model
