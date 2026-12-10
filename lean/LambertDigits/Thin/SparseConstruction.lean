import LambertDigits.Thin.Foundations
import LambertDigits.Thin.Counting
import Mathlib.Algebra.GCDMonoid.Finset

/-! # The actual construction in Lemma

The lcm and the least remaining support element are defined concretely.
All selection variables are integers. `allowedSigma` is a finite set
depending on N; no independence from N is asserted.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

def supportPrefix (c : ℕ → ℤ) (K : ℕ) : Finset ℕ :=
  (Icc 1 K).filter fun a => c a ≠ 0

def supportLcm (c : ℕ → ℤ) (K : ℕ) : ℕ := (supportPrefix c K).lcm id

def residualSupport (c : ℕ → ℤ) (M : ℕ) : Set ℕ :=
  {a | 0 < a ∧ c a ≠ 0 ∧ ¬ a ∣ M}

def residualMinimum (c : ℕ → ℤ) (K : ℕ) : ℕ :=
  sInf (residualSupport c (supportLcm c K))

theorem supportLcm_pos (c : ℕ → ℤ) (K : ℕ) : 0 < supportLcm c K := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro a ha
  have h := (mem_Icc.mp (mem_filter.mp ha).1).1
  dsimp
  omega

theorem dvd_supportLcm {c : ℕ → ℤ} {K a : ℕ}
    (ha : 1 ≤ a) (haK : a ≤ K) (hc : c a ≠ 0) : a ∣ supportLcm c K :=
  dvd_lcm (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, haK⟩, hc⟩)

theorem residualSupport_infinite {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) {M : ℕ} (hM : 0 < M) :
    (residualSupport c M).Infinite := by
  have hdiv : {a : ℕ | a ∣ M}.Finite := by
    have he : {a : ℕ | a ∣ M} = (M.divisors : Set ℕ) := by
      ext a
      simp [Nat.mem_divisors, hM.ne']
    rw [he]
    exact M.divisors.finite_toSet
  have hi := (positiveSupport_infinite hinf).diff hdiv
  convert hi using 1
  ext a
  simp only [residualSupport, positiveSupport, Set.mem_setOf_eq, Set.mem_diff]
  tauto

theorem residualMinimum_mem {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) (K : ℕ) :
    residualMinimum c K ∈ residualSupport c (supportLcm c K) :=
  Nat.sInf_mem (residualSupport_infinite hinf (supportLcm_pos c K)).nonempty

theorem residualMinimum_pos {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) (K : ℕ) : 0 < residualMinimum c K :=
  (residualMinimum_mem hinf K).1

theorem residualMinimum_gt {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) (K : ℕ) : K < residualMinimum c K := by
  obtain ⟨hb, hcb, hbM⟩ := residualMinimum_mem hinf K
  by_contra h
  exact hbM (dvd_supportLcm hb (by omega) hcb)

theorem residualMinimum_le {c : ℕ → ℤ} {K a : ℕ}
    (ha : a ∈ residualSupport c (supportLcm c K)) : residualMinimum c K ≤ a :=
  Nat.sInf_le ha

theorem residual_not_dvd_minimum {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) {K a : ℕ}
    (ha : a ∈ residualSupport c (supportLcm c K)) (hab : a ≠ residualMinimum c K) :
    ¬ a ∣ residualMinimum c K := by
  intro hd
  have hle := Nat.le_of_dvd (residualMinimum_pos hinf K) hd
  exact hab (le_antisymm hle (residualMinimum_le ha))

theorem residualMinimum_tendsto {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) :
    Tendsto (residualMinimum c) atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro K
  exact (residualMinimum_gt hinf K).le

def smallPrimes (z : ℕ) : Finset ℕ := (range (z + 1)).filter Nat.Prime

def smallPrimeProduct (z : ℕ) : ℕ := ∏ p ∈ smallPrimes z, p

/-- The paper's factor ψ(a), with small-prime cutoff z. -/
def smallPrimeWeight (z a : ℕ) : ℝ :=
  ∏ p ∈ (smallPrimes z).filter (fun p => p ∣ a), (p : ℝ) / ((p : ℝ) - 1)

@[simp] theorem mem_smallPrimes {z p : ℕ} : p ∈ smallPrimes z ↔ p.Prime ∧ p ≤ z := by
  simp only [smallPrimes, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]

theorem smallPrimeProduct_pos (z : ℕ) : 0 < smallPrimeProduct z := by
  apply prod_pos
  intro p hp
  exact (mem_smallPrimes.mp hp).1.pos

theorem dvd_smallPrimeProduct {z p : ℕ} (hp : p ∈ smallPrimes z) :
    p ∣ smallPrimeProduct z := dvd_prod_of_mem (fun p : ℕ => p) hp

/-- The finite selection sets consist of integers, as in the paper. -/
def unitResidueSample (M P : ℕ) : Finset ℤ :=
  (Ico 0 ((M : ℤ) * P)).filter fun r => Int.gcd r P = 1

def sparsePosition (b M P : ℕ) (m₀ t : ℤ) : ℤ :=
  (b : ℤ) * (m₀ + (M : ℤ) * P * t)

def sparseNextPosition (M P : ℕ) (N σ t' : ℤ) : ℤ :=
  N + (M : ℤ) * (σ + (P : ℤ) * t')

/-- The selection set for σ is specified anew for every previously chosen N. -/
def allowedSigma (M z : ℕ) (N : ℤ) : Finset ℤ :=
  (Ico 0 (smallPrimeProduct z : ℤ)).filter fun σ =>
    ∀ p ∈ smallPrimes z,
      (p : ℤ) ^ (M.factorization p) ∣ N →
        ¬ (p : ℤ) ^ (M.factorization p + 1) ∣ N + (M : ℤ) * σ

/-- (K1), without any probabilistic hypothesis. -/
theorem sparseNextPosition_modEq (M P : ℕ) (N σ t' : ℤ) :
    sparseNextPosition M P N σ t' ≡ N [ZMOD (M : ℤ)] := by
  unfold sparseNextPosition
  simpa only [add_zero] using Int.ModEq.add_left N
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (M : ℤ) (σ + (P : ℤ) * t')))

theorem sparsePosition_dvd (b M P : ℕ) (m₀ t : ℤ) :
    (b : ℤ) ∣ sparsePosition b M P m₀ t := dvd_mul_right _ _

/-- (K2) in the equivalent nondivisibility form, including k_p = 0. -/
theorem sparseNextPosition_not_dvd_primePower {M z p : ℕ} (hM : 0 < M)
    {N σ t' : ℤ} (hσ : σ ∈ allowedSigma M z N) (hp : p ∈ smallPrimes z) :
    ¬ (p : ℤ) ^ (M.factorization p + 1) ∣
      sparseNextPosition M (smallPrimeProduct z) N σ t' := by
  let k := M.factorization p
  have hpm : p ^ k ∣ M := (mem_smallPrimes.mp hp).1.pow_dvd_iff_le_factorization hM.ne' |>.mpr le_rfl
  have hpP : p ∣ smallPrimeProduct z := dvd_smallPrimeProduct hp
  have hpmP : p ^ (k + 1) ∣ M * smallPrimeProduct z := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul hpm hpP
  have hpmZ : (p : ℤ) ^ k ∣ (M : ℤ) := by exact_mod_cast hpm
  have hpmPZ : (p : ℤ) ^ (k + 1) ∣ (M : ℤ) * smallPrimeProduct z := by exact_mod_cast hpmP
  intro hbad
  have hshift : (p : ℤ) ^ (k + 1) ∣ (M : ℤ) * smallPrimeProduct z * t' :=
    dvd_mul_of_dvd_left hpmPZ t'
  have hcenter : (p : ℤ) ^ (k + 1) ∣ N + (M : ℤ) * σ := by
    have h := Int.dvd_sub hbad hshift
    convert h using 1 <;> simp only [sparseNextPosition] <;> ring
  have hlow : (p : ℤ) ^ k ∣ N + (M : ℤ) * σ :=
    (pow_dvd_pow _ (by omega : k ≤ k + 1)).trans hcenter
  have hN : (p : ℤ) ^ k ∣ N := by
    simpa only [add_sub_cancel_right] using Int.dvd_sub hlow (dvd_mul_of_dvd_left hpmZ σ)
  exact (mem_filter.mp hσ).2 p hp hN hcenter

/-- (K3): elementary upper and lower coordinate bounds before the window lengths. -/
theorem sparse_position_bounds {b M P T : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (hP : 1 ≤ P) (hT : 1 ≤ T) {m₀ t σ t' : ℤ}
    (hm₀ : m₀ ∈ Ico 0 ((M : ℤ) * P)) (ht : t ∈ Icc 1 (T : ℤ))
    (hσ : σ ∈ Ico 0 (P : ℤ)) (ht' : t' ∈ Icc 1 (T : ℤ)) :
    (b : ℤ) ≤ sparsePosition b M P m₀ t ∧
    sparsePosition b M P m₀ t ≤ 2 * (b : ℤ) * M * P * T ∧
    sparsePosition b M P m₀ t ≤
      sparseNextPosition M P (sparsePosition b M P m₀ t) σ t' ∧
    sparseNextPosition M P (sparsePosition b M P m₀ t) σ t' ≤
      4 * (b : ℤ) * M * P * T := by
  obtain ⟨hm0, hmMP⟩ := mem_Ico.mp hm₀
  obtain ⟨ht1, htT⟩ := mem_Icc.mp ht
  obtain ⟨hs0, hsP⟩ := mem_Ico.mp hσ
  obtain ⟨ht'1, ht'T⟩ := mem_Icc.mp ht'
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hMZ : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hPZ : (1 : ℤ) ≤ P := by exact_mod_cast hP
  have hTZ : (1 : ℤ) ≤ T := by exact_mod_cast hT
  push_cast at hmMP
  have hMP : (1 : ℤ) ≤ (M : ℤ) * P := by nlinarith
  have hMPt : (M : ℤ) * P ≤ (M : ℤ) * P * t := le_mul_of_one_le_right (by positivity) ht1
  have hMPtT : (M : ℤ) * P * t ≤ (M : ℤ) * P * T :=
    mul_le_mul_of_nonneg_left htT (by positivity)
  have hMPT : (M : ℤ) * P ≤ (M : ℤ) * P * T := le_mul_of_one_le_right (by positivity) hTZ
  have hpt' : (P : ℤ) * t' ≤ (P : ℤ) * T := mul_le_mul_of_nonneg_left ht'T (by positivity)
  have hpt : (P : ℤ) ≤ (P : ℤ) * T := le_mul_of_one_le_right (by positivity) hTZ
  have hm : 1 ≤ m₀ + (M : ℤ) * P * t := by omega
  have hm' : m₀ + (M : ℤ) * P * t ≤ 2 * (M : ℤ) * P * T := by nlinarith
  have hnlo := mul_le_mul_of_nonneg_left hm (show (0 : ℤ) ≤ b by omega)
  have hnhi := mul_le_mul_of_nonneg_left hm' (show (0 : ℤ) ≤ b by omega)
  have hshift : 0 ≤ (M : ℤ) * (σ + (P : ℤ) * t') := by positivity
  have hshiftHi : (M : ℤ) * (σ + (P : ℤ) * t') ≤ 2 * (M : ℤ) * P * T := by
    have h := mul_le_mul_of_nonneg_left (show σ + (P : ℤ) * t' ≤ 2 * (P : ℤ) * T by nlinarith)
      (show (0 : ℤ) ≤ M by omega)
    nlinarith [h]
  have hscale : 2 * (M : ℤ) * P * T ≤ 2 * (b : ℤ) * M * P * T := by
    nlinarith [mul_le_mul_of_nonneg_right hbZ (show (0 : ℤ) ≤ 2 * (M : ℤ) * P * T by positivity)]
  dsimp [sparsePosition, sparseNextPosition]
  constructor
  · simpa using hnlo
  constructor
  · nlinarith [hnhi]
  constructor
  · linarith
  · nlinarith [hnhi]

end LambertDigits.Thin
