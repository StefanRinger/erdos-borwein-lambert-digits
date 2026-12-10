import LambertDigits.Foundations.Entropy.RoughnessChain
import LambertDigits.Foundations.Entropy.FrameworkParameter
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semifield

/-! Profile-independent ceiling-source estimates. -/
noncomputable section
open Finset Real
open scoped Classical
namespace LambertDigits.Profiles.Adaptive.PositiveCandidates
open LambertDigits.Foundations.Entropy.Roughness

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
def ceilingIndex (d n : ℕ) : ℕ := ⌈(n : ℝ) / d⌉₊

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
def ceilingBlockNat (d : ℕ) (p : ℕ × Fin d) : ℕ := d * p.1 - p.2.val

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem ceilingBlockNatPositive {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (r : Fin d) :
    0 < ceilingBlockNat d (m,r) := by
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm
  have hr := r.isLt
  dsimp [ceilingBlockNat]
  omega

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem ceilingIndexOfBlock {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (r : Fin d) :
    ceilingIndex d (ceilingBlockNat d (m,r)) = m := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm
  have hrle : r.val ≤ d*m := (Nat.le_of_lt r.isLt).trans hdm
  have hrR : (r.val : ℝ) < d := by exact_mod_cast r.isLt
  unfold ceilingIndex ceilingBlockNat
  apply (Nat.ceil_eq_iff hm.ne').mpr
  rw [Nat.cast_sub hrle, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  constructor
  · rw [lt_div_iff₀ hdR]
    nlinarith
  · rw [div_le_iff₀ hdR]
    have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
    nlinarith

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem ceilingBlockInjective {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    Set.InjOn (ceilingBlockNat d) (↑((Ioc a b) ×ˢ (univ : Finset (Fin d))) : Set (ℕ × Fin d)) := by
  rintro ⟨m,r⟩ hm ⟨n,s⟩ hn h
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp (mem_product.mp hm).1).1
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp (mem_product.mp hn).1).1
  have hmn := congrArg (ceilingIndex d) h
  rw [ceilingIndexOfBlock hd hm0, ceilingIndexOfBlock hd hn0] at hmn
  subst n
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm0
  have hrs : r = s := by
    apply Fin.ext
    have hr := r.isLt
    have hs := s.isLt
    dsimp [ceilingBlockNat] at h
    omega
  subst s
  rfl

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem ceilingBlocksImage {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    (((Ioc a b) ×ˢ (univ : Finset (Fin d))).image (ceilingBlockNat d)) = Ioc (d*a) (d*b) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  ext n
  constructor
  · intro hn
    obtain ⟨⟨m,r⟩, hp, rfl⟩ := mem_image.mp hn
    have hm := mem_Ioc.mp (mem_product.mp hp).1
    have hr := r.isLt
    have hdam : d*a+d ≤ d*m := by
      simpa only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left d (Nat.succ_le_of_lt hm.1)
    have hdmb : d*m ≤ d*b := Nat.mul_le_mul_left d hm.2
    exact mem_Ioc.mpr ⟨by dsimp [ceilingBlockNat]; omega, by dsimp [ceilingBlockNat]; omega⟩
  · intro hn
    have hn' := mem_Ioc.mp hn
    let m := ceilingIndex d n
    have hm : a < m ∧ m ≤ b := by
      constructor
      · apply Nat.lt_ceil.mpr
        rw [lt_div_iff₀ hdR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hn'.1 : a*d < n)
      · apply Nat.ceil_le.mpr
        rw [div_le_iff₀ hdR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hn'.2 : n ≤ b*d)
    have hndm : n ≤ d*m := by
      have hc := Nat.le_ceil ((n : ℝ)/d)
      have hmul := (div_le_iff₀ hdR).mp hc
      dsimp [m, ceilingIndex]
      exact_mod_cast (by nlinarith : (n : ℝ) ≤ d * ⌈(n : ℝ)/d⌉₊)
    have hdmlt : d*m < n+d := by
      have hc := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hdR.le)
      have hmul := mul_lt_mul_of_pos_right hc hdR
      have hcancel := div_mul_cancel₀ (n : ℝ) hdR.ne'
      have hr : (d : ℝ) * m < n+d := by
        dsimp [m, ceilingIndex]
        nlinarith
      exact_mod_cast hr
    let r : Fin d := ⟨d*m-n, by omega⟩
    apply mem_image.mpr
    refine ⟨(m,r), mem_product.mpr ⟨mem_Ioc.mpr hm, mem_univ _⟩, ?_⟩
    dsimp [ceilingBlockNat, r]
    omega

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem sumCeilingBlocks {d : ℕ} (hd : 0 < d) (a b : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Ioc (d*a) (d*b), F (ceilingIndex d n)) =
      d * ∑ m ∈ Ioc a b, F m := by
  rw [← ceilingBlocksImage hd, sum_image (ceilingBlockInjective hd a b), sum_product]
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hm).1
  simp only [ceilingIndexOfBlock hd hm0, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem sumPeriodicBlock (Q : ℕ) (f : ℕ → ℝ)
    (hperiod : ∀ n, f (n + Q) = f n) (j : ℕ) :
    (∑ a ∈ range Q, f (a + j)) = ∑ a ∈ range Q, f a := by
  induction j with
  | zero => simp
  | succ j ih =>
      have h0 := sum_range_succ (fun a => f (a + j)) Q
      have h1 := sum_range_succ' (fun a => f (a + j)) Q
      have he : (fun a => f ((a + 1) + j)) = fun a => f (a + (j + 1)) := by
        funext a
        congr 1
        omega
      rw [he] at h1
      have hp : f (Q + j) = f j := by simpa only [Nat.add_comm] using hperiod j
      simp only [Nat.zero_add, hp] at h0 h1
      linarith

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem roughAtCongrModEq (P : Finset ℕ) {q x y : ℕ}
    (hP : ∀ p ∈ P, p ∣ q) (h : Nat.ModEq q x y) :
    roughAt P x ↔ roughAt P y := by
  unfold roughAt
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact not_congr (h.dvd_iff (hP p hp))

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem roughProgressionCountMod (P H : Finset ℕ) {q : ℕ}
    (hP : ∀ p ∈ P, p ∣ q) (stride n : ℕ) :
    roughProgressionCount P H stride (n%q) = roughProgressionCount P H stride n := by
  unfold roughProgressionCount
  congr 1
  apply filter_congr
  intro h _
  exact roughAtCongrModEq P hP ((Nat.mod_modEq n q).add_right (stride*h))

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem sumIocZeroEqRange {q : ℕ} (F : ℕ → ℝ) (hF : F q = F 0) :
    (∑ n ∈ Ioc 0 q, F n) = ∑ n ∈ range q, F n := by
  have he : insert 0 (Ioc 0 q) = range (q+1) := by
    ext n
    simp only [mem_insert, mem_Ioc, mem_range]
    omega
  have hs := congrArg (fun S : Finset ℕ => ∑ n ∈ S, F n) he
  rw [sum_insert (by simp : 0 ∉ Ioc 0 q), sum_range_succ, hF] at hs
  linarith

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem ceilingIndexMul {d : ℕ} (hd : 0 < d) (q : ℕ) :
    ceilingIndex d (d*q) = q := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [ceilingIndex, Nat.cast_mul, hdR]

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem meanCeilingSource {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (F : ℕ → ℝ) (hF : F q = F 0) :
    (∑ s ∈ range (d*q), F (ceilingIndex d s))/(d*q : ℕ) =
      (∑ n ∈ range q, F n)/(q : ℝ) := by
  have hFceil : F (ceilingIndex d (d*q)) = F (ceilingIndex d 0) := by
    rw [ceilingIndexMul hd]
    simpa only [ceilingIndex, Nat.cast_zero, zero_div, Nat.ceil_zero] using hF
  have hs := sumCeilingBlocks hd 0 q F
  simp only [Nat.mul_zero] at hs
  rw [sumIocZeroEqRange _ hFceil, sumIocZeroEqRange F hF] at hs
  rw [hs, Nat.cast_mul]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  exact mul_div_mul_left _ _ hdR

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem roughProgressionCountPeriodic (P H : Finset ℕ) {q : ℕ}
    (hP : ∀ p ∈ P, p ∣ q) (stride n : ℕ) :
    roughProgressionCount P H stride (n+q) = roughProgressionCount P H stride n := by
  unfold roughProgressionCount
  congr 1
  apply filter_congr
  intro j _
  apply roughAtCongrModEq P hP
  exact (show Nat.ModEq q (n+q) n by simp [Nat.ModEq]).add_right (stride*j)

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem meanRoughCeilingLaw {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (P H : Finset ℕ) (hP : ∀ p ∈ P, p ∣ q) (origin : ℕ) (F : ℕ → ℝ) :
    (∑ s ∈ range (d*q), F (roughProgressionCount P H 1
      (ceilingIndex d s+origin)))/(d*q : ℕ) =
      (∑ n ∈ range q, F (roughProgressionCount P H 1 n))/(q : ℝ) := by
  have hperiod (n : ℕ) :
      F (roughProgressionCount P H 1 (n+q)) = F (roughProgressionCount P H 1 n) :=
    congrArg F (roughProgressionCountPeriodic P H hP 1 n)
  have hends : F (roughProgressionCount P H 1 (q+origin)) =
      F (roughProgressionCount P H 1 (0+origin)) := by
    simpa only [Nat.add_comm q origin, Nat.zero_add] using hperiod origin
  rw [meanCeilingSource hd hq
    (fun n => F (roughProgressionCount P H 1 (n+origin))) hends]
  congr 1
  exact sumPeriodicBlock q (fun n => F (roughProgressionCount P H 1 n)) hperiod origin

/-- Paper: prop:positive (Proposition F.32), exact complete ceiling-source law.
-/
theorem roughCeilingVariance {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ q)
    (origin K : ℕ) :
    (∑ s ∈ range (d*q),
      ((roughProgressionCount P (range K) 1 (ceilingIndex d s+origin) : ℝ)-
        K*rho P)^2)/(d*q : ℕ) ≤ K*rho P := by
  have hpq (p : ℕ) (hp : p ∈ P) : p ∣ q :=
    (dvd_prod_of_mem (fun p : ℕ => p) hp).trans hprod
  rw [meanRoughCeilingLaw hd hq P (range K) hpq origin
    (fun k => ((k : ℝ)-K*rho P)^2)]
  exact chain_variance hq P hP hprod K

end LambertDigits.Profiles.Adaptive.PositiveCandidates

#print axioms LambertDigits.Profiles.Adaptive.PositiveCandidates.meanRoughCeilingLaw
#print axioms LambertDigits.Profiles.Adaptive.PositiveCandidates.roughCeilingVariance
