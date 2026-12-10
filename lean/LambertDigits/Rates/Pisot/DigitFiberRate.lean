import LambertDigits.Rates.Pisot.DigitFiberEntropy

/-! # An explicit logarithmic cost for the actual digit fibers

This fixed-grid constant is an alternative to a sharper geometric constant. The bound is finite and has the same logarithmic
dependence on the word length.
-/
noncomputable section
open Finset Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Averages.MatrixCore
open scoped Classical Topology Matrix
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false

def digitGridSize {β : ℝ} (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β) (J : ℕ) : ℕ :=
  ⌈(J:ℝ)*(‖powerVector (pisotDegree β) β‖+D.bound)+1⌉₊+1

theorem digitGridSize_pos {β : ℝ} (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β) (J : ℕ) :
    0<digitGridSize hβ D J := Nat.succ_pos _

theorem digitGridSize_small {β : ℝ} (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β) (J : ℕ) (hJ : 0<J) :
    (‖powerVector (pisotDegree β) β‖+D.bound)/(digitGridSize hβ D J:ℝ)<1/(J:ℝ) := by
  have hK : (0:ℝ)<digitGridSize hβ D J := Nat.cast_pos.mpr (digitGridSize_pos hβ D J)
  have hJr : (0:ℝ)<J := Nat.cast_pos.mpr hJ
  have hh := Nat.le_ceil ((J:ℝ)*(‖powerVector (pisotDegree β) β‖+D.bound)+1)
  apply (div_lt_div_iff₀ hK hJr).mpr
  simp only [digitGridSize,Nat.cast_add,Nat.cast_one]
  nlinarith

def digitFiberConstant {β : ℝ} (hβ : IsPisot β) (K : ℕ) : ℕ :=
  ((⌊2*(K:ℝ)*endpointRadius hβ⌋₊+1)^(pisotDegree β)*(K+1))*(pisotDegree β+1)

def digitFiberRateConstant {β : ℝ} (hβ : IsPisot β) (K : ℕ) : ℝ :=
  (logb 2 (digitFiberConstant hβ K)+(pisotDegree β:ℝ)*logb 2 (2*(pisotDegree β:ℝ)+1)+
    (pisotDegree β:ℝ))/log 2

theorem digitFiberConstant_pos {β : ℝ} (hβ : IsPisot β) (K : ℕ) :
    0<digitFiberConstant hβ K := by unfold digitFiberConstant; positivity

/-- The finite fiber entropy cost is bounded by an explicit multiple of
`log(r+1)` for every positive length. -/
theorem digitFiberCapacity_logb_le {β : ℝ} (hβ : IsPisot β) (K : ℕ)
    {r : ℕ} (hr : 1≤r) :
    logb 2 (digitFiberCapacity hβ K r)≤
      digitFiberRateConstant hβ K*log ((r:ℝ)+1) := by
  let q := pisotDegree β
  let C := digitFiberConstant hβ K
  have hC : (0:ℝ)<C := Nat.cast_pos.mpr (digitFiberConstant_pos hβ K)
  have hC1 : (1:ℝ)≤C := by exact_mod_cast (digitFiberConstant_pos hβ K)
  have hq : (0:ℝ)≤q := Nat.cast_nonneg _
  have hl2 : (0:ℝ)<log 2 := log_pos (by norm_num)
  have he : (digitFiberCapacity hβ K r:ℝ)=(C:ℝ)*(2*(r:ℝ)*q+1)^q := by
    simp only [digitFiberCapacity,digitFiberConstant,C,q,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have hlin : 2*(r:ℝ)*q+1≤(2*(q:ℝ)+1)*((r:ℝ)+1) := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  have hp := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<2*(r:ℝ)*q+1) hlin
  rw [logb_mul (by positivity : 2*(q:ℝ)+1≠0) (by positivity : (r:ℝ)+1≠0)] at hp
  have hL : 1≤logb 2 ((r:ℝ)+1) := by
    have hh := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
      (show (2:ℝ)≤(r:ℝ)+1 by exact_mod_cast (show 2≤r+1 by omega))
    simpa only [logb_self_eq_one (by norm_num : (1:ℝ)<2)] using hh
  have hconst : 0≤logb 2 (C:ℝ)+(q:ℝ)*logb 2 (2*(q:ℝ)+1) := by
    have hc := logb_nonneg (by norm_num : (1:ℝ)<2) hC1
    have hqq := logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1≤2*(q:ℝ)+1)
    positivity
  have hmul := mul_le_mul_of_nonneg_left hL hconst
  have hpoly := mul_le_mul_of_nonneg_left hp hq
  rw [he,logb_mul hC.ne' (by positivity : (2*(r:ℝ)*q+1)^q≠0),logb_pow]
  have hh : logb 2 (C:ℝ)+(q:ℝ)*logb 2 (2*(r:ℝ)*q+1)≤
      (logb 2 (C:ℝ)+(q:ℝ)*logb 2 (2*(q:ℝ)+1)+(q:ℝ))*logb 2 ((r:ℝ)+1) := by
    nlinarith only [hmul,hpoly]
  convert hh using 1
  simp only [digitFiberRateConstant,C,q,logb]
  ring

/-- Quantitative comparison for every actual finite empirical sample,
with a fixed grid chosen directly from the spectral data. -/
theorem actual_digit_cube_entropy_logarithmic {β x : ℝ} (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)
    (hx : x∈Set.Ico (0:ℝ) 1) {r : ℕ} (hr : 1≤r) (J : ℕ) (hJ : 0<J)
    (θ : Fin (pisotDegree β) → ℝ) (S : LambertDigits.Averages.Sample ℕ) :
    S.H (fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
      (torusPowerOrbit β x (pisotDegree β) n) r 0) ≤
      S.H (fun n => greedyWord β x r n)+
        digitFiberRateConstant hβ (digitGridSize hβ D J)*log ((r:ℝ)+1) :=
  (actual_digit_cube_entropy_le hβ D hx r (digitGridSize hβ D J) J
    (digitGridSize_pos hβ D J) hJ θ S (digitGridSize_small hβ D J hJ)).trans
      (add_le_add le_rfl (digitFiberCapacity_logb_le hβ _ hr))

#print axioms actual_digit_cube_entropy_logarithmic
end LambertDigits.Rates.Pisot
