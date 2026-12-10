import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# The literal root-window profile class

The width is `c * sqrt v` for an arbitrary fixed `c > 0`. The growth proof
reuses the algebraic doubling argument from the profile library;
only eventual inclusion of a fixed-width interval changes. 
-/

noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:profile-comparison (Appendix F.10.1).
Absolute variation, with the integer-valued profile cast to reals.
-/
def variation (ψ : ℕ → ℤ) (v w : ℕ) : ℝ :=
  |(ψ w : ℝ) - (ψ v : ℝ)|

/-- Paper: app:profile-comparison (Appendix F.10.1).
Literal `(K:slope)`, including eventual monotonicity in either direction.
The natural threshold loses no integer argument of the paper's eventual class.
-/
structure ProfileClass (ψ : ℕ → ℤ) (N : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) : Prop where
  widthPos : 0 < c
  gammaGeOne : 1 ≤ Γ
  monotoneTail : MonotoneOn ψ (Set.Ici N) ∨ AntitoneOn ψ (Set.Ici N)
  slopeNonneg : ∀ v, N ≤ v → 0 ≤ s v
  window : ∀ v, N ≤ v → ∀ v' w', v ≤ v' → v' < w' →
    (w' : ℝ) ≤ (v : ℝ) + c * Real.sqrt (v : ℝ) →
    s v / Γ * ((w' : ℝ) - (v' : ℝ)) - 1 ≤ variation ψ v' w' ∧
    variation ψ v' w' ≤ Γ * s v * ((w' : ℝ) - (v' : ℝ)) + 1

/-- Paper: app:profile-comparison (Appendix F.10.1).
The existential eventual profile class of Theorem.
-/
def RegularProfile (ψ : ℕ → ℤ) : Prop :=
  ∃ N c Γ s, ProfileClass ψ N c Γ s

/-- Paper: app:profile-comparison (Appendix F.10.1).
The nonnegative tail increment used after reflecting a decreasing profile.
-/
def tailIncrement (ψ : ℕ → ℤ) (N n : ℕ) : ℝ :=
  (ψ n : ℝ) - (ψ N : ℝ)

@[simp] theorem variation_neg (ψ : ℕ → ℤ) (v w : ℕ) :
    variation (fun n => -ψ n) v w = variation ψ v w := by
  simp only [variation, Int.cast_neg, neg_sub_neg, abs_sub_comm]

/-- Paper: app:profile-comparison (Appendix F.10.1).
Reflection changes neither the slope numbers nor the additive errors.
-/
theorem ProfileClass.neg {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) : ProfileClass (fun n => -ψ n) N c Γ s := by
  refine ⟨hK.widthPos, hK.gammaGeOne, ?_, hK.slopeNonneg, ?_⟩
  · rcases hK.monotoneTail with hm | ha
    · right
      intro a ha b hb hab
      exact neg_le_neg (hm ha hb hab)
    · left
      intro a ha' b hb hab
      exact neg_le_neg (ha ha' hb hab)
  · intro v hv v' w' hv' hvw hw
    simpa only [variation_neg] using hK.window v hv v' w' hv' hvw hw

/-- Paper: app:profile-comparison (Appendix F.10.1).
The paper's one-step argument, with the finite window inclusion displayed.
Any positive integral width h >= Γ² works; h=ceil(Γ²) is used below.
-/
theorem doublingStep {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hm : MonotoneOn ψ (Set.Ici N))
    (h : ℕ) (hh : 0 < h) (hΓh : Γ ^ 2 ≤ (h : ℝ)) (n : ℕ)
    (hN : N + h ≤ n)
    (hwin : ((n+1 : ℕ) : ℝ) ≤ ((n-h : ℕ) : ℝ) + c * Real.sqrt ((n-h : ℕ) : ℝ)) :
    tailIncrement ψ N (n+1) + 2 ≤ 2 * (tailIncrement ψ N n + 2) := by
  let v := n-h
  have hv : N ≤ v := by dsimp [v]; omega
  have hvn : v < n := by dsimp [v]; omega
  have hn : N ≤ n := by omega
  have hΓ : 0 < Γ := lt_of_lt_of_le (by norm_num) hK.gammaGeOne
  have hnv : v + h = n := by dsimp [v]; omega
  have hdist : (n : ℝ) - (v : ℝ) = (h : ℝ) := by
    have hc : (v : ℝ) + (h : ℝ) = (n : ℝ) := by exact_mod_cast hnv
    linarith
  have hnwin : (n : ℝ) ≤ (v : ℝ) + c * Real.sqrt (v : ℝ) := by
    have hsucc : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact hsucc.trans hwin
  have hlo := (hK.window v hv v n le_rfl hvn hnwin).1
  have hnvmono : (ψ v : ℝ) ≤ (ψ n : ℝ) := by
    exact_mod_cast hm hv hn hvn.le
  have hNvmono : (ψ N : ℝ) ≤ (ψ v : ℝ) := by
    exact_mod_cast hm (Set.mem_Ici.mpr (Nat.le_refl N)) (Set.mem_Ici.mpr hv) hv
  have hvar : variation ψ v n = (ψ n : ℝ) - (ψ v : ℝ) := by
    exact abs_of_nonneg (sub_nonneg.mpr hnvmono)
  rw [hvar, hdist] at hlo
  have hsbound : s v / Γ * (h : ℝ) ≤ tailIncrement ψ N n + 1 := by
    dsimp [tailIncrement]
    linarith
  have hslow : s v * (h : ℝ) ≤ Γ * (tailIncrement ψ N n + 1) := by
    have hdiv : s v * (h : ℝ) / Γ ≤ tailIncrement ψ N n + 1 := by
      simpa only [div_mul_eq_mul_div] using hsbound
    simpa only [mul_comm] using (div_le_iff₀ hΓ).mp hdiv
  have hs : 0 ≤ s v := hK.slopeNonneg v hv
  have hsΓ : Γ * s v ≤ tailIncrement ψ N n + 1 := by
    apply (mul_le_mul_iff_right₀ hΓ).mp
    calc
      Γ * (Γ * s v) = s v * Γ ^ 2 := by ring
      _ ≤ s v * (h : ℝ) := mul_le_mul_of_nonneg_left hΓh hs
      _ ≤ Γ * (tailIncrement ψ N n + 1) := hslow
  have hupper := (hK.window v hv n (n+1) hvn.le (Nat.lt_succ_self n) hwin).2
  have hsuccmono : (ψ n : ℝ) ≤ (ψ (n+1) : ℝ) := by
    exact_mod_cast hm (Set.mem_Ici.mpr hn)
      (Set.mem_Ici.mpr (show N ≤ n+1 by omega)) (Nat.le_succ n)
  have hvar' : variation ψ n (n+1) = (ψ (n+1) : ℝ) - (ψ n : ℝ) := by
    exact abs_of_nonneg (sub_nonneg.mpr hsuccmono)
  have hdist' : ((n+1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hvar', hdist', mul_one] at hupper
  dsimp [tailIncrement] at hsΓ ⊢
  linarith

/-- Paper: app:profile-comparison (Appendix F.10.1).
Every fixed-width interval [n-h,n+1] is eventually inside the literal window.
-/
theorem fixedWindowEventually {c : ℝ} (hc : 0 < c) (h : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((n+1 : ℕ) : ℝ) ≤ ((n-h : ℕ) : ℝ) + c * Real.sqrt ((n-h : ℕ) : ℝ) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n-h : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat h))
  have hr : Tendsto (fun n : ℕ => c * Real.sqrt ((n-h : ℕ) : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc hsqrt
  filter_upwards [eventually_ge_atTop h, hr.eventually_ge_atTop ((h : ℝ)+1)] with n hn hp
  have hcast : ((n-h : ℕ) : ℝ) + (h : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

/-- Paper: app:profile-comparison (Appendix F.10.1).
The exact eventual doubling inequality in the paper, with h=ceil(Γ²).
-/
theorem doublingEventually {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hm : MonotoneOn ψ (Set.Ici N)) :
    ∀ᶠ n : ℕ in atTop,
      tailIncrement ψ N (n+1) + 2 ≤ 2 * (tailIncrement ψ N n + 2) := by
  let h : ℕ := ⌈Γ ^ 2⌉₊
  have hΓ : 0 < Γ := lt_of_lt_of_le (by norm_num) hK.gammaGeOne
  have hh : 0 < h := Nat.ceil_pos.mpr (sq_pos_of_pos hΓ)
  have hΓh : Γ ^ 2 ≤ (h : ℝ) := Nat.le_ceil _
  filter_upwards [eventually_ge_atTop (N+h), fixedWindowEventually hK.widthPos h]
    with n hn hw
  exact doublingStep hK hm h hh hΓh n hn hw

/-- Paper: app:profile-comparison (Appendix F.10.1).
An eventual doubling recurrence yields a global exponential upper bound.
The finite prefix is absorbed explicitly by a sum of its absolute values.
-/
theorem exponentialBoundOfDoubling {F : ℕ → ℝ}
    (hF : ∀ᶠ n : ℕ in atTop, F (n+1) ≤ 2 * F n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, F n ≤ C * (2 : ℝ) ^ n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hF
  let C : ℝ := 1 + ∑ i ∈ range (N+1), |F i|
  have hsum : 0 ≤ ∑ i ∈ range (N+1), |F i| := sum_nonneg (fun i _ => abs_nonneg _)
  have hC : 0 < C := by dsimp [C]; linarith
  have hearly (n : ℕ) (hn : n ≤ N) : F n ≤ C * (2 : ℝ)^n := by
    have hsingle : |F n| ≤ ∑ i ∈ range (N+1), |F i| :=
      single_le_sum (s := range (N+1)) (f := fun i => |F i|) (a := n)
        (fun i _ => abs_nonneg (F i)) (mem_range.mpr (by omega))
    have hpow : (1 : ℝ) ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
    calc
      F n ≤ |F n| := le_abs_self _
      _ ≤ ∑ i ∈ range (N+1), |F i| := hsingle
      _ ≤ C := by dsimp [C]; linarith
      _ ≤ C * (2 : ℝ)^n := by nlinarith
  refine ⟨C,hC,?_⟩
  intro n
  induction n with
  | zero => exact hearly 0 (Nat.zero_le _)
  | succ n ih =>
      by_cases hn : N ≤ n
      · calc
          F (n+1) ≤ 2 * F n := hN n hn
          _ ≤ 2 * (C * (2 : ℝ)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = C * (2 : ℝ)^(n+1) := by rw [pow_succ]; ring
      · exact hearly (n+1) (by omega)

/-- Paper: app:profile-comparison (Appendix F.10.1).
The growth conclusion for an eventually increasing integer profile.
-/
theorem exponentialGrowthOfMonotone {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hm : MonotoneOn ψ (Set.Ici N)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, |(ψ n : ℝ)| ≤ C * (2 : ℝ)^n := by
  let G : ℕ → ℝ := fun n => if N ≤ n then tailIncrement ψ N n + 2 else |(ψ n : ℝ)| + 2
  have hG : ∀ᶠ n : ℕ in atTop, G (n+1) ≤ 2 * G n := by
    filter_upwards [doublingEventually hK hm, eventually_ge_atTop N] with n hn hN
    simpa only [G, if_pos hN, if_pos (show N ≤ n+1 by omega)] using hn
  obtain ⟨C,hC,hbound⟩ := exponentialBoundOfDoubling hG
  have hobs (n : ℕ) : |(ψ n : ℝ)| ≤ G n + |(ψ N : ℝ)| := by
    by_cases hn : N ≤ n
    · have hmono : (ψ N : ℝ) ≤ (ψ n : ℝ) := by
        exact_mod_cast hm (Set.mem_Ici.mpr (Nat.le_refl N)) (Set.mem_Ici.mpr hn) hn
      have habs := abs_add_le ((ψ n : ℝ) - (ψ N : ℝ)) (ψ N : ℝ)
      rw [sub_add_cancel, abs_of_nonneg (sub_nonneg.mpr hmono)] at habs
      dsimp [G]
      rw [if_pos hn]
      dsimp [tailIncrement]
      linarith
    · dsimp [G]
      rw [if_neg hn]
      linarith [abs_nonneg (ψ N : ℝ)]
  refine ⟨C + |(ψ N : ℝ)|, by linarith [abs_nonneg (ψ N : ℝ)], ?_⟩
  intro n
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  calc
    |(ψ n : ℝ)| ≤ G n + |(ψ N : ℝ)| := hobs n
    _ ≤ C * (2 : ℝ)^n + |(ψ N : ℝ)| := add_le_add (hbound n) le_rfl
    _ ≤ (C + |(ψ N : ℝ)|) * (2 : ℝ)^n := by
      nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg (ψ N : ℝ))]

/-- Paper: app:profile-comparison (Appendix F.10.1).
The literal current profile class has the paper's class-A growth bound,
including arbitrary finite initial values and decreasing profiles.
-/
theorem ProfileClass.exponentialGrowth {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, |(ψ n : ℝ)| ≤ C * (2 : ℝ)^n := by
  rcases hK.monotoneTail with hm | ha
  · exact exponentialGrowthOfMonotone hK hm
  · have hm : MonotoneOn (fun n => -ψ n) (Set.Ici N) := by
      intro a ha' b hb hab
      exact neg_le_neg (ha ha' hb hab)
    obtain ⟨C,hC,hbound⟩ := exponentialGrowthOfMonotone hK.neg hm
    refine ⟨C,hC,?_⟩
    intro n
    simpa only [Int.cast_neg, abs_neg] using hbound n

/-- Paper: app:profile-comparison (Appendix F.10.1), including arbitrary finite initial values.
-/
theorem RegularProfile.exponentialGrowth {ψ : ℕ → ℤ}
    (hψ : RegularProfile ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, |(ψ n : ℝ)| ≤ C * (2 : ℝ)^n := by
  obtain ⟨N,c,Γ,s,hK⟩ := hψ
  exact hK.exponentialGrowth

#print axioms doublingStep
#print axioms doublingEventually
#print axioms ProfileClass.exponentialGrowth
#print axioms RegularProfile.exponentialGrowth

end LambertDigits.Profiles.Adaptive
