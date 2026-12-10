import LambertDigits.Divisors.UniformWindowIsolation
import LambertDigits.Thin.DivisorBound

/-! # Arbitrarily small logarithmic comparison windows

The existing polynomial isolation theorem is used unchanged with an
auxiliary size ceil(C*(m+2)^kappa). Its logarithm is eventually as small
a multiple of log(2m) as needed. This retains the common denominator.
-/

noncomputable section
open Filter Real LambertDigits.Pisot.Geometry LambertDigits.Divisors
open scoped Classical Topology
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false

/-- A fixed logarithmic window in an auxiliary subpolynomial size
is eventually smaller than any prescribed logarithmic window. -/
theorem logarithmic_ceil_rpow_eventually {L ε κ C : ℝ}
    (hL : 0<L) (hε : 0<ε) (hκ : 0<κ) (hκL : 4*L*κ≤ε) (hC : 0<C) :
    ∀ᶠ m : ℕ in atTop,
      L*log (2*(⌈C*((m : ℝ)+2)^κ⌉₊ : ℕ)) ≤ ε*log (2*(m : ℝ)) := by
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_ge_atTop (2*L*log (2*(C+1))/ε),
    eventually_ge_atTop (1 : ℕ)] with m hlarge hm
  have hm0 : 0<m := by omega
  have hmR : (1 : ℝ)≤m := by exact_mod_cast hm
  have hp0 : 0<C*((m : ℝ)+2)^κ := by positivity
  have hn0 : 0<⌈C*((m : ℝ)+2)^κ⌉₊ := Nat.ceil_pos.mpr hp0
  have hnR : (0 : ℝ)<⌈C*((m : ℝ)+2)^κ⌉₊ := by exact_mod_cast hn0
  have hpower : 1≤((m : ℝ)+2)^κ := Real.one_le_rpow (by linarith) hκ.le
  have hceil : (⌈C*((m : ℝ)+2)^κ⌉₊ : ℝ) ≤ (C+1)*((m : ℝ)+2)^κ := by
    have hh := Nat.ceil_lt_add_one hp0.le
    nlinarith
  have hl : log (2*(⌈C*((m : ℝ)+2)^κ⌉₊ : ℕ)) ≤
      log (2*(C+1))+κ*log ((m : ℝ)+2) := by
    have hh := Real.log_le_log (show (0 : ℝ)<2*(⌈C*((m : ℝ)+2)^κ⌉₊ : ℕ) by positivity)
      (show (2*(⌈C*((m : ℝ)+2)^κ⌉₊ : ℕ) : ℝ) ≤
        (2*(C+1))*((m : ℝ)+2)^κ by push_cast; nlinarith)
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) κ).ne',
      Real.log_rpow (by positivity)] at hh
    exact hh
  have hlogm : log (m : ℝ)≤log (2*(m : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0≤log (2*(m : ℝ)) := Real.log_nonneg (by linarith)
  have hconst : L*log (2*(C+1)) ≤ (ε/2)*log (2*(m : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right (hlarge.trans hlogm) hε.le
    field_simp [hε.ne'] at hh
    nlinarith
  have hlogbound := (log_center_bounds hm0).2
  have hκbound : L*κ*log ((m : ℝ)+2) ≤ (ε/2)*log (2*(m : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hlogbound (mul_nonneg hL.le hκ.le)
    have he := mul_le_mul_of_nonneg_right hκL hlog0
    nlinarith
  exact (mul_le_mul_of_nonneg_left hl hL.le).trans (by nlinarith)

/-- Fibonacci subsums: subpolynomial comparison coefficients
force the center to vanish beyond epsilon times log(2m), eventually
in m, for every positive epsilon.
-/
theorem subpolynomial_window_isolation {ι : ℕ → Type*}
    {β : ℝ} (hβ : IsPisot β) {q : ℕ} (hq : 0<q)
    (δ : (m : ℕ) → ι m → ℤ → ℤ)
    (hδ : ∀ κ : ℝ, 0<κ → ∃ C : ℝ, 0<C ∧
      ∀ m : ℕ, 0<m → ∀ i h,
        |(δ m i h : ℝ)| ≤ C*((m : ℝ)+2)^κ*(1+(h.natAbs : ℝ))^κ)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i : ι m, ∀ W : ℝ,
      ε*log (2*(m : ℝ))<W →
      (∀ h : ℤ, h≠0 → 3*(h.natAbs : ℝ)<W → δ m i h=0) →
      (∀ j : ℕ, 1≤j → ∃ z : ℤ,
        (q : ℝ)*(∑' h : ℤ, traceKernel hβ (h+(j : ℤ))*(δ m i h : ℝ))=z) →
      δ m i 0=0 := by
  obtain ⟨L,hL,hiso⟩ := uniform_window_isolation hβ hq (by norm_num : (0 : ℝ)<1) 1
  let κ : ℝ := min (1/2) (ε/(4*L))
  have hκ : 0<κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ≤1 := (min_le_left _ _).trans (by norm_num)
  have hκL : 4*L*κ≤ε := by
    have hh := min_le_right (1/2 : ℝ) (ε/(4*L))
    have hx := (le_div_iff₀ (by positivity : 0<4*L)).mp hh
    dsimp [κ]
    nlinarith
  obtain ⟨C,hC,hbound⟩ := hδ κ hκ
  filter_upwards [logarithmic_ceil_rpow_eventually hL hε hκ hκL hC,
    eventually_ge_atTop (1 : ℕ)] with m hm hm1
  intro i W hW hwindow hgrid
  let n : ℕ := ⌈C*((m : ℝ)+2)^κ⌉₊
  have hn : 0<n := Nat.ceil_pos.mpr (by positivity)
  apply hiso n hn W (hm.trans_lt hW) (δ m i) _ hwindow hgrid
  intro h
  have hh := hbound m (by omega) i h
  have hpow : (1+(h.natAbs : ℝ))^κ ≤ 1+(h.natAbs : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg h.natAbs) : (1 : ℝ)≤1+(h.natAbs : ℝ)) hκ1
  have hnle : C*((m : ℝ)+2)^κ ≤ (n : ℝ) := Nat.le_ceil _
  have hmain := mul_le_mul hnle hpow (Real.rpow_nonneg (by positivity) κ) (Nat.cast_nonneg n)
  simp only [one_mul, pow_one]
  exact hh.trans (hmain.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) h.natAbs]))

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.logarithmic_ceil_rpow_eventually
#print axioms LambertDigits.Primes.Shifted.subpolynomial_window_isolation
