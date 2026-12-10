import LambertDigits.Divisors.ProgressionLimit
import LambertDigits.Divisors.BadicAlgebra
import LambertDigits.Divisors.RightReturnAlgebra
import LambertDigits.Divisors.MomentClosure

/-! # The integer-base consequences of the whole-tail moment condition

The progression mean is independent of its modulus. It therefore tends
to zero when the initial divisor cutoff grows, even for the factorial
moduli needed to cancel every initial displacement term.
-/

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators Topology
namespace LambertDigits.Divisors

/-- The paper's interval h ≤ N ≤ (1+δ)h, with N a multiple of Q. -/
theorem eventually_small_forward_multiple {B Q : ℕ} (hQ : 1 ≤ Q)
    (c : ℕ → ℤ) (α : ℝ) (k : ℕ) {L C δ : ℝ} (hδ : 0 < δ) (hLC : L < C)
    (hf : Tendsto (fun T : ℕ =>
      (∑ t ∈ range T, forwardTailMoment B c α k (Q * (t + 1))) / (T : ℝ)) atTop (𝓝 L)) :
    ∀ᶠ h : ℕ in atTop, ∃ N : ℕ, Q ∣ N ∧ h ≤ N ∧
      (N : ℝ) ≤ (1 + δ) * (h : ℝ) ∧ forwardTailMoment B c α k N < C := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  let a : ℝ := 1 / Q
  let b : ℝ := (1 + δ) / Q
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    dsimp [a, b]
    exact (div_lt_div_iff_of_pos_right hQr).mpr (by linarith)
  have h := eventually_exists_small_in_scaled_interval hf hLC ha hab
  filter_upwards [h] with h ht
  obtain ⟨t, ht, hsmall⟩ := ht
  have htl := (mem_Ico.mp ht).1
  have htu := (mem_Ico.mp ht).2
  refine ⟨Q * (t + 1), dvd_mul_right Q (t+1), ?_, ?_, hsmall⟩
  · have hfloor := Nat.lt_floor_add_one (a * (h : ℝ))
    have htlr : (⌊a * (h : ℝ)⌋₊ : ℝ) ≤ t := by exact_mod_cast htl
    have hdiv : (h : ℝ) / Q < (t : ℝ) + 1 := by
      dsimp [a] at hfloor htlr
      rw [one_div_mul_eq_div] at hfloor htlr
      linarith
    have hh := (div_lt_iff₀ hQr).mp hdiv
    have hh' : (h : ℝ) < (Q * (t + 1) : ℕ) := by push_cast; nlinarith
    exact (by exact_mod_cast hh' : h < Q * (t + 1)).le
  · have htNat : t + 1 ≤ ⌊b * (h : ℝ)⌋₊ := by omega
    have htR : ((t + 1 : ℕ) : ℝ) ≤ b * (h : ℝ) :=
      (by exact_mod_cast htNat : ((t + 1 : ℕ) : ℝ) ≤ (⌊b * (h : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (mul_nonneg (ha.trans hab).le (Nat.cast_nonneg h)))
    calc
      ((Q * (t + 1) : ℕ) : ℝ) = (Q : ℝ) * (t + 1 : ℕ) := by push_cast; rfl
      _ ≤ (Q : ℝ) * (b * (h : ℝ)) := mul_le_mul_of_nonneg_left htR hQr.le
      _ = (1 + δ) * (h : ℝ) := by dsimp [b]; field_simp

/-- The moment condition gives a small actual displacement in every
sufficiently large fixed multiplicative interval. -/
theorem moment_eventually_small_displacements {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α) (C : ℝ) (hC : 0 < C) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ h : ℕ in atTop, ∃ N : ℕ, h ≤ N ∧
      (N : ℝ) ≤ (1+δ)*(h : ℝ) ∧ thinMajorant B c N < C := by
  obtain ⟨t,ht,hmean⟩ := hc
  have ht' : Tendsto (fun k => forwardMomentConstant B α*t k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (forwardMomentConstant B α)
  obtain ⟨k,hk⟩ := (ht'.eventually
    (gt_mem_nhds (Real.rpow_pos_of_pos hC α))).exists
  let Q := k.factorial
  have hQ : 0 < Q := Nat.factorial_pos k
  obtain ⟨V,hV0,hV,hlim⟩ := forwardTailMoment_progression_tendsto hB hα hα1 ht hmean k hQ
  have hgood := eventually_small_forward_multiple hQ c α k hδ (hV.trans_lt hk) hlim
  filter_upwards [hgood] with h hh
  obtain ⟨N,hQN,hhN,hNupper,hsmall⟩ := hh
  have hdiv (a : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) : a ∣ N :=
    dvd_trans (Nat.dvd_factorial ha hak) hQN
  have hbound := thinMajorant_rpow_le_forwardTailMoment hB hα hα1 ⟨t,ht,hmean⟩ k N hdiv
  refine ⟨N,hhN,hNupper,?_⟩
  exact (Real.rpow_lt_rpow_iff (thinMajorant_nonneg hB c N) hC.le hα).mp
    (hbound.trans_lt hsmall)

/-- The moment extension of Proposition `prop:badic`(i), with the
same strict bound at every sufficiently large position. -/
theorem moment_badic_approximation {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α)
    (hx : ∀ z : ℤ, lambertSeries B c ≠ (z : ℝ)) :
    BadicApproximationBound B (lambertSeries B c) :=
  badic_bound_of_small_displacements hB c (coefficientPolynomialBound_of_moment hα hc)
    (moment_eventually_small_displacements hB hα hα1 hc) hx

/-- The reduced denominator of a rational moment Lambert value is
coprime to the integer base. -/
theorem moment_rational_denominator_coprime {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α) (r : ℚ)
    (hr : lambertSeries B c = (r : ℝ)) : r.den.Coprime B := by
  apply den_coprime_of_scaled_bounds hB r
  intro m hm
  have hval : lambertSeries B (fun a => m*c a) = (m : ℝ)*(r : ℝ) := by
    rw [lambertSeries_int_mul,hr]
  rw [← hval]
  exact moment_badic_approximation hB hα hα1 (hc.int_mul hα.le m)
    (by simpa only [hval] using hm)

/-- The moment hypothesis supplies arbitrarily late small displacements. -/
theorem moment_arbitrarily_small_displacements {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α) (ε : ℝ) (hε : 0 < ε) (H : ℕ) :
    ∃ N : ℕ, H ≤ N ∧ thinMajorant B c N < ε := by
  obtain ⟨h,hh,hgood⟩ := ((moment_eventually_small_displacements hB hα hα1 hc ε hε 1
    zero_lt_one).and (eventually_ge_atTop H)).exists
  obtain ⟨N,hhN,hupper,hsmall⟩ := hh
  exact ⟨N,hgood.trans hhN,hsmall⟩

/-- The one-sided moment return statement, including infinitely many
strictly larger continuations. -/
theorem moment_right_returns {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α)
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) (hpos : ∀ a, 0 ≤ c a) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ z : ℤ,
        (B : ℝ)^N * lambertSeries B c = lambertSeries B c+δ+z :=
  right_returns_of_small_displacements hB (coefficientPolynomialBound_of_moment hα hc)
    hinf hpos (moment_arbitrarily_small_displacements hB hα hα1 hc)

/-- Every finite initial radix block recurs with a strictly larger
continuation under the whole-tail moment condition. -/
theorem moment_initial_blocks {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α)
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) (hpos : ∀ a, 0 ≤ c a) (k : ℕ) :
    ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧
      Int.fract (lambertSeries B c) < Int.fract ((B : ℝ)^N*lambertSeries B c) ∧
      ∀ j : ℕ, j ≤ k →
        Int.floor ((B : ℝ)^j*Int.fract ((B : ℝ)^N*lambertSeries B c)) =
          Int.floor ((B : ℝ)^j*Int.fract (lambertSeries B c)) :=
  right_returns_initial_blocks hB (lambertSeries B c)
    (moment_right_returns hB hα hα1 hc hinf hpos) k

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.eventually_small_forward_multiple
#print axioms LambertDigits.Divisors.moment_eventually_small_displacements
#print axioms LambertDigits.Divisors.moment_badic_approximation
#print axioms LambertDigits.Divisors.moment_rational_denominator_coprime
#print axioms LambertDigits.Divisors.moment_arbitrarily_small_displacements
#print axioms LambertDigits.Divisors.moment_right_returns
#print axioms LambertDigits.Divisors.moment_initial_blocks
