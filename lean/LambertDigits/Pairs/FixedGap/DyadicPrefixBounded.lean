import LambertDigits.Digits.Laws.ScalesSelection
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # A genuine boundedness step before the dyadic prefix contraction
The input is only boundedness on finite scale intervals. No uniform bound
for the slowly weighted prefix count is assumed.
-/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), a half-scale contraction and actual local bounds imply an eventual global bound. -/
theorem eventualBoundOfHalfContraction (f : ℝ → ℝ) {q A L : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hA : 0 ≤ A)
    (hlocal : ∀ R : ℝ, L ≤ R → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : ℝ, L ≤ x → x ≤ R → |f x| ≤ M)
    (hstep : ∀ᶠ x : ℝ in atTop, |f x| ≤ q*|f (x/2)|+A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, |f x| ≤ C := by
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp hstep
  let U : ℝ := max L (max 1 u₀)
  have hUL : L ≤ U := le_max_left _ _
  have hU1 : 1 ≤ U := (le_max_left 1 u₀).trans (le_max_right L _)
  have hUu : u₀ ≤ U := (le_max_right 1 u₀).trans (le_max_right L _)
  have hU : 0 < U := by linarith
  obtain ⟨M, hM, hbase⟩ := hlocal (2*U) (by linarith)
  let C : ℝ := M + A/(1-q)
  have hC : 0 ≤ C := add_nonneg hM (div_nonneg hA (by linarith))
  have hMC : M ≤ C := le_add_of_nonneg_right (div_nonneg hA (by linarith))
  have hclose : q*C+A ≤ C := by
    have he : (A/(1-q))*(1-q) = A := div_mul_cancel₀ _ (by linarith)
    have hqM : q*M ≤ M := by nlinarith
    dsimp [C]
    nlinarith
  have hp (n : ℕ) (v : ℝ) (hv : U ≤ v) (hv2 : v ≤ 2*U) :
      |f ((2 : ℝ)^n*v)| ≤ C := by
    induction n with
    | zero =>
      simpa only [pow_zero, one_mul] using (hbase v (hUL.trans hv) hv2).trans hMC
    | succ n ih =>
      have hn : (1 : ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
      have hscale : u₀ ≤ (2 : ℝ)^(n+1)*v := by nlinarith
      have hs := hu₀ ((2 : ℝ)^(n+1)*v) hscale
      have he : (2 : ℝ)^(n+1)*v/2 = (2 : ℝ)^n*v := by rw [pow_succ]; ring
      rw [he] at hs
      have hh := mul_le_mul_of_nonneg_left ih hq0
      linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop U] with x hx
  have hratio : (1 : ℝ) ≤ x/U := (le_div_iff₀ hU).mpr (by simpa using hx)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
  have hpow : (0 : ℝ) < 2^n := by positivity
  have hlo : (2 : ℝ)^n*U ≤ x := (le_div_iff₀ hU).mp hn
  have hhi : x < (2 : ℝ)^(n+1)*U := (div_lt_iff₀ hU).mp hn'
  have hv : U ≤ x/(2 : ℝ)^n := (le_div_iff₀ hpow).mpr (by nlinarith)
  have hv2 : x/(2 : ℝ)^n ≤ 2*U := by
    apply (div_le_iff₀ hpow).mpr
    rw [pow_succ] at hhi
    nlinarith
  have hh := hp n (x/(2 : ℝ)^n) hv hv2
  simpa only [mul_div_cancel₀ _ hpow.ne'] using hh

/-- Paper: cor:single-gap (Corollary 4.7), the standard geometric-difference lemma applies after local boundedness has been promoted to a proved uniform bound. -/
theorem tendstoZeroOfHalfDifferenceLocallyBounded (f : ℝ → ℝ) {L : ℝ}
    (hlocal : ∀ R : ℝ, L ≤ R → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : ℝ, L ≤ x → x ≤ R → |f x| ≤ M)
    (hd : Tendsto (fun x : ℝ => f x-(1/2 : ℝ)*f (x/2)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hsmall : ∀ᶠ x : ℝ in atTop, |f x-(1/2 : ℝ)*f (x/2)| ≤ 1 := by
    have h := hd.abs.eventually (ge_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    simpa only [Function.comp_apply] using h
  have hstep : ∀ᶠ x : ℝ in atTop, |f x| ≤ (1/2 : ℝ)*|f (x/2)|+1 := by
    filter_upwards [hsmall] with x hx
    calc
      |f x| = |(f x-(1/2 : ℝ)*f (x/2))+(1/2 : ℝ)*f (x/2)| := by congr 1; ring
      _ ≤ |f x-(1/2 : ℝ)*f (x/2)|+|(1/2 : ℝ)*f (x/2)| := abs_add_le _ _
      _ ≤ (1/2 : ℝ)*|f (x/2)|+1 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
        linarith
  obtain ⟨C, hC, hbound⟩ := eventualBoundOfHalfContraction f
    (q := (1/2 : ℝ)) (A := 1) (by norm_num) (by norm_num) (by norm_num) hlocal hstep
  apply LambertDigits.Digits.Laws.tendsto_zero_of_geometric_difference f hC
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1) hbound
  have he (x : ℝ) : (1/2 : ℝ)*x = x/2 := by ring
  simpa only [he] using hd

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.eventualBoundOfHalfContraction
#print axioms LambertDigits.Pairs.FixedGap.tendstoZeroOfHalfDifferenceLocallyBounded
