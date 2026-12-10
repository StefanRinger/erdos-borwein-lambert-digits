import LambertDigits.Binary.ProxyWindowWeights
import LambertDigits.Binary.ProxyWindowError
import LambertDigits.Binary.ArithmeticTruncation
import LambertDigits.Foundations.Canonical.Binary.SequenceCircle

/-!
# Actual orbit Fourier means are approximated by complete finite proxy windows

The near prefix is n≤floor(6Y). Its exact integer left tail vanishes; its
right tail has the geometric Fubini bound. All remaining source terms are
controlled by the common polynomial-geometric majorant. The constants do
not depend on the phase or on the growing window width.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary

theorem norm_normalized_sum_sub_le (q : ℕ) (M : Finset ℕ) (f g : ℕ → ℂ)
    {Y : ℝ} (hY : 0 < Y) :
    ‖(q : ℂ) / (Y : ℂ) * ∑ m ∈ M, f m - (q : ℂ) / (Y : ℂ) * ∑ m ∈ M, g m‖ ≤
      ((q : ℝ) / Y) * ∑ m ∈ M, ‖f m - g m‖ := by
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

def finiteProxyFarTailBound {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (h : ℤ) (Y : ℝ) : ℝ :=
  2 * (phasePeriod r t : ℝ) * (2 * Real.pi * |(h : ℝ)|) *
    polynomialSqrtTail ((c^r : ℕ) : ℝ) (exceptionalGrowthConstant d)
      ⌈max d.K ((c^t : ℕ) : ℝ)⌉₊ ⌊6 * Y⌋₊

theorem finiteProxyFarTailBound_tendsto {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (h : ℤ) : Tendsto (finiteProxyFarTailBound (r := r) d h) atTop (𝓝 0) := by
  have hcut : Tendsto (fun Y : ℝ => ⌊6 * Y⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 6))
  unfold finiteProxyFarTailBound
  simpa only [mul_zero, Function.comp_def] using
    ((polynomialSqrtTail_tendsto ((c^r : ℕ) : ℝ) (exceptionalGrowthConstant d)
      ⌈max d.K ((c^t : ℕ) : ℝ)⌉₊).comp hcut).const_mul
      (2 * (phasePeriod r t : ℝ) * (2 * Real.pi * |(h : ℝ)|))

/-- A common denominator and a bounded retained weight give the exact
uniform-in-phase approximation used in the finite-window limit. -/
theorem exists_finiteProxyWindow_approximation {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (hS : d.S₀ ⊆ sites) (h : ℤ) :
    ∃ b : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ J : ℕ, b ≤ J → ∀ ψ : ℕ,
      ∀ᶠ Y : ℝ in atTop,
        ‖phaseFourierScaleMean (c^r) (phasePeriod r t) ψ
            (LambertDigits.Resonance.ZeroBlocks.seriesValue (c^r) (d.cut sites k).coeff) h Y -
          finiteProxyFourierWindowMean (r := r) d sites k ψ h J Y‖ ≤
          K * (((c^r : ℕ) : ℝ)⁻¹)^J + finiteProxyFarTailBound (r := r) d h Y := by
  obtain ⟨b, hden⟩ := exists_finiteProxySourceWeight_denominator d sites k hr
  obtain ⟨A, hA, hweight⟩ := exists_finiteProxySourceWeight_bound d sites k hc hr
  let F : ℝ := 2 * Real.pi * |(h : ℝ)|
  let K : ℝ := 6 * (phasePeriod r t : ℝ) * F * A
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨b, K, by dsimp [K]; positivity, ?_⟩
  intro J hJ ψ
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (proxySourceThreshold t : ℝ), eventually_ge_atTop (J : ℝ)] with Y hY hsmall hJY
  have hY0 : 0 < Y := by linarith
  have hB : 2 ≤ c^r := hc.trans (Nat.le_self_pow (by omega) c)
  have hBr : (1 : ℝ) < (c^r : ℕ) := by exact_mod_cast (by omega : 1 < c^r)
  have hq : 0 < phasePeriod r t := phasePeriod_pos ht
  let M := phasePositions (phasePeriod r t) ψ Y
  let N := ⌊6 * Y⌋₊
  let S := Ioc 0 N
  let w := finiteProxySourceWeight (r := r) d sites k
  let E := ⌈max d.K ((c^t : ℕ) : ℝ)⌉₊
  let C := exceptionalGrowthConstant d
  let T := polynomialSqrtTail ((c^r : ℕ) : ℝ) C E N
  let R := (((c^r : ℕ) : ℝ)⁻¹)^J
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_exceptionalGrowthConstant d)
  have hT : 0 ≤ T := polynomialSqrtTail_nonneg hC E N
  have hN : (S.card : ℝ) ≤ 6 * Y := by
    simpa only [S, Nat.card_Ioc, Nat.sub_zero] using
      (Nat.floor_le (by linarith : (0 : ℝ) ≤ 6 * Y))
  have hM : (M.card : ℝ) ≤ 2 * Y := by
    have hh : M.card ≤ ⌊2 * Y⌋₊ :=
      (Finset.card_filter_le _ _).trans (by simp only [Nat.card_Ioc]; omega)
    exact (by exact_mod_cast hh : (M.card : ℝ) ≤ (⌊2*Y⌋₊ : ℕ)).trans
      (Nat.floor_le (by linarith))
  have hmY (m : ℕ) (hm : m ∈ M) : (m : ℝ) ≤ 2 * Y := by
    have hh := (mem_Ioc.mp (mem_filter.mp hm).1).2
    exact (by exact_mod_cast hh : (m : ℝ) ≤ (⌊2*Y⌋₊ : ℕ)).trans
      (Nat.floor_le (by linarith))
  have hwindow (m : ℕ) (hm : m ∈ M) :
      finiteProxyWindowArgument (r := r) d sites k (Ioc (-(J : ℤ)) (J : ℤ))
        (fun j => finiteProxyFourierWeight (r := r) d sites k h j.val) m =
      (h : ℝ) * proxyWindowPrefix (c^r) S (proxyHeight r t) w J m := by
    have hh := finiteProxyFourierArgument_eq_source_window d sites k (by omega) hq m N h
      (Ioc (-(J : ℤ)) (J : ℤ)) (fun j hj n hn hheight =>
        source_proxy_window_le_six_scale r t m n j (by linarith) (hmY m hm)
          ((by exact_mod_cast (mem_Ioc.mp hj).2 : (j : ℝ) ≤ J).trans hJY) hheight)
    simpa only [proxyWindowPrefix, S, w, mem_Ioc] using hh
  have hsplit := seriesValue_eq_prefix_add_coefficientTail
    ((d.cut sites k).summable_seriesTerms hB) N
  have hprefix (m : ℕ) :
      ((c^r : ℕ) : ℝ)^m * ∑ n ∈ S, ((d.cut sites k).coeff n : ℝ) / ((c^r : ℕ) : ℝ)^n =
      ∑ n ∈ S, ((c^r : ℕ) : ℝ)^((m : ℤ) - proxyHeight r t n) * w n := by
    rw [mul_sum]
    exact sum_congr rfl (fun n hn => cut_scaled_source_eq_proxy d sites k hc hS m n)
  have hper (m : ℕ) (hm : m ∈ M) :
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (((c^r : ℕ) : ℝ)^m *
          LambertDigits.Resonance.ZeroBlocks.seriesValue (c^r) (d.cut sites k).coeff)) -
        LambertDigits.Digits.Laws.phaseChar (finiteProxyWindowArgument (r := r) d sites k
          (Ioc (-(J : ℤ)) (J : ℤ)) (fun j => finiteProxyFourierWeight (r := r) d sites k h j.val) m)‖ ≤
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ∑ n ∈ S,
          ((c^r : ℕ) : ℝ)^((m : ℤ) - proxyHeight r t n) * w n) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix (c^r) S (proxyHeight r t) w J m)‖ + F * T := by
    have hmN : 2 * m ≤ N := by
      apply Nat.le_floor
      have hh := hmY m hm
      push_cast
      linarith
    have htail := scaled_coefficientTail_norm_le hBr hC E
      (fun n => ((d.cut sites k).coeff n : ℝ))
      (fun n hn => cut_coeff_polynomial_bound d sites k hn) m N hmN
    rw [hwindow m hm, hsplit, mul_add, mul_add]
    change _ ≤ _
    rw [hprefix]
    have hh := norm_phaseChar_add_difference_le
      ((h : ℝ) * ∑ n ∈ S, ((c^r : ℕ) : ℝ)^((m : ℤ) - proxyHeight r t n) * w n)
      ((h : ℝ) * proxyWindowPrefix (c^r) S (proxyHeight r t) w J m)
      ((h : ℝ) * (((c^r : ℕ) : ℝ)^m *
        coefficientTail ((c^r : ℕ) : ℝ) (fun n => ((d.cut sites k).coeff n : ℝ)) N)) 0
    rw [add_zero, LambertDigits.Digits.Laws.phaseChar_zero] at hh
    apply hh.trans
    apply add_le_add le_rfl
    have hchar := LambertDigits.Digits.Laws.norm_phaseChar_sub_le
      ((h : ℝ) * (((c^r : ℕ) : ℝ)^m *
        coefficientTail ((c^r : ℕ) : ℝ) (fun n => ((d.cut sites k).coeff n : ℝ)) N)) 0
    rw [LambertDigits.Digits.Laws.phaseChar_zero, sub_zero, abs_mul] at hchar
    exact hchar.trans (by
      change _ ≤ T at htail
      rw [Real.norm_eq_abs] at htail
      calc
        2 * Real.pi * (|(h : ℝ)| * _) = F * _ := by dsimp [F]; ring
        _ ≤ F * T := mul_le_mul_of_nonneg_left htail hF)
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hnear := proxyWindow_fourier_window_le hB M S (proxyHeight r t) w
    (fun n hn => hden n) hA.le (fun n hn => hweight n) J hJ h
  have hbound :
      (∑ m ∈ M, ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (((c^r : ℕ) : ℝ)^m *
          LambertDigits.Resonance.ZeroBlocks.seriesValue (c^r) (d.cut sites k).coeff)) -
        LambertDigits.Digits.Laws.phaseChar (finiteProxyWindowArgument (r := r) d sites k
          (Ioc (-(J : ℤ)) (J : ℤ)) (fun j => finiteProxyFourierWeight (r := r) d sites k h j.val) m)‖) ≤
      F * A * (6*Y) * R + (2*Y) * (F*T) := by
    have hnear' : F * A * S.card * R ≤ F * A * (6*Y) * R := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity)) hR
    have hfar' := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ F*T)
    dsimp only [F, R] at hnear'
    exact hsum.trans ((add_le_add hnear le_rfl).trans (add_le_add hnear' hfar'))
  have hnorm := norm_normalized_sum_sub_le (phasePeriod r t) M
    (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (((c^r : ℕ) : ℝ)^m *
      LambertDigits.Resonance.ZeroBlocks.seriesValue (c^r) (d.cut sites k).coeff)))
    (fun m => LambertDigits.Digits.Laws.phaseChar (finiteProxyWindowArgument (r := r) d sites k
      (Ioc (-(J : ℤ)) (J : ℤ)) (fun j => finiteProxyFourierWeight (r := r) d sites k h j.val) m)) hY0
  change _ ≤ _ at hnorm
  apply hnorm.trans
  apply (mul_le_mul_of_nonneg_left hbound (by positivity)).trans
  dsimp [K, R, F, T, C, E, N, finiteProxyFarTailBound]
  exact le_of_eq (by field_simp [ne_of_gt hY0])

#print axioms finiteProxyFarTailBound_tendsto
#print axioms exists_finiteProxyWindow_approximation

end LambertDigits.Binary
