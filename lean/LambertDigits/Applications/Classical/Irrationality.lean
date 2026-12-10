import LambertDigits.Applications.Classical.Averaging

/-! # Irrationality of thin Lambert series

The proof uses the same actual congruence and the same period mean as
part (i). Neither Cook's theorem nor the approximation consequence of
part (i) is assumed.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Classical

/-- Rationality forces all shifts into a fixed discrete lattice. -/
theorem rational_thinDisplacement_integer {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (r : ℚ)
    (hx : lambertSeries B c = (r : ℝ)) (N : ℕ) :
    ∃ m : ℤ, (r.den : ℝ) * thinDisplacement B c N = (m : ℝ) := by
  obtain ⟨z, hz⟩ := thin_displacement_integer hB hc N
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hxden : (r.den : ℝ) * lambertSeries B c = (r.num : ℝ) := by
    rw [hx, Rat.cast_def]
    field_simp
  refine ⟨r.num * ((B : ℤ) ^ N - 1) - (r.den : ℤ) * z, ?_⟩
  have heq := congrArg (fun y : ℝ => (r.den : ℝ) * y) hz
  push_cast
  calc
    (r.den : ℝ) * thinDisplacement B c N =
        ((B : ℝ) ^ N - 1) * ((r.den : ℝ) * lambertSeries B c) -
          (r.den : ℝ) * z := by nlinarith [heq]
    _ = _ := by rw [hxden]; ring

/-- The eventual nonnegative branch, before the global sign reduction. -/
theorem irrational_lambertSeries_of_eventually_nonneg {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hpos : ∃ k₀ : ℕ, ∀ a : ℕ, k₀ < a → 0 ≤ c a) :
    Irrational (lambertSeries B c) := by
  intro hrat
  obtain ⟨r, hr⟩ := hrat
  have hx : lambertSeries B c = (r : ℝ) := hr.symm
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  obtain ⟨k₀, hk₀⟩ := hpos
  have hsmall : ∀ᶠ k : ℕ in atTop,
      thinTailMass c k < 1 / (r.den : ℝ) :=
    (thinTailMass_tendsto hc).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (r.den : ℝ)))
  obtain ⟨k, hk₀k, hk⟩ := ((eventually_ge_atTop k₀).and hsmall).exists
  let Q := k.factorial
  have hQ : 0 < Q := Nat.factorial_pos k
  have hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ Q :=
    fun a ha hak => Nat.dvd_factorial ha hak
  have hposk : ∀ a : ℕ, k < a → 0 ≤ c a :=
    fun a ha => hk₀ a (hk₀k.trans_lt ha)
  obtain ⟨L, hL0, hL, hlim⟩ := thin_majorant_tail_cesaro hB hQ hc hdiv
  have hpoint (t : ℕ) : 1 / (r.den : ℝ) ≤ thinMajorant B c (Q * (t + 1)) := by
    have hp := thinDisplacement_pos_multiples hB hc hinf hQ
      (by omega : 0 < t + 1) hposk hdiv
    obtain ⟨m, hm⟩ := rational_thinDisplacement_integer hB hc r hx (Q * (t + 1))
    have hmpos : (0 : ℝ) < m := by rw [← hm]; exact mul_pos hd hp
    have hmone : (1 : ℝ) ≤ m := by
      have hmposZ : (0 : ℤ) < m := by exact_mod_cast hmpos
      exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    have hgrid : 1 / (r.den : ℝ) ≤ thinDisplacement B c (Q * (t + 1)) := by
      apply (div_le_iff₀ hd).mpr
      simpa only [hm, mul_comm] using hmone
    rw [thinDisplacement_eq_thinMajorant_of_nonneg_tail hposk
      (fun a ha hak => (hdiv a ha hak).mul_right (t + 1))] at hgrid
    exact hgrid
  have hLlower : 1 / (r.den : ℝ) ≤ L := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    apply (le_div_iff₀ hTr).mpr
    calc
      (1 / (r.den : ℝ)) * (T : ℝ) = ∑ _t ∈ range T, (1 / (r.den : ℝ)) := by
        simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun t _ => hpoint t)
  exact (not_le_of_gt (hL.trans_lt hk)) hLlower

/-- Proposition, with the literal eventual one-sign hypothesis.
-/
theorem proposition_9_7_ii {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : IsThin c) (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hsign : EventuallyOneSign c) :
    Irrational (lambertSeries B c) := by
  rcases hsign with hpos | ⟨k, hneg⟩
  · exact irrational_lambertSeries_of_eventually_nonneg hB hc hinf hpos
  · have hinfneg : Set.Infinite {a : ℕ | -c a ≠ 0} := by
      simpa only [neg_ne_zero] using hinf
    have hposneg : ∃ k : ℕ, ∀ a : ℕ, k < a → 0 ≤ -c a :=
      ⟨k, fun a ha => neg_nonneg.mpr (hneg a ha)⟩
    have h := irrational_lambertSeries_of_eventually_nonneg hB hc.neg hinfneg hposneg
    simpa only [lambertSeries_neg, neg_neg] using h.neg

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.rational_thinDisplacement_integer
#print axioms LambertDigits.Applications.Classical.irrational_lambertSeries_of_eventually_nonneg
#print axioms LambertDigits.Applications.Classical.proposition_9_7_ii
