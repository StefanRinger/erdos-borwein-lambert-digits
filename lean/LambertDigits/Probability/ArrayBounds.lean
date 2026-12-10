import LambertDigits.Probability.VoidFinite
import LambertDigits.Probability.Compensator
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Array limits of the finite probability core

The initial spaces, cell count and site count may depend on the array
index. The two small quantities c Kbar/J and S₂/J remain separate.
For the void limit, the array limit is taken first at fixed B, and
only then is B sent to infinity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Asymptotics

namespace LambertDigits.Probability

/-- A real limsup upper bound yields a convergent upper majorant. -/
theorem tendsto_max_of_limsup {u : ℕ → ℝ} {lam : ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) (hlim : limsup u atTop ≤ lam) :
    Tendsto (fun n => max lam (u n)) atTop (𝓝 lam) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall (fun n => hr.trans_le (le_max_left _ _))
  · intro r hr
    exact (eventually_lt_of_limsup_lt (hlim.trans_lt hr) hbdd).mono
      (fun n hn => max_lt hr hn)

/-- Big-O with a positive denominator gives a fixed eventual quotient bound. -/
theorem big_o_quotient_bound {u v : ℕ → ℝ}
    (hv : ∀ n, 0 < v n) (h : u =O[atTop] v) :
    ∃ C > 0, ∀ᶠ n in atTop, u n / v n ≤ C := by
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  refine ⟨C, hC, hb.bound.mono ?_⟩
  intro n hn
  apply (div_le_iff₀ (hv n)).mpr
  have hn' : |u n| ≤ C * v n := by
    simpa only [Real.norm_eq_abs, abs_of_pos (hv n)] using hn
  exact (le_abs_self _).trans hn'

/-- A bounded nonnegative sequence times a sequence tending to zero
tends to zero. The bound may hold only from some index onward. -/
theorem tendsto_bounded_mul_zero {u v : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (hbound : ∃ C, ∀ᶠ n in atTop, u n ≤ C)
    (hzero : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => u n * v n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbound
  apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (hu n) (hv n)))
    (hC.mono (fun n hn => mul_le_mul_of_nonneg_right hn (hv n)))
  simpa only [mul_zero] using tendsto_const_nhds.mul hzero

namespace ReadField

variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

theorem empty_mem_icc (hJ : 0 < J) : F.empty ∈ Set.Icc (0 : ℝ) 1 := by
  have h := event_mass_mem_icc F.shared_p_nonneg (F.shared_p_sum hJ) F.emptyEvent
  simpa only [Set.mem_Icc, F.empty_event_sum, F.shared_p_empty] using h

theorem b_le_incidence {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) : F.b ≤ (I : ℝ) / J := by
  unfold b
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    (∑ s, F.π s * ∑ a, expectation (F.P s) (fun x => N x a)) ≤
        ∑ s, F.π s * (I : ℝ) :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (F.expected_incidence_le G s) (F.π_nonneg s))
    _ = I := by rw [← Finset.sum_mul, F.π_sum, one_mul]

/-- The finite void argument allows any established upper majorant for
the costs; the original entropy budget remains under P. -/
theorem void_with_cost_majorant {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {B kap : ℝ} (hB : 4 < B)
    (hkap : F.kappaV I c B F.S2 ≤ kap)
    (halpha : 1 / 2 ≤ 1 - kap / Real.log B - 8 * B * F.S2 / J) :
    Real.exp (-(kap + binaryEntropy (1 - kap / Real.log B - 8 * B * F.S2 / J)) /
      (1 - kap / Real.log B - 8 * B * F.S2 / J)) ≤ F.empty := by
  have hB1 : 1 ≤ B := by linarith
  have hcost := F.kl_shared_q_p_le hB1
  have hresponse := F.void_rateResponse_div_le G hB1
  have hcost' : kl (F.sharedQ B) F.sharedP ≤ kap := by
    unfold kappaV at hkap
    linarith
  have hlog : 0 < Real.log B := Real.log_pos (by linarith)
  have hmass := F.void_q_mass_lower_bound hJ (show 1 < B by linarith)
  have hdiv := div_le_div_of_nonneg_right hcost' hlog.le
  have hmass' : 1 - kap / Real.log B - 8 * B * F.S2 / J ≤
      ∑ u ∈ F.emptyEvent, F.sharedQ B u := by
    rw [F.empty_event_sum]
    change 1 - kap / Real.log B - 8 * B * F.S2 / J ≤ F.emptyQ B
    linarith
  have h := void_lower_of_kl (F.shared_q_nonneg B) F.shared_p_nonneg
    (F.shared_q_sum B hJ) (F.shared_p_sum hJ) (F.shared_q_ll_p B)
    F.emptyEvent hcost' halpha hmass'
  simpa only [F.empty_event_sum, F.shared_p_empty] using h

end ReadField

/-- Algebraic normalization of the mixed square-root error. -/
theorem sqrt_normalized (u v j : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hj : 0 < j) :
    Real.sqrt (u * v) / j = Real.sqrt ((u / j) * (v / j)) := by
  have he : u * v = ((u / j) * (v / j)) * j ^ 2 := by
    field_simp
    <;> ring
  rw [he, Real.sqrt_mul (mul_nonneg (div_nonneg hu hj.le) (div_nonneg hv hj.le)),
    Real.sqrt_sq hj.le]
  exact mul_div_cancel_right₀ _ hj.ne'

theorem continuous_binary_entropy : Continuous binaryEntropy := by
  have he : binaryEntropy = Real.binEntropy :=
    funext binary_entropy_eq_bin_entropy
  rw [he]
  exact Real.binEntropy_continuous

/-- The cost majorant from the limsup upper bound, still on the original array. -/
def arrayKappa {S : ℕ → Type*} [∀ n, Fintype (S n)] {J k : ℕ → ℕ}
    (F : ∀ n, ReadField (S n) (J n) (k n)) (I c : ℕ → ℕ)
    (B lam : ℝ) (n : ℕ) : ℝ :=
  max lam (F n).b + (F n).deltaV (I n) (c n) B + 4 * B * (F n).S2 / J n

def arrayAlpha {S : ℕ → Type*} [∀ n, Fintype (S n)] {J k : ℕ → ℕ}
    (F : ∀ n, ReadField (S n) (J n) (k n)) (I c : ℕ → ℕ)
    (B lam : ℝ) (n : ℕ) : ℝ :=
  1 - arrayKappa F I c B lam n / Real.log B - 8 * B * (F n).S2 / J n

section Arrays

variable {S : ℕ → Type*} [∀ n, Fintype (S n)]
  {J k I c mStar : ℕ → ℕ}
  (F : ∀ n, ReadField (S n) (J n) (k n))
  {m : ∀ n, S n → Fin (k n) → ℕ}
  (G : ∀ n, Geometry (F n) (I n) (c n) (mStar n) (m n))
  (hJ : ∀ n, 0 < J n)

include hJ

include G in
/-- The actual mean intensity is eventually bounded because I=O(J). -/
theorem array_b_bounded
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ))) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => (F n).b) := by
  obtain ⟨C, _, hC⟩ := big_o_quotient_bound
    (fun n => (Nat.cast_pos.mpr (hJ n) : (0 : ℝ) < J n)) hI
  exact ⟨C, hC.mono (fun n hn => ((F n).b_le_incidence (G n)).trans hn)⟩

/-- The normalized mixed square root vanishes without an additional relation
between the entropy-error sequence and the square-error sequence. -/
theorem array_root_error_zero
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt ((c n : ℝ) * I n * (F n).Kbar) / J n)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := big_o_quotient_bound
    (fun n => (Nat.cast_pos.mpr (hJ n) : (0 : ℝ) < J n)) hI
  have hprod : Tendsto (fun n => ((I n : ℝ) / J n) *
      ((c n : ℝ) * (F n).Kbar / J n)) atTop (𝓝 0) :=
    tendsto_bounded_mul_zero
      (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (F n).Kbar_nonneg)
        (Nat.cast_nonneg _)) ⟨C, hC⟩ hK
  have hs := (Real.continuous_sqrt.tendsto 0).comp hprod
  simp only [Real.sqrt_zero] at hs
  convert hs using 1
  funext n
  rw [show (c n : ℝ) * I n * (F n).Kbar = (I n : ℝ) * ((c n : ℝ) * (F n).Kbar) by ring]
  exact sqrt_normalized _ _ _ (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (F n).Kbar_nonneg) (Nat.cast_pos.mpr (hJ n))

/-- The array limit is taken first at an arbitrary fixed B. -/
theorem array_deltaV_null
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (B : ℝ) : Tendsto (fun n => (F n).deltaV (I n) (c n) B) atTop (𝓝 0) := by
  have hs := array_root_error_zero F hJ hI hK
  have ht := (hK.const_mul (2 * B)).add (hs.const_mul (4 * B))
  simp only [mul_zero, add_zero] at ht
  convert ht using 1
  funext n
  unfold ReadField.deltaV
  ring

include G in
/-- At fixed B, the upper cost majorant converges to the limsup bound. -/
theorem array_kappa_tendsto (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hb : limsup (fun n => (F n).b) atTop ≤ lam) (B : ℝ) :
    Tendsto (arrayKappa F I c B lam) atTop (𝓝 lam) := by
  have hm := tendsto_max_of_limsup (array_b_bounded F G hJ hI) hb
  have hd := array_deltaV_null F hJ hI hK B
  have hs := hS2.const_mul (4 * B)
  change Tendsto (fun n => arrayKappa F I c B lam n) atTop (𝓝 lam)
  simpa only [arrayKappa, mul_div_assoc, mul_zero, add_zero] using (hm.add hd).add hs

include G in
theorem array_alpha_tendsto (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hb : limsup (fun n => (F n).b) atTop ≤ lam) (B : ℝ) :
    Tendsto (arrayAlpha F I c B lam) atTop (𝓝 (1 - lam / Real.log B)) := by
  have hk := array_kappa_tendsto F G hJ lam hI hK hS2 hb B
  have hs := hS2.const_mul (8 * B)
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  change Tendsto (fun n => arrayAlpha F I c B lam n) atTop (𝓝 (1 - lam / Real.log B))
  simpa only [arrayAlpha, mul_div_assoc, mul_zero, sub_zero] using
    (hOne.sub (hk.div_const (Real.log B))).sub hs

include G in
/-- The first limit: n tends to infinity while B stays fixed. -/
theorem array_void_fixed_b (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hb : limsup (fun n => (F n).b) atTop ≤ lam)
    (B : ℝ) (hB : 4 < B) (halpha : 1 / 2 < 1 - lam / Real.log B) :
    Real.exp (-(lam + binaryEntropy (1 - lam / Real.log B)) /
      (1 - lam / Real.log B)) ≤ liminf (fun n => (F n).empty) atTop := by
  have hk := array_kappa_tendsto F G hJ lam hI hK hS2 hb B
  have ha := array_alpha_tendsto F G hJ lam hI hK hS2 hb B
  have hapos : 0 < 1 - lam / Real.log B := by linarith
  have hEnt := (continuous_binary_entropy.tendsto _).comp ha
  have hphi : Tendsto (fun n => Real.exp
      (-(arrayKappa F I c B lam n + binaryEntropy (arrayAlpha F I c B lam n)) /
        arrayAlpha F I c B lam n)) atTop
      (𝓝 (Real.exp (-(lam + binaryEntropy (1 - lam / Real.log B)) /
        (1 - lam / Real.log B)))) :=
    (Real.continuous_exp.tendsto _).comp ((hk.add hEnt).neg.div ha hapos.ne')
  have hmajor (n : ℕ) : (F n).kappaV (I n) (c n) B (F n).S2 ≤
      arrayKappa F I c B lam n := by
    dsimp only [ReadField.kappaV, arrayKappa]
    have h := le_max_right lam (F n).b
    linarith
  have hbound : ∀ᶠ n in atTop,
      Real.exp (-(arrayKappa F I c B lam n + binaryEntropy (arrayAlpha F I c B lam n)) /
        arrayAlpha F I c B lam n) ≤ (F n).empty := by
    filter_upwards [(tendsto_order.mp ha).1 (1 / 2) halpha] with n hn
    exact (F n).void_with_cost_majorant (G n) (hJ n) hB (hmajor n) hn.le
  have hp : ∀ᶠ n : ℕ in atTop, (F n).empty ≤ 1 :=
    Eventually.of_forall (fun n => ((F n).empty_mem_icc (hJ n)).2)
  have hupper := isBoundedUnder_of_eventually_le hp
  have hi := liminf_le_liminf hbound hphi.isBoundedUnder_ge hupper.isCobounded_flip
  rwa [hphi.liminf_eq] at hi

include G in
/-- Proposition, full limsup formulation. The stopping threshold B
is sent to infinity only after the fixed-B array limit.
-/
theorem array_void_liminf (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hb : limsup (fun n => (F n).b) atTop ≤ lam) :
    Real.exp (-lam) ≤ liminf (fun n => (F n).empty) atTop := by
  have hratio : Tendsto (fun B : ℝ => lam / Real.log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have ha : Tendsto (fun B : ℝ => 1 - lam / Real.log B) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hratio
  have hEnt := (continuous_binary_entropy.tendsto 1).comp ha
  have hlam : Tendsto (fun _ : ℝ => lam) atTop (𝓝 lam) := tendsto_const_nhds
  have hphi : Tendsto (fun B : ℝ => Real.exp
      (-(lam + binaryEntropy (1 - lam / Real.log B)) / (1 - lam / Real.log B)))
      atTop (𝓝 (Real.exp (-lam))) := by
    have ht := (Real.continuous_exp.tendsto _).comp
      ((hlam.add hEnt).neg.div ha (by norm_num : (1 : ℝ) ≠ 0))
    simpa only [Function.comp_def, Pi.div_apply, binary_entropy_eq_bin_entropy,
      Real.binEntropy_one, add_zero, div_one] using ht
  apply le_of_tendsto hphi
  filter_upwards [eventually_gt_atTop (4 : ℝ),
    (tendsto_order.mp ha).1 (1 / 2) (by norm_num)] with B hB hsmall
  exact array_void_fixed_b F G hJ lam hI hK hS2 hb B hB hsmall

include G in
/-- The convergent mean intensity from Theorem is a special case of the limsup form.
-/
theorem array_void_of_tendsto (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hb : Tendsto (fun n => (F n).b) atTop (𝓝 lam)) :
    Real.exp (-lam) ≤ liminf (fun n => (F n).empty) atTop :=
  array_void_liminf F G hJ lam hI hK hS2 hb.limsup_eq.le

include G in
/-- The literal little-o formulation of Proposition; both small
quantities appear as independent hypotheses in the theorem statement.
-/
theorem array_void_liminf_littleO (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : (fun n => (c n : ℝ) * (F n).Kbar) =o[atTop] (fun n => (J n : ℝ)))
    (hS2 : (fun n => (F n).S2) =o[atTop] (fun n => (J n : ℝ)))
    (hb : limsup (fun n => (F n).b) atTop ≤ lam) :
    Real.exp (-lam) ≤ liminf (fun n => (F n).empty) atTop := by
  have hne (n : ℕ) : (J n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hJ n))
  apply array_void_liminf F G hJ lam hI
  · exact (isLittleO_iff_tendsto (fun n hn => False.elim (hne n hn))).mp hK
  · exact (isLittleO_iff_tendsto (fun n hn => False.elim (hne n hn))).mp hS2
  · exact hb

end Arrays

#print axioms array_void_fixed_b
#print axioms array_void_liminf
#print axioms array_void_liminf_littleO

end LambertDigits.Probability
