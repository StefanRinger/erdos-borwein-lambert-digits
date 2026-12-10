import LambertDigits.Additive.PoissonModel
import LambertDigits.Pairs.Arithmetic.TamePlusCollisionLower
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The genuine tame-plus pair mean without positive parts -/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the tame-plus
mean excess with the positive parts omitted. -/
def tamePlusSignedExcess (f : ℕ → ℕ) (Y : ℝ) : ℝ :=
  (∑ d ∈ words Y (1/2), (C_f f ((D Y : ℝ)*Y/d)-1/2)) / M Y (1/2)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), exact signed
mean of the original source collisions. -/
theorem tamePlusSignedExcessEq (f : ℕ → ℕ) (Y : ℝ) :
    tamePlusSignedExcess f Y = dilationCollisionMean_f f Y (1/2)-1/2 := by
  have hM : (M Y (1/2) : ℝ) ≠ 0 := by
    exact_mod_cast (M_pos Y (by norm_num : (0:ℝ)<1/2) (by norm_num)).ne'
  unfold tamePlusSignedExcess dilationCollisionMean_f
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  change ((∑ d ∈ words Y (1/2), C_f f ((D Y : ℝ)*Y/d)) -
    (M Y (1/2) : ℝ)*(1/2)) / M Y (1/2) =
    (∑ d ∈ words Y (1/2), C_f f ((D Y : ℝ)*Y/d))/M Y (1/2)-1/2
  field_simp

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the literal
signed limsup hypothesis forces the genuine pair mean to converge on
the same arbitrary filter of scales. -/
theorem tamePlusMeanOfSignedUpper {f : ℕ → ℕ} (hf : Class f) (hz : tame f)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hu : limsup (fun Y : ℝ => (tamePlusSignedExcess f Y : EReal)) l ≤ 0) :
    Tendsto (fun Y => dilationCollisionMean_f f Y (1/2)) l (𝓝 (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlow := (tamePlusCollisionMeanLower hf hz (1/2) (by norm_num)
    le_rfl (ε/2) (by positivity)).filter_mono hl
  have hlt : limsup (fun Y : ℝ => (tamePlusSignedExcess f Y : EReal)) l <
      ((ε/2 : ℝ) : EReal) := hu.trans_lt (by exact_mod_cast (show (0:ℝ)<ε/2 by positivity))
  filter_upwards [hlow, eventually_lt_of_limsup_lt hlt] with Y hY hupper
  have huY := EReal.coe_lt_coe_iff.mp hupper
  rw [tamePlusSignedExcessEq] at huY
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), a source
majorant using the actual signed pair mean, not its positive excess. -/
def tamePlusPairMajorant (f : ℕ → ℕ) (C : ℕ) (Y : ℝ) : ℝ :=
  2*(1+4*Q Y/N Y)*(dilationCollisionMean_f f Y (1/2) +
    collisionBoundaryMean_f C Y (1/2)) + pairCouplingError_f C Y

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the unchanged
finite source pair comparison at all sufficiently large actual scales. -/
theorem tamePlusPairTransfer {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
      (modelField f C Y (1/2) (goodClass C Y) K).Ptwo / TameParameters.I C Y (1/2) ≤
        tamePlusPairMajorant f C Y := by
  filter_upwards [poisson_cell_incidence_pos C, eventually_four_Q_le_N,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    eventually_p_le_window_upper] with Y hJI hN hlam hnu hPU
  intro K
  have hdsq : D Y ≤ D Y^2 := by nlinarith [D_pos Y]
  have hdQ : ∀ d ∈ words Y (1/2), d ∣ Q Y := by
    intro d hd
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hd)
      ((dilations_le hd).trans hdsq)
  have hdP : ∀ d ∈ words Y (1/2), d ≤ P Y := by
    intro d hd
    exact (dilations_le hd).trans (hdsq.trans (D_sq_le_P hlam hnu))
  have hcover : ∀ d ∈ words Y (1/2), ∀ p : ℕ,
      p.Prime → p ≤ P Y → p ∣ Q Y/d := by
    intro d hd p hp hpP
    exact prime_dvd_Q_div hlam hnu (dilations_pos hd) (dilations_le hd)
      (Nat.mem_primesLE.mpr ⟨hpP,hp⟩)
  exact model_field_ptwo_transfer_normalized_sharp hf C hC Y (1/2) K
    hJI.2 hN hdQ hdP hcover hPU

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the genuine
signed pair input controls the model pair majorant on the original scales. -/
theorem tamePlusPairMajorantTendsto {f : ℕ → ℕ} (C : ℕ)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hm : Tendsto (fun Y => dilationCollisionMean_f f Y (1/2)) l (𝓝 (1/2))) :
    Tendsto (tamePlusPairMajorant f C) l (𝓝 1) := by
  have hq : Tendsto (fun Y => 4*(Q Y : ℝ)/N Y) l (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using ((Q_div_N_tendsto.mono_left hl).const_mul 4)
  have hb := (collisionBoundaryMean_f_half_tendsto C).mono_left hl
  have hc := (pairCouplingError_f_tendsto C).mono_left hl
  have h := (((hq.const_add 1).const_mul 2).mul (hm.add hb)).add hc
  norm_num only [add_zero, mul_one, zero_add, mul_zero,
    mul_inv_cancel₀ (by norm_num : (2:ℝ)≠0)] at h
  exact h

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the actual
second factorial moment is bounded using the raw source collision mean. -/
theorem tamePlusPairUpper {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y)) :
    ∀ᶠ Y in l, (F Y).Ptwo/TameParameters.J C Y (1/2) ≤
      tamePlusPairMajorant f C Y * ((TameParameters.I C Y (1/2) : ℝ)/
        TameParameters.J C Y (1/2)) := by
  filter_upwards [hF, (tamePlusPairTransfer hf C hC).filter_mono hl,
    (poisson_cell_incidence_pos C).filter_mono hl] with Y hFY ht hJI
  obtain ⟨K,hK⟩ := hFY
  rw [hK]
  have hIr : (TameParameters.I C Y (1/2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have h := mul_le_mul_of_nonneg_right (ht K)
    (div_nonneg (Nat.cast_nonneg (TameParameters.I C Y (1/2)))
      (Nat.cast_nonneg (TameParameters.J C Y (1/2))) :
        (0:ℝ) ≤ TameParameters.I C Y (1/2)/TameParameters.J C Y (1/2))
  have heq : (modelField f C Y (1/2) (goodClass C Y) K).Ptwo /
      TameParameters.I C Y (1/2) *
        ((TameParameters.I C Y (1/2) : ℝ)/TameParameters.J C Y (1/2)) =
      (modelField f C Y (1/2) (goodClass C Y) K).Ptwo / TameParameters.J C Y (1/2) := by
    field_simp
  rwa [heq] at h

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the true
positive model pair error vanishes under the signed source mean input. -/
theorem tamePlusPositivePairError {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y))
    (hm : Tendsto (fun Y => dilationCollisionMean_f f Y (1/2)) l (𝓝 (1/2))) :
    Tendsto (fun Y => max 0 (((F Y).Ptwo-(F Y).qTarget (fun _ _ => 1)) /
      (TameParameters.J C Y (1/2) : ℝ))) l (𝓝 0) := by
  have hu := (tamePlusPairMajorantTendsto C hl hm).mul
    ((poisson_incidence_cell_ratio C).mono_left hl)
  have hmax := (tendsto_const_nhds (x := (0:ℝ))).max (hu.sub_const 1)
  norm_num only [mul_one, sub_self, max_self] at hmax
  apply squeeze_zero' (Eventually.of_forall (fun Y => le_max_left _ _)) _ hmax
  filter_upwards [tamePlusPairUpper hf C hC hl F hF,
    (poisson_cell_incidence_pos C).filter_mono hl] with Y hbound hJI
  apply max_le_max le_rfl
  rw [sub_div, (F Y).q_target_one, div_self (by exact_mod_cast hJI.1.ne')]
  linarith

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tamePlusMeanOfSignedUpper
#print axioms LambertDigits.Pairs.Arithmetic.tamePlusPositivePairError
