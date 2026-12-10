import LambertDigits.Certificates.PureExcessWindowSchema
import LambertDigits.Certificates.PureExcessWindowParameter

/-!
# The finite kernel on physical cells, before arithmetic moments are inserted

Only the two explicit field moments and source restoration occur as inputs.
Geometry, entropy, reference atoms and the full window family are proved.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectWindows
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary PureDirectModel PureDirectTargets

set_option backward.isDefEq.respectTransparency false

theorem finite_window_error_of_moments {a r t : ℕ}
    (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < phasePeriod r t)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (R : ℕ) (hR : 0 < R)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r:=r) (t:=t) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y=PureDirectMarked.coupledField r ht Y (1/2) (goodClass Y)
        (sourceLabel d sites k₀ hq Y (1/2)) K)
    (hfirst : Tendsto (fun Y =>
      ((F Y).fTarget (target d sites k₀ Y (1/2))-
        (F Y).qTarget (target d sites k₀ Y (1/2))) /
          (cellCount r Y (1/2)*size (r:=r) (t:=t) d sites k₀ : ℕ)) l (𝓝 0))
    (hpair : Tendsto (fun Y => max 0
      (((F Y).Ptwo-(F Y).qTarget (target d sites k₀ Y (1/2))) /
        (cellCount r Y (1/2)*size (r:=r) (t:=t) d sites k₀ : ℕ))) l (𝓝 0))
    (θ : ℝ → Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => windows r (size (r:=r) (t:=t) d sites k₀) R Y)
      (target d sites k₀ Y (1/2)) (θ Y)) l (𝓝 0) := by
  let G := size (r:=r) (t:=t) d sites k₀
  let label := fun Y => sourceLabel d sites k₀ hq Y (1/2)
  have hG : 0 < G := Fintype.card_pos_iff.mpr
    ⟨ProxyMarkTargets.periodicLabel d sites k₀ hq 0⟩
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  have hF' : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y=PureDirectMarked.coupledField r ht Y (1/2) (goodClass Y) (label Y) K := hF
  refine window_error_tendsto_moments l
    (I:=fun Y => I Y (1/2)) (c:=ProxyModel.scaledCodegree t) (mStar:=mStar)
    (fun Y => arithToKernel (F Y)) (fun Y => arrayMultiplicity Y (1/2) (goodClass Y))
    1 R ((1/2 : ℝ)/G) (1/(r*G : ℕ))
    (Nat.mul_pos hR hG) (by norm_num) (by exact_mod_cast hR) (by positivity)
    (fun Y _ => windows r G R Y) (fun Y => target d sites k₀ Y (1/2)) eta0 θ
    (PureDirectKernel.proxy_kernel_geometry_eventually hr ht label hl F hF') ?_ ?_ ?_
    (PureDirectKernel.proxy_kernel_reference_eventually hr ht label hl F hF')
    (schema_eventually hr ht hG R hR hl label F hF') ?_ ?_
    ((PureDirectKernel.incidence_cell_ratio r G).mono_left hl)
    (PureDirectKernel.proxy_kernel_codegree_budget_tendsto hr ht hG label hl F hF')
    (PureDirectKernel.proxy_kernel_s2_star_tendsto hr ht hG label hl F hF') ?_ ?_
  · filter_upwards [minus_cell_incidence_pos.filter_mono hl] with Y hY
    rw [cellCount_eq]
    exact Nat.mul_pos (Nat.mul_pos hr hY.1) hG
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.1)
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.2.1)
  · exact Eventually.of_forall (fun Y s v =>
      (target_bounds d sites k₀ hr ht hprime Y (1/2) s v).1)
  · exact Eventually.of_forall (fun Y s v =>
      (target_bounds d sites k₀ hr ht hprime Y (1/2) s v).2)
  · simpa only [arith_to_kernel_flambda,arith_to_kernel_qlambda] using hfirst
  · simpa only [arith_to_kernel_p2,arith_to_kernel_qlambda] using hpair

theorem sourceError_le {a r t : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k₀ : ℕ) (Y : ℝ)
    (F : ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r:=r) (t:=t) d sites k₀) (k Y))
    (hp : ∀ s, F.π s=initialWeight Y s) (R : ℕ)
    (θ : Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ) :
    sourceError d sites k₀ Y R θ ≤
      restorationError d sites k₀ Y (1/2) F R θ+
      windowErrorFamily (arithToKernel F)
        (fun _ => windows r (size (r:=r) (t:=t) d sites k₀) R Y)
        (target d sites k₀ Y (1/2)) θ := by
  have hp' (s : Fin (Q Y)) : (arithToKernel F).π s=initialWeight Y s := hp s
  unfold sourceError restorationError windowErrorFamily
  simp only [hp,hp']
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  change initialWeight Y s *
      ((∑ v ∈ windows r (size (r:=r) (t:=t) d sites k₀) R Y,
        ‖fullWindowChar d sites k₀ Y (1/2) s v θ-targetKernel d sites k₀ Y (1/2) s v θ‖) /
        (windows r (size (r:=r) (t:=t) d sites k₀) R Y).card) ≤
    initialWeight Y s *
      ((∑ v ∈ windows r (size (r:=r) (t:=t) d sites k₀) R Y,
        ‖(arithToKernel F).windowChar s v θ-fullWindowChar d sites k₀ Y (1/2) s v θ‖) /
        (windows r (size (r:=r) (t:=t) d sites k₀) R Y).card)+
    initialWeight Y s *
      ((∑ v ∈ windows r (size (r:=r) (t:=t) d sites k₀) R Y,
        ‖(arithToKernel F).windowChar s v θ-targetKernel d sites k₀ Y (1/2) s v θ‖) /
        (windows r (size (r:=r) (t:=t) d sites k₀) R Y).card)
  rw [← mul_add,← add_div,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro v _
  have h := norm_sub_le_norm_sub_add_norm_sub
    (fullWindowChar d sites k₀ Y (1/2) s v θ) ((arithToKernel F).windowChar s v θ)
    (targetKernel d sites k₀ Y (1/2) s v θ)
  simpa only [norm_sub_rev (fullWindowChar d sites k₀ Y (1/2) s v θ)
    ((arithToKernel F).windowChar s v θ)] using h

theorem sourceError_tendsto_of_restoration_and_kernel {a r t : ℕ}
    (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ R : ℕ)
    {l : Filter ℝ}
    (F : ∀ Y, ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r:=r) (t:=t) d sites k₀) (k Y))
    (hπ : ∀ᶠ Y in l, ∀ s, (F Y).π s=initialWeight Y s)
    (θ : ℝ → Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ)
    (hrest : Tendsto (fun Y => restorationError d sites k₀ Y (1/2) (F Y) R (θ Y))
      l (𝓝 0))
    (hkern : Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => windows r (size (r:=r) (t:=t) d sites k₀) R Y)
      (target d sites k₀ Y (1/2)) (θ Y)) l (𝓝 0)) :
    Tendsto (fun Y => sourceError d sites k₀ Y R (θ Y)) l (𝓝 0) := by
  apply squeeze_zero'
    (Eventually.of_forall fun Y => sourceError_nonneg d sites k₀ Y R (θ Y))
    (hπ.mono fun Y hY => sourceError_le d sites k₀ Y (F Y) hY R (θ Y))
  simpa only [add_zero] using hrest.add hkern

#print axioms finite_window_error_of_moments
#print axioms sourceError_le
#print axioms sourceError_tendsto_of_restoration_and_kernel

end LambertDigits.Certificates.PureDirectWindows
