import LambertDigits.Certificates.PureExcessRestorationTransfer
import LambertDigits.Foundations.Canonical.Poisson_Hits.RecoveryMinusBound

/-!
# Vanishing restoration error on the original scales

The inner coupling and all deletion budgets are discharged here. The sole
remaining analytic input is the actual outside-window error, which the
separate physical-source tail argument supplies.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectRestoration
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary PureDirectTargets PureDirectLoss PureDirectArithmetic PureDirectModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
  (hr : 0 < r) (ht : 0 < t) (hq : 0 < phasePeriod r t)

def interiorMajorant (R : ℕ) (Y : ℝ) : ℝ :=
  2*(4/lambda Y^4+restCapMass Y)+2*badClassMass Y+
    4*R*deletionMass Y (1/2)

theorem interiorMajorant_tendsto (R : ℕ) :
    Tendsto (interiorMajorant R) atTop (𝓝 0) := by
  unfold interiorMajorant
  have hd := deletion_mass_tendsto_half (1/2) (by norm_num) (by norm_num)
  simpa only [add_zero,mul_zero] using
    (((coupling_error_tendsto.add restCapMass_tendsto).const_mul 2).add
      (badClassMass_tendsto.const_mul 2)).add (hd.const_mul (4*(R : ℝ)))

include hr

theorem restorationError_eventually_le_outside
    (F : ∀ Y, ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r:=r) (t:=t) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in atTop, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y=field d sites k₀ ht hq Y (1/2) (goodClass Y) K)
    (R : ℕ) (hR : 0 < R)
    (θ : ℝ → Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ) :
    ∀ᶠ Y in atTop,
      PureDirectWindows.restorationError d sites k₀ Y (1/2) (F Y) R (θ Y) ≤
        interiorMajorant R Y+outsideWindowMean d sites k₀ hq Y (1/2) R (θ Y) := by
  filter_upwards [hF,lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1,eventually_p_le_window_upper,
    minus_cell_incidence_pos,minus_window_width_eventually R]
    with Y hFY hlam hnu hPU hJ hb
  obtain ⟨K,hK⟩ := hFY
  rw [hK]
  have hdsq : D Y ≤ D Y^2 := by nlinarith [D_pos Y]
  have hdQ : ∀ v ∈ words Y (1/2), v ∣ Q Y := fun v hv =>
    dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv) ((dilations_le hv).trans hdsq)
  have hdP : ∀ v ∈ words Y (1/2), v ≤ P Y := fun v hv =>
    (dilations_le hv).trans (hdsq.trans (D_sq_le_P hlam hnu))
  have hcover : ∀ v ∈ words Y (1/2), ∀ p : ℕ,
      p.Prime → p ≤ P Y → p ∣ Q Y/v := by
    intro v hv p hpp hpP
    exact prime_dvd_Q_div hlam hnu (dilations_pos hv) (dilations_le hv)
      (Nat.mem_primesLE.mpr ⟨hpP,hpp⟩)
  have hG : 0 < size (r:=r) (t:=t) d sites k₀ := Fintype.card_pos_iff.mpr
    ⟨ProxyMarkTargets.periodicLabel d sites k₀ hq 0⟩
  have hwide : 2*R ≤ r*ell Y-r*x0 Y := by
    rw [← Nat.mul_sub_left_distrib]
    exact hb.trans (Nat.le_mul_of_pos_left _ hr)
  have hJp : 0 < cellCount r Y (1/2) := by
    rw [cellCount_eq]
    exact Nat.mul_pos hr hJ.1
  have hV : 0 < (markedWindowFamily (words Y (1/2))
      (r*x0 Y) (r*ell Y) R (size (r:=r) (t:=t) d sites k₀)).card := by
    rw [card_marked_window_family _ _ _ _ _ hG]
    have hd := window_family_density (words Y (1/2)) (r*x0 Y) (r*ell Y) R hR hwide
    have hJr : (0 : ℝ) < cellCount r Y (1/2) := by exact_mod_cast hJp
    have hh : (0 : ℝ) < (windowFamily (words Y (1/2)) (r*x0 Y) (r*ell Y) R).card :=
      lt_of_lt_of_le (by positivity : (0 : ℝ)<(1/2:ℝ)*cellCount r Y (1/2)) hd
    exact_mod_cast hh
  have htrans := restorationError_transfer d sites k₀ ht hq Y (1/2) K
    hdQ hdP hcover hPU R hV (θ Y)
  have hdel := deletionMean_le d sites k₀ hq hr Y (1/2) R hR hJ.1 hb K
    (windowVectorTest (θ Y)) (fun v => (norm_window_vector_test (θ Y) v).le)
  unfold interiorMajorant
  linarith

/-- Full restoration follows from the actual outside-window tail alone. -/
theorem restorationError_tendsto_of_outside
    (F : ∀ Y, ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r:=r) (t:=t) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in atTop, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y=field d sites k₀ ht hq Y (1/2) (goodClass Y) K)
    (R : ℕ) (hR : 0 < R)
    (θ : ℝ → Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ)
    (hout : Tendsto (fun Y => outsideWindowMean d sites k₀ hq Y (1/2) R (θ Y))
      atTop (𝓝 0)) :
    Tendsto (fun Y => PureDirectWindows.restorationError d sites k₀ Y (1/2) (F Y) R (θ Y))
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun Y =>
    PureDirectWindows.restorationError_nonneg d sites k₀ Y (1/2) (F Y) R (θ Y))
    (restorationError_eventually_le_outside d sites k₀ hr ht hq F hF R hR θ)
  simpa only [add_zero] using (interiorMajorant_tendsto R).add hout

end LambertDigits.Certificates.PureDirectRestoration

#print axioms LambertDigits.Certificates.PureDirectRestoration.restorationError_tendsto_of_outside
