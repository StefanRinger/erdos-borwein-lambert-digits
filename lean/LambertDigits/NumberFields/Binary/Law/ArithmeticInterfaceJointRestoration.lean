import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointMeans
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowRestorationRates
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointModelWindows

/-! # Complete actual U-windows from the original Ex_R -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem restorationError_eventually_le (r C R:ℕ) (hr:0<r)
    (η:ℝ) (hη:0<η) (hηhalf:η≤1/2) (W:ℕ) (hW:0<W) :
    ∀ᶠ Y:ℝ in atTop,
      ∀K:∀s:Fin (Q Y),DataSourceModel.Coupling d C Y s,
      ∀theta:Fin (W*((c^r)^R))→ℝ,
      restorationError d r C R Y η (PartiallyActiveUField.field d r C R Y η (goodClass C Y) K) W theta ≤
        PartiallyActiveWindowTransfer.restorationMajorant d r C W η Y := by
  filter_upwards [LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    PartiallyActiveWindow.physical_window_width r C hr W,eventually_four_Q_le_N,
    lambda_tendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1,
    eventually_p_le_window_upper,P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id)]
      with Y hx hwide hN hlam hnu hPU hS
  intro K theta
  have hJ:=LambertDigits.Additive.Model.TameParameters.J_pos C Y hη (by linarith) hx
  have hJphys:0<cellCount r C Y η := by
    rw [PartiallyActiveClassField.physical_cellCount]
    exact Nat.mul_pos hr hJ
  have hdQ:∀a∈words Y η,a∣Q Y := by
    intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (by nlinarith [D_pos Y]))
  have hV:0<(PartiallyActiveWindow.windows r C ((c^r)^R) W Y η).card := by
    unfold PartiallyActiveWindow.windows
    rw [card_marked_window_family _ _ _ _ _ (PartiallyActiveUField.modulus_pos d r R)]
    have hd:(1/2:ℝ)*cellCount r C Y η≤
      ((windowFamily (words Y η) (r*LambertDigits.Additive.Model.TameParameters.x0 C Y) (r*ell Y) W).card:ℝ) :=
      window_family_density _ _ _ _ hW hwide
    have hp:(0:ℝ)<cellCount r C Y η := by exact_mod_cast hJphys
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<(1/2:ℝ)*cellCount r C Y η) hd)
  have ht:=restorationError_transfer d r C R Y η K hdQ hPU
    (fun p hp=>(le_sup (f:=id) hp).trans hS) W hV theta
  have hd:=deletionMean_le d r C R hr Y η
    (by linarith [Nat.cast_nonneg (α:=ℝ) (Q Y)]) W hW hJ hwide
    (windowVectorTest theta) (fun _=>(norm_window_vector_test _ _).le)
  have ho:=outsideMean_le d r C R hr Y η W hW hJphys hwide
    (windowVectorTest theta) (fun _=>(norm_window_vector_test _ _).le) hdQ
  unfold PartiallyActiveWindowTransfer.restorationMajorant
  linarith

theorem restorationError_tendsto (r C R:ℕ) (hr:0<r)
    (hC:(d.initialExponent:ℝ)+d.C≤C) (hC1:1≤C)
    {η:ℝ} (hη:0<η) (hηhalf:η≤1/2) {l:Filter ℝ} (hl:l≤atTop)
    (F:∀ Y,ReadField (Fin (Q Y)) (cellCount r C Y η*((c^r)^R)) (k C Y))
    (hmodel:∀ᶠ Y in l,∃K:∀s:Fin (Q Y),DataSourceModel.Coupling d C Y s,
      F Y=PartiallyActiveUField.field d r C R Y η (goodClass C Y) K)
    (W:ℕ) (hW:0<W) (theta:ℝ→Fin (W*((c^r)^R))→ℝ) :
    Tendsto (fun Y=>restorationError d r C R Y η (F Y) W (theta Y)) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun Y=>restorationError_nonneg d r C R Y η (F Y) W _)) _
    ((PartiallyActiveWindowTransfer.restorationMajorant_tendsto d r C W hC hC1 η hη hηhalf).mono_left hl)
  filter_upwards [hmodel,(restorationError_eventually_le d r C R hr η hη hηhalf W hW).filter_mono hl]
    with Y hF hb
  obtain ⟨K,hK⟩:=hF
  rw [hK]
  exact hb K (theta Y)

def targetKernel (r C R:ℕ) (Y η:ℝ) (s:Fin (Q Y)) {W:ℕ}
    (v:Fin W→Fin (cellCount r C Y η*((c^r)^R))) (theta:Fin W→ℝ) : ℂ :=
  Complex.exp (∑ j,(PartiallyActiveUField.limitTarget d r C R Y η s (v j):ℂ)*
    (Complex.exp (Complex.I*(theta j:ℂ))-1))

def sourceError (r C R:ℕ) (Y η:ℝ) (W:ℕ) (theta:Fin (W*((c^r)^R))→ℝ) : ℝ :=
  ∑ s,initialWeight Y s*((∑ v∈PartiallyActiveWindow.windows r C ((c^r)^R) W Y η,
    ‖fullWindowChar d r C R Y η s v theta-targetKernel d r C R Y η s v theta‖)/
      (PartiallyActiveWindow.windows r C ((c^r)^R) W Y η).card)

theorem sourceError_nonneg (r C R:ℕ) (Y η:ℝ) (W:ℕ) (theta:Fin (W*((c^r)^R))→ℝ) :
    0≤sourceError d r C R Y η W theta :=
  sum_nonneg (fun s _=>mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg (fun _ _=>norm_nonneg _)) (Nat.cast_nonneg _)))

theorem sourceError_le (r C R:ℕ) (Y η:ℝ)
    (F:ReadField (Fin (Q Y)) (cellCount r C Y η*((c^r)^R)) (k C Y))
    (hπ:∀s,F.π s=initialWeight Y s) (W:ℕ) (theta:Fin (W*((c^r)^R))→ℝ) :
    sourceError d r C R Y η W theta ≤ restorationError d r C R Y η F W theta+
      windowErrorFamily (LambertDigits.Probability.Coupling.toCore F)
        (fun _=>PartiallyActiveWindow.windows r C ((c^r)^R) W Y η)
        (PartiallyActiveUField.limitTarget d r C R Y η) theta := by
  unfold sourceError restorationError windowErrorFamily
  simp only [LambertDigits.Probability.Coupling.to_core_pi,hπ]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [←mul_add,←add_div,←sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro v _
  have hh:=norm_sub_le_norm_sub_add_norm_sub (fullWindowChar d r C R Y η s v theta)
    ((LambertDigits.Probability.Coupling.toCore F).windowChar s v theta) (targetKernel d r C R Y η s v theta)
  rw [norm_sub_rev (fullWindowChar d r C R Y η s v theta)
    ((LambertDigits.Probability.Coupling.toCore F).windowChar s v theta)] at hh
  exact hh

theorem actual_joint_windows_of_paperExcess {r:ℕ} (hr:0<r) (C R:ℕ) (hR:0<R)
    (hC:(d.initialExponent:ℝ)+d.C≤C) (htC:2 * (t * DataSourceModel.bound d) ≤ C)
    {l:Filter ℝ} (hl:l≤atTop) (hex:Tendsto (d.paperExcess r R) l (𝓝 0))
    (F:∀ Y,ReadField (Fin (Q Y)) (cellCount r C Y (1/2)*((c^r)^R)) (k C Y))
    (hmodel:∀ᶠ Y in l,∃K:∀s:Fin (Q Y),DataSourceModel.Coupling d C Y s,
      F Y=PartiallyActiveUField.field d r C R Y (1/2) (goodClass C Y) K)
    (W:ℕ) (hW:0<W) (theta:ℝ→Fin (W*((c^r)^R))→ℝ) :
    Tendsto (fun Y=>sourceError d r C R Y (1/2) W (theta Y)) l (𝓝 0) := by
  have hC':d.C≤(C:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) d.initialExponent]
  have hC1:1≤C := by
    obtain ⟨Y, hY⟩ := ((DataSourceModel.mean_tendsto d).eventually_ge_atTop 2).exists
    obtain ⟨i, hi, _⟩ := DataSourceModel.exists_large_class d hY
    have hb : 0 < DataSourceModel.bound d := hi.trans_le (WeightedSourceModel.weight_le_bound Fin.val i)
    have ht := Nat.mul_pos d.one_le_t hb
    omega
  have hrest:=restorationError_tendsto d r C R hr hC hC1 (by norm_num : (0:ℝ)<1/2)
    le_rfl hl F hmodel W hW theta
  have hkernel:=PartiallyActiveUField.finite_windows_of_paperExcess d hr C R hR hC' htC hl hex F hmodel W hW theta
  apply squeeze_zero' (Eventually.of_forall (fun Y=>sourceError_nonneg d r C R Y (1/2) W _)) _
    (by simpa only [zero_add] using hrest.add hkernel)
  filter_upwards [hmodel] with Y hF
  obtain ⟨K,hK⟩:=hF
  apply sourceError_le d r C R Y (1/2) (F Y) _ W (theta Y)
  intro s
  rw [hK]
  rfl

/-- A total original family; no coupling remains as an input. -/
theorem joint_windows_of_paperExcess {r:ℕ} (hr:0<r) (C R:ℕ) (hR:0<R)
    (hC:(d.initialExponent:ℝ)+d.C≤C) (htC:2 * (t * DataSourceModel.bound d) ≤ C)
    {l:Filter ℝ} (hl:l≤atTop) (hex:Tendsto (d.paperExcess r R) l (𝓝 0))
    (W:ℕ) (hW:0<W) (theta:ℝ→Fin (W*((c^r)^R))→ℝ) :
    Tendsto (fun Y=>sourceError d r C R Y (1/2) W (theta Y)) l (𝓝 0) :=
  actual_joint_windows_of_paperExcess d hr C R hR hC htC hl hex
    (fun Y=>PartiallyActiveUField.modelFamily d r C R Y (1/2))
    ((PartiallyActiveUField.modelFamily_eventually d r C R (1/2)).filter_mono hl) W hW theta

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
