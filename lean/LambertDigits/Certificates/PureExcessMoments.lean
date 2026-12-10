import LambertDigits.Certificates.PureExcessSquareMoment
import LambertDigits.Certificates.PureExcessFirstMoment

/-! First-minus-square moment at the literal physical-cell normalization. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectMoments
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding PureDirectTargets PureDirectModel PureDirectLoss
set_option backward.isDefEq.respectTransparency false

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < phasePeriod r t)

include hr ht in
theorem field_square_error (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (hmargin : x0 Y ≤ ell Y) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    |(PureDirectLoss.field d sites k₀ ht hq Y η (goodClass Y) K).qTarget
        (target d sites k₀ Y η)-(J Y η : ℝ)*squareMass (r := r) (t := t) d sites k₀| ≤
      (M Y η : ℝ)*size (r := r) (t := t) d sites k₀*(2*t) := by
  let C := (J Y η : ℝ)*squareMass (r := r) (t := t) d sites k₀
  let E := (M Y η : ℝ)*size (r := r) (t := t) d sites k₀*(2*t)
  have hh := sum_le_sum (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_le_mul_of_nonneg_left
      (target_square_sum_error d sites k₀ hr ht hprime Y η hmargin s)
      (initial_weight_nonneg Y s))
  have hC : (∑ s : Fin (Q Y), initialWeight Y s*C)=C := by
    rw [← sum_mul,initial_weight_sum,one_mul]
  have hE : (∑ s : Fin (Q Y), initialWeight Y s*E)=E := by
    rw [← sum_mul,initial_weight_sum,one_mul]
  change |(∑ s : Fin (Q Y), initialWeight Y s*
    ∑ v : Fin (cellCount r Y η*size (r := r) (t := t) d sites k₀),
      (target d sites k₀ Y η s v)^2)-C| ≤ E
  rw [← hC,← sum_sub_distrib]
  calc
    _ ≤ ∑ s : Fin (Q Y),
        |initialWeight Y s*(∑ v, (target d sites k₀ Y η s v)^2-C)| := by
      simpa only [mul_sub] using abs_sum_le_sum_abs
        (fun s : Fin (Q Y) => initialWeight Y s*(∑ v,(target d sites k₀ Y η s v)^2-C)) univ
    _ = ∑ s : Fin (Q Y), initialWeight Y s*
        |(∑ v,(target d sites k₀ Y η s v)^2)-C| := by
      simp only [abs_mul,abs_of_nonneg (initial_weight_nonneg Y _)]
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s*E := hh
    _ = E := hE

theorem physical_boundary_rate_tendsto (G t : ℕ) :
    Tendsto (fun Y => (M Y (1/2) : ℝ)*G*(2*t)/J Y (1/2)) atTop (𝓝 0) := by
  have hell : Tendsto (fun Y => (ell Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ell_tendsto
  have hh := (tendsto_inv_atTop_zero.comp hell).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub x0_div_ell_tendsto) (by norm_num)
  norm_num only [sub_zero,zero_div] at hh
  have h := hh.const_mul ((G : ℝ)*(2*t))
  norm_num only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_x0_lt_ell] with Y hmargin
  have he : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hmargin).ne'
  have hM : (M Y (1/2) : ℝ) ≠ 0 := by
    exact_mod_cast (M_pos Y (by norm_num : (0 : ℝ)<1/2) (by norm_num : (1/2 : ℝ)≤1)).ne'
  have hd : (ell Y : ℝ)-x0 Y ≠ 0 := by
    have hx : (x0 Y : ℝ)<ell Y := by exact_mod_cast hmargin
    linarith
  change ((G : ℝ)*(2*t))*((ell Y : ℝ)⁻¹/(1-(x0 Y : ℝ)/ell Y))=_
  unfold J
  simp only [Nat.cast_mul,Nat.cast_sub hmargin.le]
  field_simp

include hr ht in
theorem actual_square_moment (hprime : ∀ p ∈ sites, Nat.Prime p)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r := r) (t := t) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = PureDirectLoss.field d sites k₀ ht hq Y (1/2) (goodClass Y) K) :
    Tendsto (fun Y => (F Y).qTarget (target d sites k₀ Y (1/2))/J Y (1/2)) l
      (𝓝 (squareMass (r := r) (t := t) d sites k₀)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    ((physical_boundary_rate_tendsto (size (r := r) (t := t) d sites k₀) t).mono_left hl)
  filter_upwards [hF,minus_cell_incidence_pos.filter_mono hl,
    eventually_x0_lt_ell.filter_mono hl] with Y hFY hJI hmargin
  obtain ⟨K,hK⟩ := hFY
  rw [hK]
  have hJ : (0 : ℝ)<J Y (1/2) := by exact_mod_cast hJI.1
  have hh := div_le_div_of_nonneg_right
    (field_square_error d sites k₀ hr ht hq hprime Y (1/2) hmargin.le K) hJ.le
  rw [Real.norm_eq_abs]
  have he (A C : ℝ) : A/(J Y (1/2) : ℝ)-C =
      (A-(J Y (1/2) : ℝ)*C)/J Y (1/2) := by field_simp
  rw [he,abs_div,abs_of_pos hJ]
  exact hh

include hr ht in
theorem actual_weighted_first_minus_square (hprime : ∀ p ∈ sites, Nat.Prime p)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r := r) (t := t) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = PureDirectLoss.field d sites k₀ ht hq Y (1/2) (goodClass Y) K) :
    Tendsto (fun Y =>
      ((F Y).fTarget (target d sites k₀ Y (1/2))-
        (F Y).qTarget (target d sites k₀ Y (1/2)))/
        (cellCount r Y (1/2)*size (r := r) (t := t) d sites k₀ : ℕ)) l (𝓝 0) := by
  have hFirst := actual_first_moment d sites k₀ hr ht hq hprime hl F hF
  have hQ := actual_square_moment d sites k₀ hr ht hq hprime hl F hF
  have h := ((hFirst.mul (minus_incidence_cell_ratio.mono_left hl)).sub hQ).div_const
    ((r : ℝ)*size (r := r) (t := t) d sites k₀)
  simp only [squareMass,mul_one,sub_self,zero_div] at h
  apply h.congr'
  filter_upwards [minus_cell_incidence_pos.filter_mono hl] with Y hJI
  have hI : (I Y (1/2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  conv_rhs => arg 2; rw [cellCount_eq]
  push_cast
  field_simp

end LambertDigits.Certificates.PureDirectMoments

#print axioms LambertDigits.Certificates.PureDirectMoments.actual_weighted_first_minus_square
