import LambertDigits.Binary.ProxyFirstMoment
import LambertDigits.Foundations.Canonical.Binary.ProxyKernelParameter
import LambertDigits.Poisson.Hits.WindowMarksMean
import LambertDigits.Poisson.Hits.WindowRates

/-!
# Full marked window geometry of the scaled proxy model

Every target-height window contains every finite mark. The original window
family and all initial classes are retained. The single-hit condition is
proved for every hypothetical read value of the actual scaled lists.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyWindowKernel
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- The original unmarked window construction applies to the actual scaled list
alphabet: only multiples of the read value are used. -/
def heightSchema {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (hwide : 2 * R ≤ ell Y - x0 Y) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.WindowScheme (arithToKernel (ProxyModel.coupledField hτ Y η good K)) R (1 / 2) R where
  window := fun _ => windowFamily (words Y η) (x0 Y) (ell Y) R
  distinct := by
    intro s v hv
    obtain ⟨z, _, rfl⟩ := mem_image.mp hv
    exact encoded_window_distinct _ _ _ _ z
  density := fun _ => window_family_density _ _ _ _ hR hwide
  overlap := by
    intro s v
    exact_mod_cast window_family_overlap _ _ _ _ hR v
  singleHits := by
    intro s i z hz v hv
    have hz' : z ∈ ProxyModel.sourceAlphabet τ Y η good s i := hz
    obtain ⟨y, rfl⟩ := (ProxyLists.mem_alphabet_iff hτ).mp hz'
    obtain ⟨start, _, rfl⟩ := mem_image.mp hv
    exact minus_window_single_hits (words Y η) (x0 Y) (ell Y) R (LPrime Y) s.val
      (fun _ hd => dilations_pos hd) (fun v i => τ * kappa Y s v i)
      (retained Y good s) i.val (τ * y) start

def markedSchema {τ G : ℕ} (hτ : 0 < τ) (hG : 0 < G)
    (Y η : ℝ) (R : ℕ) (hR : 0 < R) (hwide : 2 * R ≤ ell Y - x0 Y)
    (good : Fin (Q Y) → Prop)
    (label : Fin (Q Y) → Fin (k Y) → Fin (J Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.WindowScheme
      (arithToKernel (ProxyMarkField.coupledField hτ Y η good label K))
      (R * G) ((1 / 2 : ℝ) / G) R := by
  apply windowSchemeWithMarks (arithToKernel (ProxyModel.coupledField hτ Y η good K))
    (arithToKernel (ProxyMarkField.coupledField hτ Y η good label K))
    (heightSchema hτ Y η R hR hwide good K) hG
  · intro s i z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    rw [marks_list_projection_lift]
    exact hv
  · intro s i z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    exact marks_list_lift_proj_inj_on _ _

def windows (G R : ℕ) (Y : ℝ) :
    Finset (Fin (R * G) → Fin (J Y (1 / 2) * G)) :=
  markedWindowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R G

theorem schema_eventually {τ G : ℕ} (hτ : 0 < τ) (hG : 0 < G)
    (R : ℕ) (hR : 0 < R) {l : Filter ℝ} (hl : l ≤ atTop)
    (label : ∀ Y, Fin (Q Y) → Fin (k Y) → Fin (J Y (1 / 2)) → Fin G)
    (F : ∀ Y, ReadField (Fin (Q Y)) (J Y (1 / 2) * G) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = ProxyMarkField.coupledField hτ Y (1 / 2) (goodClass Y) (label Y) K) :
    ∀ᶠ Y in l, ∃ W : LambertDigits.Probability.WindowScheme (arithToKernel (F Y))
      (R * G) ((1 / 2 : ℝ) / G) R, W.window = fun _ => windows G R Y := by
  filter_upwards [hF, (minus_window_width_eventually R).filter_mono hl] with Y hFY hwide
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  exact ⟨markedSchema hτ hG Y (1 / 2) R hR hwide (goodClass Y) (label Y) K, rfl⟩

/-- Totalization before the eventual coupling threshold is harmless. -/
def nullField (G : ℕ) (Y : ℝ) : ReadField (Fin (Q Y)) (J Y (1 / 2) * G) (k Y) where
  π := initialWeight Y
  admissible := fun _ _ => {∅}
  P := fun _ x => if x = (fun _ => ∅) then 1 else 0
  q := fun _ _ z => if z = ∅ then 1 else 0
  π_nonneg := initial_weight_nonneg Y
  π_sum := initial_weight_sum Y
  P_nonneg := by intro s x; split_ifs <;> norm_num
  P_sum := by intro s; simp
  pAdmissible := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx
  q_nonneg := by intro s i z; split_ifs <;> norm_num
  q_sum := by intro s i; simp
  qAdmissible := by intro s i z hz; simp only [mem_singleton] at hz; simp [hz]
  P_ll_q := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx

def modelFamily {τ G : ℕ} (hτ : 0 < τ) (Y : ℝ)
    (label : Fin (Q Y) → Fin (k Y) → Fin (J Y (1 / 2)) → Fin G) :
    ReadField (Fin (Q Y)) (J Y (1 / 2) * G) (k Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) then
    ProxyMarkField.coupledField hτ Y (1 / 2) (goodClass Y) label (Classical.choice h)
  else nullField G Y

theorem modelFamily_eventually {τ G : ℕ} (hτ : 0 < τ) (h26 : modelLemma26)
    (label : ∀ Y, Fin (Q Y) → Fin (k Y) → Fin (J Y (1 / 2)) → Fin G) :
    ∀ᶠ Y : ℝ in atTop, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      modelFamily hτ Y (label Y) =
        ProxyMarkField.coupledField hτ Y (1 / 2) (goodClass Y) (label Y) K := by
  obtain ⟨Y₀, _, hY₀⟩ := h26
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [modelFamily, dif_pos h]⟩

/-- The actual finite-mark S-W conclusion. The only arithmetic input still
visible here is the upper pair excess for the actual model; the first
moment and all reference, geometry and entropy estimates are proved. -/
theorem finite_proxy_window_error_tendsto
    {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (R : ℕ) (hR : 0 < R)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y))
      (J Y (1 / 2) * ProxyMarkTargets.size (q := q) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = ProxyMarkLoss.field d sites k₀ hq Y (1 / 2) (goodClass Y) K)
    (hpair : Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (ProxyMarkTargets.target d sites k₀ hq Y (1 / 2))) /
        (J Y (1 / 2) * ProxyMarkTargets.size (q := q) d sites k₀ : ℕ))) l (𝓝 0))
    (theta : ℝ → Fin (R * ProxyMarkTargets.size (q := q) d sites k₀) → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => windows (ProxyMarkTargets.size (q := q) d sites k₀) R Y)
      (ProxyMarkTargets.target d sites k₀ hq Y (1 / 2)) (theta Y)) l (𝓝 0) := by
  let G := ProxyMarkTargets.size (q := q) d sites k₀
  let label := fun Y => ProxyMarkTargets.sourceLabel d sites k₀ hq Y (1 / 2)
  have hG : 0 < G := Fintype.card_pos_iff.mpr
    ⟨ProxyMarkTargets.periodicLabel d sites k₀ hq 0⟩
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  have hF' : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = ProxyMarkField.coupledField hq Y (1 / 2) (goodClass Y) (label Y) K := hF
  refine window_error_tendsto_moments l
    (I := fun Y => I Y (1 / 2)) (c := ProxyModel.scaledCodegree q) (mStar := mStar)
    (fun Y => arithToKernel (F Y))
    (fun Y => arrayMultiplicity Y (1 / 2) (goodClass Y))
    1 R ((1 / 2 : ℝ) / G) (1 / G)
    (Nat.mul_pos hR hG) (by norm_num) (by exact_mod_cast hR) (by positivity)
    (fun Y _ => windows G R Y) (fun Y => ProxyMarkTargets.target d sites k₀ hq Y (1 / 2))
    eta0 theta
    (ProxyKernelParameter.proxy_kernel_geometry_eventually hq label hl F hF') ?_ ?_ ?_
    (ProxyKernelParameter.proxy_kernel_reference_eventually hq label hl F hF')
    (schema_eventually hq hG R hR hl label F hF') ?_ ?_
    ((ProxyKernelParameter.proxy_incidence_cell_ratio G).mono_left hl)
    (ProxyKernelParameter.proxy_kernel_codegree_budget_tendsto hq hG label hl F hF')
    (ProxyKernelParameter.proxy_kernel_s2_star_tendsto hq hG label hl F hF') ?_ ?_
  · exact (minus_cell_incidence_pos.filter_mono hl).mono (fun _ h => Nat.mul_pos h.1 hG)
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.1)
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.2.1)
  · exact Eventually.of_forall (fun Y s v =>
      (ProxyMarkTargets.target_bounds d sites k₀ hq hprime Y (1 / 2) s v).1)
  · exact Eventually.of_forall (fun Y s v =>
      (ProxyMarkTargets.target_bounds d sites k₀ hq hprime Y (1 / 2) s v).2)
  · simpa only [arith_to_kernel_flambda, arith_to_kernel_qlambda] using
      ProxyFirstMoment.actual_weighted_first_minus_square d sites k₀ hq hprime hl F hF
  · simpa only [arith_to_kernel_p2, arith_to_kernel_qlambda] using hpair

#print axioms heightSchema
#print axioms markedSchema
#print axioms schema_eventually
#print axioms modelFamily_eventually
#print axioms finite_proxy_window_error_tendsto

end LambertDigits.Binary.ProxyWindowKernel
