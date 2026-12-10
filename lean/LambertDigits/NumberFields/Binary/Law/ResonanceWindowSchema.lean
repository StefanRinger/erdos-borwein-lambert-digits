import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.PartiallyActiveMarksField
import LambertDigits.Certificates.PureExcessWindowSchema
import LambertDigits.Additive.Model.TamePoissonFamily

/-! # Joint windows of all finite marks of the actual field -/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindow
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def windows (r C G R : ℕ) (Y η : ℝ) :
    Finset (Fin (R * G) → Fin (cellCount r C Y η * G)) :=
  markedWindowFamily (words Y η)
    (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) R G

def heightSchema (r C : ℕ) (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (hwide : 2 * R ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    LambertDigits.Probability.WindowScheme (LambertDigits.Probability.Coupling.toCore (PartiallyActiveField.field d r C Y η good K))
      R (1 / 2) R where
  window := fun _ => windowFamily (words Y η)
    (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) R
  distinct := by
    intro s v hv
    obtain ⟨start, _, rfl⟩ := mem_image.mp hv
    exact encoded_window_distinct _ _ _ _ start
  density := fun _ => window_family_density _ _ _ _ hR hwide
  overlap := by
    intro s a
    exact_mod_cast window_family_overlap _ _ _ _ hR a
  singleHits := by
    intro s i z hz v hv
    have hz' : z ∈ sourceAlphabet d r C Y η good s i := hz
    obtain ⟨y, rfl⟩ := (LambertDigits.Certificates.PureDirectLists.mem_alphabet_iff (by decide : 0 < (1 : ℕ))).mp hz'
    obtain ⟨start, _, rfl⟩ := mem_image.mp hv
    exact LambertDigits.Certificates.PureDirectWindows.list_window_single_hit r 1 (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) R (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
      s.val (fun _ ha => dilations_pos ha) (kappa d Y s) (retained Y good s) i.val y start

def markedSchema (r C : ℕ) {G : ℕ} (hG : 0 < G) (Y η : ℝ)
    (R : ℕ) (hR : 0 < R)
    (hwide : 2 * R ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (good : Fin (Q Y) → Prop)
    (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    LambertDigits.Probability.WindowScheme (LambertDigits.Probability.Coupling.toCore (PartiallyActiveMarkField.field d r C Y η good K label))
      (R * G) ((1 / 2 : ℝ) / G) R :=
  windowSchemeWithMarks _ _ (heightSchema d r C Y η R hR hwide good K) hG
    ((PartiallyActiveMarkField.data d r C Y η good K).marked_alphabet_projection label)
    ((PartiallyActiveMarkField.data d r C Y η good K).marked_alphabet_injOn label)

theorem physical_window_width (r C : ℕ) (hr : 0 < r) (R : ℕ) :
    ∀ᶠ Y : ℝ in atTop, 2 * R ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y := by
  filter_upwards [poisson_window_width_eventually C R] with Y hY
  rw [← Nat.mul_sub_left_distrib]
  exact hY.trans (Nat.le_mul_of_pos_left _ hr)

theorem schema_eventually (r C : ℕ) (hr : 0 < r) {G : ℕ} (hG : 0 < G)
    (η : ℝ) (R : ℕ) (hR : 0 < R) {l : Filter ℝ} (hl : l ≤ atTop)
    (label : ∀ Y, Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * G) (k C Y))
    (hF : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
        F Y = PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K (label Y)) :
    ∀ᶠ Y in l, ∃ W : LambertDigits.Probability.WindowScheme (LambertDigits.Probability.Coupling.toCore (F Y))
      (R * G) ((1 / 2 : ℝ) / G) R,
      W.window = fun _ => windows r C G R Y η := by
  filter_upwards [hF, (physical_window_width r C hr R).filter_mono hl] with Y hF hwide
  obtain ⟨K, hFY⟩ := hF
  rw [hFY]
  exact ⟨markedSchema d r C hG Y η R hR hwide (goodClass C Y) (label Y) K, rfl⟩

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindow
