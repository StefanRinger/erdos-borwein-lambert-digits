import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceUField
import LambertDigits.NumberFields.Binary.Law.ResonanceWindowFamily

/-! # Joint windows after a predetermined support filter -/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law
namespace ListData
variable {S : Type} [Fintype S] {J k : ℕ} (D : ListData S J k)

def filteredSchema (keep : S → Fin k → Fin J → Prop)
    {R : ℕ} {κ bw : ℝ} (W : LambertDigits.Probability.WindowScheme (LambertDigits.Probability.Coupling.toCore D.field) R κ bw) :
    LambertDigits.Probability.WindowScheme (LambertDigits.Probability.Coupling.toCore (D.filtered keep).field) R κ bw where
  window := W.window
  distinct := W.distinct
  density := W.density
  overlap := W.overlap
  singleHits := by
    intro s i z hz v hv
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
    apply (card_le_card ?_).trans (W.singleHits s i z' hz' v hv)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hj).2).1⟩
end ListData

namespace PartiallyActiveUField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def markedSchema (r C R : ℕ) (Y η : ℝ) (W : ℕ) (hW : 0 < W)
    (hwide : 2 * W ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    LambertDigits.Probability.WindowScheme (LambertDigits.Probability.Coupling.toCore (field d r C R Y η good K))
      (W * ((c ^ r) ^ R)) ((1 / 2 : ℝ) / (((c ^ r) ^ R : ℕ) : ℝ)) W :=
  windowSchemeWithMarks _ _
    (LambertDigits.NumberFields.Binary.Law.ListData.filteredSchema (PartiallyActiveMarkField.data d r C Y η good K)
      (keepSupport d r C Y η)
      (PartiallyActiveWindow.heightSchema d r C Y η W hW hwide good K))
    (modulus_pos d r R)
    ((data d r C Y η good K).marked_alphabet_projection (residueLabel d r C R Y η))
    ((data d r C Y η good K).marked_alphabet_injOn (residueLabel d r C R Y η))

theorem schema_eventually (r C R : ℕ) (hr : 0 < r) (η : ℝ)
    (W : ℕ) (hW : 0 < W) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * ((c ^ r) ^ R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
        F Y = field d r C R Y η (goodClass C Y) K) :
    ∀ᶠ Y in l, ∃ V : LambertDigits.Probability.WindowScheme (LambertDigits.Probability.Coupling.toCore (F Y))
      (W * ((c ^ r) ^ R)) ((1 / 2 : ℝ) / (((c ^ r) ^ R : ℕ) : ℝ)) W,
      V.window = fun _ => PartiallyActiveWindow.windows r C ((c ^ r) ^ R) W Y η := by
  filter_upwards [hmodel, (PartiallyActiveWindow.physical_window_width r C hr W).filter_mono hl]
    with Y hF hwide
  obtain ⟨K, hFK⟩ := hF
  rw [hFK]
  exact ⟨markedSchema d r C R Y η W hW hwide (goodClass C Y) K, rfl⟩

def modelFamily (r C R : ℕ) (Y η : ℝ) :
    ReadField (Fin (Q Y)) (cellCount r C Y η * ((c ^ r) ^ R)) (k C Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) then
    field d r C R Y η (goodClass C Y) (Classical.choice h)
  else PartiallyActiveWindow.nullField _ _ Y

theorem modelFamily_eventually (r C R : ℕ) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
        modelFamily d r C R Y η = field d r C R Y η (goodClass C Y) K := by
  obtain ⟨Y₀, _, hY₀⟩ := DataSourceModel.coupling_threshold d C
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [modelFamily, dif_pos h]⟩

end PartiallyActiveUField
end LambertDigits.NumberFields.Binary.Law
