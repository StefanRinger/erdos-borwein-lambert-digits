import LambertDigits.NumberFields.Binary.Law.WeightedRows
import LambertDigits.NumberFields.Binary.Law.ColoredTwoShiftSource
import LambertDigits.NumberFields.Galois.ResonanceMean
import LambertDigits.Additive.Model.TameModelLaws
import LambertDigits.Sieve.Endpoints

/-! # The complete arithmetic source with every weighted prime class

one genuine colored sieve coupling retains the
original integer and the full independent source. Reading the weighted
sum costs no additional error for colors or shifts.
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.DiscreteDistribution
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Law.WeightedSourceModel
variable {ι : Type} [Fintype ι]
set_option backward.isDefEq.respectTransparency false

abbrev activePrimes := LambertDigits.NumberFields.Galois.ActiveSourceModel.activePrimes

/-- The source is the closed colored sieve coupling, including its original integer. -/
abbrev Coupling (P₀ : Set ℕ) (color : ℕ → ι) (C : ℕ) (Y : ℝ) (s : Fin (Q Y)) :=
  ColorModelCoupling (N Y) (lambda Y) (Q Y) (LambertDigits.Additive.Model.TameParameters.candidates C Y)
    (activePrimes P₀ Y) (fun p => color p.val) s

/-- Each site's actual full weighted count. -/
def path (weight : ι → ℕ) (C : ℕ) (Y : ℝ)
    (z : LambertDigits.Additive.Model.TameParameters.Offset C Y × ι → ℕ) (i : Fin (k C Y)) : ℕ :=
  WeightedCount.count weight (fun j => z (offsetEquiv C Y i, j))

/-- One row's true weighted Poisson distribution. -/
def reference (P₀ : Set ℕ) (color : ℕ → ι) (weight : ι → ℕ) (Y : ℝ) :
    DiscreteDistribution ℕ :=
  WeightedCount.law weight (coloredMeans (activePrimes P₀ Y) color)
    (colored_means_nonneg (activePrimes P₀ Y) color)

/-- Existence is uniform in all initial classes and uses the closed sieve theorem. -/
theorem coupling_threshold (P₀ : Set ℕ) (color : ℕ → ι) (C : ℕ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ s : Fin (Q Y), Nonempty (Coupling P₀ color C Y s) := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hM⟩ := LambertDigits.Sieve.model_lemma26_colored
  obtain ⟨Yp, hYp, hParam⟩ := LambertDigits.Additive.Model.TameParameters.lemma26_parameter_threshold C
  have hready : ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (Q Y),
      Nonempty (Coupling P₀ color C Y s) := by
    filter_upwards [eventually_ge_atTop Yp, N_tendsto.eventually_ge_atTop N₀,
      lambda_tendsto.eventually_ge_atTop xi₀] with Y hY hN hxi
    obtain ⟨hlam, hQ, hQN, hlog, hT, hdiam, hP⟩ := hParam Y hY
    intro s
    exact hM (N Y) (lambda Y) hN hxi hlog (Q Y) hQ hQN
      (LambertDigits.Additive.Model.TameParameters.candidates C Y) (activePrimes P₀ Y)
      hT hdiam (fun p hp => hP p (mem_filter.mp hp).1) ι (fun p => color p.val) s
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y₁, le_max_left _ _, fun Y hY => hY₁ Y ((le_max_right _ _).trans hY)⟩

/-- The original integer has exactly the required arithmetic law. -/
theorem arith_marginal {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ}
    {s : Fin (Q Y)} (K : Coupling P₀ color C Y s) (n : ℕ) :
    (K.law.image Prod.fst).mass n = sampleWeight Y s n := by
  rw [image_fst_mass, K.arith_marginal, sample_paper_eq_class_sample]
  simp only [sampleWeight, one_div]

/-- The exact colored second marginal before any observation. -/
theorem full_source_image {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ}
    {s : Fin (Q Y)} (K : Coupling P₀ color C Y s) :
    K.law.image Prod.snd = productLaw (fun vj : LambertDigits.Additive.Model.TameParameters.Offset C Y × ι =>
      poissonDistribution (coloredMeans (activePrimes P₀ Y) color vj.2)
        (colored_means_nonneg (activePrimes P₀ Y) color vj.2)) := by
  apply ext_mass
  intro z
  rw [image_snd_mass]
  exact K.poisson_marginal z

/-- All weighted source rows remain independent with their actual distribution. -/
theorem weighted_source_image {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ}
    {s : Fin (Q Y)} (K : Coupling P₀ color C Y s) (weight : ι → ℕ) :
    K.law.image (fun nz => path weight C Y nz.2) =
      productLaw (fun _ : Fin (k C Y) => reference P₀ color weight Y) := by
  calc
    _ = (K.law.image Prod.snd).image (path weight C Y) := (image_composition _ _ _).symm
    _ = _ := by
      rw [full_source_image K]
      exact WeightedCount.rows_image_reindex (offsetEquiv C Y) weight _ _

/-- Each observed row has precisely the complete weighted count law. -/
theorem weighted_coordinate_image {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ}
    {s : Fin (Q Y)} (K : Coupling P₀ color C Y s) (weight : ι → ℕ) (i : Fin (k C Y)) :
    K.law.image (fun nz => path weight C Y nz.2 i) = reference P₀ color weight Y := by
  calc
    _ = (K.law.image (fun nz => path weight C Y nz.2)).image (fun z => z i) :=
      (image_composition _ _ _).symm
    _ = _ := by rw [weighted_source_image]; exact product_law_image_coordinate _ i

/-- The same global error event controls every weighted site at once. -/
theorem weighted_error {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ}
    {s : Fin (Q Y)} (K : Coupling P₀ color C Y s) (weight : ι → ℕ) :
    K.law.eventMass (fun nz =>
      (fun i : Fin (k C Y) => weightedWindowCount (activePrimes P₀ Y) color weight
        (nz.1 + i.val)) ≠ path weight C Y nz.2) ≤ 4 / lambda Y^4 := by
  apply le_trans ?_ K.error
  apply event_mass_mono
  intro nz hne heq
  apply hne
  rw [← heq]
  funext i
  exact (weighted_color_count _ _ color weight nz.1 (offsetEquiv C Y i)).symm

#print axioms coupling_threshold
#print axioms weighted_source_image
#print axioms weighted_error
end LambertDigits.NumberFields.Binary.Law.WeightedSourceModel
