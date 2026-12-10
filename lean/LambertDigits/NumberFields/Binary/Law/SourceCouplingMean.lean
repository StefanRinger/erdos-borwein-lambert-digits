import LambertDigits.NumberFields.Binary.Law.DataSourceModel
import LambertDigits.Arithmetic.Model.CollisionTransfer

/-! # Expectation adapter for the actual source coupling -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.DataSourceModel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

variable {c t : ℕ} (d : PartiallyActiveData c t) {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
  (K : Coupling d C Y s)

def readPath (mask : Fin (k C Y) → Prop)
    (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ)) : Fin (k C Y) → ℕ :=
  fun i => WeightedSourceModel.path Fin.val C Y nz.2 i + WeightedSourceModel.remainderPath d.factors.P₀ d.factors.primeColor Fin.val C Y mask nz.1 i

theorem read_mass {A : Type} (mask : Fin (k C Y) → Prop)
    (f : (Fin (k C Y) → ℕ) → A) (a : A) :
    (((budgetData d K mask).X).image f).mass a =
      (K.law.image (fun nz => f (readPath d mask nz))).mass a := by
  change (((K.law.image (fun nz => (WeightedSourceModel.path Fin.val C Y nz.2,
    WeightedSourceModel.remainderPath d.factors.P₀ d.factors.primeColor Fin.val C Y mask nz.1))).image (fun zv i => zv.1 i + zv.2 i)).image f).mass a = _
  rw [DiscreteDistribution.image_composition_mass,
    DiscreteDistribution.image_composition_mass]
  rfl

/-- Every finite statistic uses the unchanged joint source law. -/
theorem read_mean {A : Type} [Fintype A] (mask : Fin (k C Y) → Prop)
    (f : (Fin (k C Y) → ℕ) → A) (g : A → ℝ) :
    (∑ a, (((budgetData d K mask).X).image f).mass a * g a) =
      K.law.mean (fun nz => g (f (readPath d mask nz))) := by
  simp_rw [read_mass d K mask f]
  exact DiscreteDistribution.mean_image_fintype _ _ _

/-- Exact original arithmetic marginal; no successful-event normalization. -/
theorem arithmetic_mean (f : ℕ → ℝ) (R : ℝ)
    (h0 : ∀ n, 0 ≤ f n) (hR : ∀ n, f n ≤ R) :
    K.law.mean (fun nz => f nz.1) =
      ∑ n ∈ classSample Y s, sampleWeight Y s n * f n := by
  rw [DiscreteDistribution.mean_fst_bounded K.law f R h0 hR]
  calc
    _ = ∑' n, sampleWeight Y s n * f n := by
      apply tsum_congr
      intro n
      rw [WeightedSourceModel.arith_marginal K]
    _ = _ := tsum_eq_sum (fun n hn => by simp only [sampleWeight, if_neg hn, zero_mul])

#print axioms read_mass
#print axioms read_mean
#print axioms arithmetic_mean
end LambertDigits.NumberFields.Binary.Law.DataSourceModel
