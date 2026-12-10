import LambertDigits.NumberFields.Galois.ResonanceSourceModel
import LambertDigits.Arithmetic.Model.CollisionTransfer

/-! # Expectation adapter for the actual source coupling -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois.ActiveSourceModel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

variable {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
  (K : Coupling P₀ C Y s)

def readPath (mask : Fin (k C Y) → Prop)
    (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y → ℕ)) : Fin (k C Y) → ℕ :=
  fun i => poissonPathEquiv C Y nz.2 i + remainderPath P₀ C Y mask nz.1 i

theorem read_mass {A : Type} (mask : Fin (k C Y) → Prop)
    (f : (Fin (k C Y) → ℕ) → A) (a : A) :
    (((budgetData K mask).X).image f).mass a =
      (K.law.image (fun nz => f (readPath (P₀ := P₀) mask nz))).mass a := by
  change (((K.law.image (fun nz => (poissonPathEquiv C Y nz.2,
    remainderPath P₀ C Y mask nz.1))).image (fun zv i => zv.1 i + zv.2 i)).image f).mass a = _
  rw [DiscreteDistribution.image_composition_mass,
    DiscreteDistribution.image_composition_mass]
  rfl

/-- Every finite statistic uses the unchanged joint source law. -/
theorem read_mean {A : Type} [Fintype A] (mask : Fin (k C Y) → Prop)
    (f : (Fin (k C Y) → ℕ) → A) (g : A → ℝ) :
    (∑ a, (((budgetData K mask).X).image f).mass a * g a) =
      K.law.mean (fun nz => g (f (readPath (P₀ := P₀) mask nz))) := by
  simp_rw [read_mass K mask f]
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
      rw [DiscreteDistribution.image_fst_mass, K.arith_marginal]
    _ = _ := tsum_eq_sum (fun n hn => by simp only [sampleWeight, if_neg hn, zero_mul])

#print axioms read_mass
#print axioms read_mean
#print axioms arithmetic_mean
end LambertDigits.NumberFields.Galois.ActiveSourceModel
