import LambertDigits.Rates.MeanEntropyRate
import LambertDigits.Rates.Endpoints

/-! The genuine optimized short-word entropy endpoint. -/
namespace LambertDigits.Rates.Arithmetic
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
noncomputable section
variable {a : ℕ}

/-- Optimized, at every sufficiently large natural scale. -/
theorem nat_digit_entropy_rate_of_finiteType (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2≤B) (htype : HasFiniteType (logRatio a B)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, ∀ r : ℕ, 0<r →
      entropyDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B)) B r Y ≤
        C*entropyRate (nu d Y)+2*(r:ℝ)/(ell d Y:ℝ) := by
  obtain ⟨κ,c₀,hκ,hc₀,ht⟩ := htype
  obtain ⟨C,hC,hm⟩ := mean_digit_entropy_rate_of_finiteType d hB κ c₀ hκ hc₀ ht
  exact nat_entropy_rate_of_mean_budget d _ hB
    (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt (by omega : 0<B) _ n) hC.le hm

/-- The complete Baker theorem discharges finite type. -/
theorem nat_digit_entropy_rate (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2≤B) (hind : MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, ∀ r : ℕ, 0<r →
      entropyDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B)) B r Y ≤
        C*entropyRate (nu d Y)+2*(r:ℝ)/(ell d Y:ℝ) :=
  nat_digit_entropy_rate_of_finiteType d hB
    (LambertDigits.Resonance.Natural.finiteType_of_independent d.two_le_a hB hind)

#print axioms nat_digit_entropy_rate
end
end LambertDigits.Rates.Arithmetic
