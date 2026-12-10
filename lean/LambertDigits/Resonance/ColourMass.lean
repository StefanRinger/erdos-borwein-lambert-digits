import LambertDigits.Resonance.SplitFibres
import LambertDigits.Resonance.CoverageBands
import LambertDigits.MultiValue.Model.PoissonLocalMass

/-! # Colour cards at a fixed Poisson total -/

noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Resonance.Lattice.Colour
open LambertDigits.MultiValue.Model
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open SplitPoisson

/-- The height is retained when the complementary count is central. -/
def tagged (μ m : ℝ) (r j : ℕ) (v : ℤ) (z : Fin 2 → ℕ) : Option ℤ :=
  if |(z 1 : ℝ) - m| ≤ 2 * sqrt μ then some (cardSize 1 r v j (z 0 + z 1)) else none

private theorem half_retained {μ p : ℝ} {n : ℕ} (hμ : 1 ≤ μ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : |(n : ℝ) - μ| ≤ sqrt μ) :
    1 / 2 ≤ retained p (μ / 4) (sqrt 2) n := by
  have hμ' : 0 < μ := by linarith
  have hs : sqrt μ ≤ μ := by nlinarith [sq_sqrt hμ'.le]
  have hvar : (n : ℝ) * p * (1 - p) ≤ 2 * (μ / 4) := by
    rw [mul_assoc]
    calc
      _ ≤ (n : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (p - 1/2)]) (Nat.cast_nonneg n)
      _ ≤ _ := by linarith [(abs_le.mp hn).2]
  have h := retained_lower hp hp' (by positivity : 0 < μ / 4)
    (by positivity : 0 < sqrt 2) (z := n) (by rw [variance]; exact hvar)
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

private theorem complement_bound {μ a b : ℝ} {n : ℕ} {u : Counts}
    (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = μ)
    (hn : |(n : ℝ) - μ| ≤ sqrt μ)
    (hu : u ∈ fibre (a / μ) (μ / 4) (sqrt 2) n) :
    |(u 1 : ℝ) - b| ≤ 2 * sqrt μ := by
  obtain ⟨he, hw⟩ := hu
  have htotal : (u 0 : ℝ) + u 1 = (n : ℝ) := by exact_mod_cast he
  have hr : sqrt 2 * sqrt (2 * (μ / 4)) = sqrt μ := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (2 * (μ / 4)) = μ by ring]
  have hx := (mem_filter.mp hw).2
  rw [hr] at hx
  have hp : a / μ ≤ 1 := (div_le_one hμ).mpr (by linarith)
  have hc : |((n : ℝ) - μ) * (1 - a / μ)| ≤ sqrt μ := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [div_nonneg ha hμ.le])).trans hn
  rw [abs_le] at hc hx ⊢
  have hm : μ * (a / μ) = a := mul_div_cancel₀ _ hμ.ne'
  constructor <;> linarith

/-- The conditional restriction loses at most half the mass, even for
a complementary mean of zero. -/
theorem tagged_total_mass {μ : ℝ} {m : Fin 2 → ℝ} (hμ : 1 ≤ μ)
    (hm : ∀ i, 0 ≤ m i) (he : m 0 + m 1 = μ)
    {r j : ℕ} {v : ℤ} {n : ℕ} (hn : |(n : ℝ) - μ| ≤ sqrt μ)
    {E : Set (Option ℤ)} (hE : some (cardSize 1 r v j n) ∈ E) :
    poissonWeight μ n * (1 / 2) ≤ weightedEventMass (poissonProductWeight m)
      {z | total z = n ∧ tagged μ (m 1) r j v z ∈ E} := by
  have hμ' : 0 < μ := by linarith
  have h := fibre_mass (μ := m) (by rwa [he]) (μ / 4) (sqrt 2) n
  rw [he] at h
  have hp : m 0 / μ ≤ 1 := (div_le_one hμ').mpr (by linarith [hm 1])
  refine (mul_le_mul_of_nonneg_left (half_retained hμ (div_nonneg (hm 0) hμ'.le) hp hn)
    (poissonWeight_pos hμ' n).le).trans ?_
  rw [← h]
  apply weightedEventMass_mono (poissonProductWeight_nonneg hm)
    (hasSum_poissonProductWeight hm).summable
  intro u hu
  have ht : u 0 + u 1 = n := hu.1
  refine ⟨ht, ?_⟩
  rw [tagged, ite_eq_left (complement_bound hμ' (hm 0) (hm 1) he hn hu), ht]
  exact hE

end LambertDigits.Resonance.Lattice.Colour
