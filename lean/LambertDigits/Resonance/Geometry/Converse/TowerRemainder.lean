import LambertDigits.Resonance.Geometry.Converse.LocalCharts

/-!
# The actual lower tower tail

Selected lower heights are separated by k+1; reserve heights lie at
least H below the pivot. The bounds hold for every assignment of the
positive coefficients and hence on the whole conditional prefix class.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

theorem zpow_height_gap (a : ℝ) (ha : 0 < a) (q : ℤ) (k i : ℕ) :
    a ^ (q - (k + 1 : ℕ) * (i + 1 : ℕ)) =
      a ^ q * (a ^ (-((k + 1 : ℕ) : ℤ))) ^ (i + 1) := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ha.ne']
  congr 1

/-- Literal geometric series for the lower selected cards. -/
theorem selected_tower_tail_le
    {a ρmax : ℝ} (ha : 1 < a) (hρ : 0 ≤ ρmax)
    (q₀ : ℤ) (k R : ℕ) (q : ℕ → ℤ) (ρ : ℕ → ℝ)
    (hq : ∀ i ∈ range R, q i ≤ q₀ - (k + 1 : ℕ) * (i + 1 : ℕ))
    (hρmax : ∀ i ∈ range R, ρ i ≤ ρmax) :
    (∑ i ∈ range R, ρ i * a ^ (q i)) ≤
      ρmax * a ^ q₀ *
        (a ^ (-((k + 1 : ℕ) : ℤ)) / (1 - a ^ (-((k + 1 : ℕ) : ℤ)))) := by
  have ha₀ : 0 < a := by linarith
  let r : ℝ := a ^ (-((k + 1 : ℕ) : ℤ))
  have hr₀ : 0 ≤ r := (zpow_pos ha₀ _).le
  have hr₁ : r < 1 := zpow_lt_one_of_neg₀ ha (by omega)
  have hs := ((hasSum_geometric_of_lt_one hr₀ hr₁).mul_left r).mul_left (ρmax * a ^ q₀)
  have hpoint : ∀ i ∈ range R,
      ρ i * a ^ (q i) ≤ (ρmax * a ^ q₀) * (r * r ^ i) := by
    intro i hi
    calc
      ρ i * a ^ (q i) ≤ ρmax * a ^ (q i) :=
        mul_le_mul_of_nonneg_right (hρmax i hi) (zpow_pos ha₀ _).le
      _ ≤ ρmax * a ^ (q₀ - (k + 1 : ℕ) * (i + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ ha.le (hq i hi)) hρ
      _ = (ρmax * a ^ q₀) * (r * r ^ i) := by
        rw [zpow_height_gap a ha₀ q₀ k i, pow_succ]
        dsimp only [r]
        ring
  have hsum := (sum_le_sum hpoint).trans
    (sum_le_hasSum (range R) (fun i hi => by positivity) hs)
  simpa only [div_eq_mul_inv, r] using hsum

/-- The whole reserve is charged by its actual cardinality. -/
theorem reserve_tower_tail_le {ι : Type*} [DecidableEq ι]
    {a ρmax : ℝ} (ha : 1 < a) (hρ : 0 ≤ ρmax)
    (q₀ : ℤ) (H : ℕ) (T : Finset ι) (q : ι → ℤ) (ρ : ι → ℝ)
    (hq : ∀ i ∈ T, q i ≤ q₀ - H)
    (hρmax : ∀ i ∈ T, ρ i ≤ ρmax) :
    (∑ i ∈ T, ρ i * a ^ (q i)) ≤
      ρmax * a ^ q₀ * ((T.card : ℝ) * a ^ (-(H : ℤ))) := by
  have ha₀ : 0 < a := by linarith
  calc
    (∑ i ∈ T, ρ i * a ^ (q i)) ≤ ∑ _i ∈ T, ρmax * a ^ (q₀ - H) := by
      apply sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_right (hρmax i hi) (zpow_pos ha₀ _).le).trans
        (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ ha.le (hq i hi)) hρ)
    _ = ρmax * a ^ q₀ * ((T.card : ℝ) * a ^ (-(H : ℤ))) := by
      rw [sum_const, nsmul_eq_mul, sub_eq_add_neg, zpow_add₀ ha₀.ne']
      ring

/-- The paper's two genuine lower-tail components, with no probability
or target-event premise. -/
theorem tower_tail_le {ι : Type*} [DecidableEq ι]
    {a ρmax : ℝ} (ha : 1 < a) (hρ : 0 ≤ ρmax)
    (q₀ : ℤ) (k H R : ℕ) (T : Finset ι)
    (q : ℕ → ℤ) (ρ : ℕ → ℝ) (reserveQ : ι → ℤ) (reserveρ : ι → ℝ)
    (hq : ∀ i ∈ range R, q i ≤ q₀ - (k + 1 : ℕ) * (i + 1 : ℕ))
    (hρmax : ∀ i ∈ range R, ρ i ≤ ρmax)
    (hreserve : ∀ i ∈ T, reserveQ i ≤ q₀ - H)
    (hreserveρ : ∀ i ∈ T, reserveρ i ≤ ρmax) :
    (∑ i ∈ range R, ρ i * a ^ (q i)) +
      (∑ i ∈ T, reserveρ i * a ^ (reserveQ i)) ≤
      ρmax * a ^ q₀ *
        (a ^ (-((k + 1 : ℕ) : ℤ)) / (1 - a ^ (-((k + 1 : ℕ) : ℤ))) +
          (T.card : ℝ) * a ^ (-(H : ℤ))) := by
  have h := add_le_add (selected_tower_tail_le ha hρ q₀ k R q ρ hq hρmax)
    (reserve_tower_tail_le ha hρ q₀ H T reserveQ reserveρ hreserve hreserveρ)
  simpa only [mul_add] using h

#print axioms selected_tower_tail_le
#print axioms reserve_tower_tail_le
#print axioms tower_tail_le

end LambertDigits.Resonance.Geometry.Converse
