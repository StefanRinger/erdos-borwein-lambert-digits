import LambertDigits.Resonance.ColourMass
import LambertDigits.Resonance.HeightBands
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RawMarginalization

/-! # The two-colour model hits the bottom and reserve strips -/

noncomputable section
open Filter Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Resonance.Lattice.Colour
open LambertDigits.MultiValue.Model
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.EntropyTransfer

/-- Sum the retained masses over all totals in the given strip. -/
theorem colourStripMass (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    ∀ᶠ μ : ℝ in atTop, ∀ (m : Fin 2 → ℝ) (H b x w : ℝ) (r j : ℕ) (v : ℤ),
      κ * μ ≤ m 0 → 0 ≤ m 1 → m 0 + m 1 = μ →
      κ / 100 / 2 * sqrt μ ≤ H → H ≤ κ / 100 * sqrt μ →
      b ≤ μ + v - j * (r : ℝ) → μ + v - j * (r : ℝ) < b + H →
      b - 2 * H ≤ x → x + w ≤ b + H → 1 ≤ w →
      ∀ E : Set (Option ℤ), (∀ n : ℤ, x ≤ (n : ℝ) → (n : ℝ) < x + w → some n ∈ E) →
      2 * stripConstant 1 (κ / 100 / 2) * w / H ≤
        weightedEventMass (poissonProductWeight m) {z | tagged μ (m 1) r j v z ∈ E} := by
  filter_upwards [poisson_fixed_radius_lower_eventually 4 (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with μ hmass hμ
  intro m H b x w r j v h₀ h₁ he hH hH' hp hp' hx hx' hw E hE
  have hμ' : 0 < μ := by linarith
  have hs := sqrt_pos.mpr hμ'
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hh : 3 * H ≤ sqrt μ := by nlinarith
  have hm : ∀ i, 0 ≤ m i := by
    intro i
    fin_cases i
    · exact le_trans (by positivity : 0 ≤ κ * μ) h₀
    · exact h₁
  let y := x - v + j * (r : ℝ)
  let A := {z | tagged μ (m 1) r j v z ∈ E}
  let raw := fun z => (SplitPoisson.total z : ℤ)
  let M := fun n : ℤ => weightedEventMass (poissonProductWeight m) {z | raw z = n ∧ z ∈ A}
  have hpos := poissonProductWeight_nonneg hm
  have hsum := (hasSum_poissonProductWeight hm).summable
  have h := weightedEventMass_fiberwise hsum raw A
  have hc := fixedRadiusPoissonConstant_pos 4
  calc
    _ ≤ w / 2 * (fixedRadiusPoissonConstant 4 / sqrt μ * (1 / 2)) := by
      unfold stripConstant
      rw [Nat.cast_one]
      have hw' : 0 < w := by linarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hH (mul_pos hc hw').le]
    _ ≤ ∑ n ∈ halfOpenIntegerWindow y w, M n := by
      apply halfOpenIntegerWindow_mass_lower y w _ M hw (by positivity)
      intro n hn
      obtain ⟨hl, hu⟩ := (mem_halfOpenIntegerWindow _ _ _).mp hn
      dsimp [y] at hl hu
      have hcen : |(n : ℝ) - μ| ≤ sqrt μ := by rw [abs_le]; constructor <;> linarith
      have hn0 : 0 ≤ n := by
        have : 0 ≤ (n : ℝ) := by nlinarith [(abs_le.mp hcen).1, sq_sqrt hμ'.le]
        exact_mod_cast this
      have hn' : |(n.toNat : ℝ) - μ| ≤ sqrt μ := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]
        exact hcen
      have hv : some (cardSize 1 r v j n.toNat) ∈ E := by
        apply hE <;> unfold cardSize <;> rw [Int.toNat_of_nonneg hn0] <;> push_cast <;> linarith
      apply le_trans (mul_le_mul_of_nonneg_right (hmass n.toNat (by linarith)) (by norm_num))
      apply (tagged_total_mass hμ hm he hn' hv).trans
      apply weightedEventMass_mono hpos hsum
      intro z hz
      refine ⟨?_, hz.2⟩
      rw [show raw z = (SplitPoisson.total z : ℤ) from rfl, hz.1, Int.toNat_of_nonneg hn0]
    _ ≤ _ := (h.summable.sum_le_tsum (halfOpenIntegerWindow y w)
      (fun _ _ => weightedEventMass_nonneg hpos _)).trans_eq h.tsum_eq

/-- Uniform hit bounds, allowing a vanishing complementary mean. -/
theorem colourStripHits (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    ∀ᶠ μ : ℝ in atTop, ∀ (m : Fin 2 → ℝ) (H b k : ℝ) (r j L : ℕ) (v : ℤ),
      κ * μ ≤ m 0 → 0 ≤ m 1 → m 0 + m 1 = μ →
      κ / 100 / 2 * sqrt μ ≤ H → H ≤ κ / 100 * sqrt μ →
      b ≤ μ + v - j * (r : ℝ) → μ + v - j * (r : ℝ) < b + H →
      2 ≤ L → 8 * (L : ℝ) ≤ H → 0 ≤ k →
      (∀ i : ℕ, ((i : ℝ) + 1) * (k + 5 * L) ≤ H →
        stripConstant 1 (κ / 100 / 2) * L / H ≤
          weightedEventMass (poissonProductWeight m)
            {z | tagged μ (m 1) r j v z ∈ modelBottom b k 1 L i}) ∧
      stripConstant 1 (κ / 100 / 2) ≤
        weightedEventMass (poissonProductWeight m)
          {z | tagged μ (m 1) r j v z ∈ modelReserve b H 1 L} := by
  filter_upwards [colourStripMass κ hκ hκ', eventually_gt_atTop (0 : ℝ)] with μ h hμ
  intro m H b k r j L v h₀ h₁ he hH hH' hp hp' hL hL' hk
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hL0 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hc := stripConstant_pos Nat.zero_lt_one (by positivity : 0 < κ / 100 / 2)
  constructor
  · intro i hi
    let x := b + (i : ℝ) * (k + 5 * L) + 2 * L
    have h0 : 0 ≤ (i : ℝ) * (k + 5 * L) := by positivity
    refine le_trans ?_ (h m H b x L r j v h₀ h₁ he hH hH' hp hp'
      (by dsimp [x]; linarith) (by dsimp [x]; linarith) (by linarith) _ ?_)
    · apply div_le_div_of_nonneg_right _ hH0.le
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    · intro n hl hu
      refine ⟨n, rfl, ?_, ?_⟩ <;> dsimp [x] at hl hu <;> push_cast <;> linarith
  · let x := b - 2 * H + 2 * L
    let w := H - 4 * L
    refine le_trans ?_ (h m H b x w r j v h₀ h₁ he hH hH' hp hp'
      (by dsimp [x]; linarith) (by dsimp [x, w]; linarith) (by dsimp [w]; linarith) _ ?_)
    · apply (le_div_iff₀ hH0).mpr
      have hw : H ≤ 2 * w := by dsimp [w]; linarith
      linarith [mul_le_mul_of_nonneg_left hw hc.le]
    · intro n hl hu
      refine ⟨n, rfl, ?_, ?_⟩ <;> dsimp [x, w] at hl hu <;> push_cast <;> linarith

#print axioms colourStripHits
end LambertDigits.Resonance.Lattice.Colour
