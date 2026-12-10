import LambertDigits.Resonance.PositiveInterface
import LambertDigits.Resonance.ProfileClasses
import LambertDigits.Resonance.WeightedTransfer

/-! # Positive lower reciprocal mass and the prime subseries -/

noncomputable section
open Filter
open scoped Classical

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Digits.Foundation.BinaryObstruction
open LambertDigits.Resonance.WeightedLambert ZeroBlocks

/-- A positive lower proportion of the reciprocal prime sum. -/
def positiveMass (Q : Set ℕ) : Prop :=
  0 < liminf (fun x : ℝ => activePrimeReciprocalSum Q x / Real.log (Real.log x)) atTop

/-- Mertens' estimate puts the given lower bound on the active scale.
The common window then loses a negligible fraction of this mass. -/
theorem positive_window (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ)))
    (hall : d.P₀ = {p : ℕ | p.Prime}) (h : positiveMass (d.P 0)) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ᶠ Y : ℕ in atTop, κ * mu d.majorantModel Y ≤ d.classWindowMass (Y : ℝ) 0 := by
  have ht : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlow : IsBoundedUnder (· ≥ ·) atTop
      (fun x : ℝ => d.classMass 0 x / Real.log (Real.log x)) :=
    ⟨0, (ht.eventually_ge_atTop 0).mono fun x hx => div_nonneg (d.classMass_nonneg 0 x) hx⟩
  obtain ⟨c, hc, hc'⟩ := exists_between h
  obtain ⟨C, hC, hM⟩ := activeMertens_all_primes
  have hshare : d.HasPositiveMassShare 0 := by
    refine ⟨c / 2, half_pos hc, ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf hc' hlow, hM,
      ht.eventually_ge_atTop (C + 2)] with x hx hm hl
    have hlog : 0 < Real.log (Real.log x) := by linarith
    have hu : d.activeMass x ≤ 2 * Real.log (Real.log x) := by
      unfold MultiValueData.activeMass activeMass
      rw [hall]
      linarith [(abs_le.mp hm).2]
    change c < d.classMass 0 x / Real.log (Real.log x) at hx
    linarith [(lt_div_iff₀ hlog).mp hx, mul_le_mul_of_nonneg_left hu hc.le]
  obtain ⟨k, hk, hw⟩ := d.positive_classWindowMass hshare
  refine ⟨min k 1, lt_min hk zero_lt_one, min_le_right _ _, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hw,
    mu_bounds_eventually d.majorantModel] with Y hY hy
  exact (mul_le_mul (min_le_left _ _) hy.2 (mu_nonneg d.majorantModel Y) hk.le).trans hY

private theorem positive_normal (hp : PositiveCards) {r : ℕ} (hr : 1 ≤ r) (hB : 2 ≤ 2 ^ r)
    {Q : Set ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) (hm : positiveMass Q) :
    IsNormal (2 ^ r) (primeSum (2 ^ r) Q) := by
  apply remove_two hr
  rw [← weighted_distinctCount_eq_primeSum hB Q hQ, doubled_weighted hB (distinctCount_le_self Q)]
  obtain ⟨a,ha⟩ := tauCoefficients_isM
  let d := MStarDataDiv.ofMertens a.toStar
  have he : ∀ n, 0 < n → tauCoefficients n = d.coeff n := by
    intro n hn
    rw [ha n hn, ← MData.toStar_coeff]
    rfl
  have hsub : Q ⊆ d.P₀ := fun p hx => hQ p hx
  have ho : d.P₀ = {p : ℕ | p.Prime} → OtherClass (twoLabelData d hsub) 0 := by
    intro _
    refine Or.inr ⟨1, fun p h => ?_⟩
    change p ∉ Q ↔ p ∈ d.P₀ \ Q
    exact ⟨fun h' => ⟨h,h'⟩, fun h' => h'.2⟩
  apply compatible_normal d (twoLabelData d hsub) 0 (twoClasses_active hsub) rfl ho hB
    he (f := distinctCount Q) (Or.inl rfl) identityProfile
    (Or.inr ⟨rfl,distinctCount_extension Q⟩)
  intro e hP
  have hall : e.P₀ = d.P₀ := (congrArg activePrimes hP).trans (twoClasses_active hsub)
  obtain ⟨κ,hκ,hu,hw⟩ := positive_window e hall (by rw [hP]; exact hm)
  exact hp hr hB e hκ hu hw

/-- Either mass condition suffices, with the full sums and the individual terms unchanged. -/
theorem lambert_of_cards (h : ProfilesOnLattice) (hp : PositiveCards) :
    ∀ B : ℕ, 2 ≤ B → (∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) →
      IsNormal B (weighted B ArithmeticFunction.cardFactors) ∧
      IsNormal B (weighted B ArithmeticFunction.cardDistinctFactors) ∧
      weighted B ArithmeticFunction.cardDistinctFactors = primeSum B {p : ℕ | p.Prime} ∧
      (∀ Q : Set ℕ, (∀ p ∈ Q, Nat.Prime p) → positiveMass Q ∨ twoSidedMass Q →
        IsNormal B (primeSum B Q)) ∧
      twoSidedMass {p : ℕ | p.Prime ∧ p % 4 = 1} ∧
      (∀ p : ℕ, p.Prime → ¬ IsNormal B (erdosBorwein (B ^ p))) := by
  intro B hB hpow
  obtain ⟨hΩ,hω,he,hQ,h₄,hs⟩ := of_profiles h B hB hpow
  refine ⟨hΩ,hω,he,?_,h₄,hs⟩
  rintro Q hq (hm | hm)
  · obtain ⟨r,hr,rfl⟩ := hpow
    exact positive_normal hp hr hB hq hm
  · exact hQ Q hq hm

end LambertDigits.Resonance.Lattice
