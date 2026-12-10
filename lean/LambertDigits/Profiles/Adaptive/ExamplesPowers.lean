import LambertDigits.Profiles.Adaptive.ExamplesPowerAnalysis
import LambertDigits.Profiles.Adaptive.Endpoints

/-! # The real-power and linear normality examples of Corollary
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: cor:sqrt (Corollary 8.3(b)), the zero-slope class of an eventually constant profile. -/
theorem eventuallyConstantProfileClass {ψ : ℕ → ℤ} {z : ℤ}
    (hψ : ∀ᶠ k : ℕ in atTop, ψ k = z) :
    ∃ N : ℕ, ProfileClass ψ N 1 1 (fun _ : ℕ => 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hψ
  refine ⟨N, by norm_num, by norm_num, Or.inl ?_, ?_, ?_⟩
  · intro a ha b hb _hab
    simpa only [hN a ha, hN b hb] using (le_rfl : z ≤ z)
  · intro v _hv
    norm_num
  · intro v hv v' w' hv' hvw _hw
    have ha : ψ v' = z := hN v' (hv.trans hv')
    have hb : ψ w' = z := hN w' ((hv.trans hv').trans hvw.le)
    norm_num [variation, ha, hb]

/-- Paper: cor:sqrt (Corollary 8.3(b)), including arbitrary finite initial values. -/
theorem eventuallyConstantProfileNotNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ} {z : ℤ}
    (hψ : ∀ᶠ k : ℕ in atTop, ψ k = z) {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) := by
  obtain ⟨N, hK⟩ := eventuallyConstantProfileClass hψ
  have hs : BoundedSpread (fun _ : ℕ => 0) := by
    refine ⟨id, 0, tendsto_id, ?_⟩
    intro i
    simp
  exact boundedSpreadNonNormality f ψ N 1 1 (fun _ => 0) B hf hK hB hs

/-- Paper: cor:sqrt (Corollary 8.3(b)), every nonpositive power is handled directly. -/
theorem nonpositivePowerProfileNotNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {C c : ℝ} (hC : 0 < C) (hc : c ≤ 0)
    {ψ : ℕ → ℤ} (hψ : IntegerRealization (fun x : ℝ => C * x ^ c) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) := by
  obtain ⟨z, hz⟩ := powerProfileEventuallyConstant hC hc hψ
  exact eventuallyConstantProfileNotNormal hf hz hB

/-- Paper: cor:sqrt (Corollary 8.3(a,b)) and thm:main-profile (Main Theorem),
the exact real-power threshold, including nonpositive powers and arbitrary finite initial values.
-/
theorem powerProfileNormalIff (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {C c : ℝ} (hC : 0 < C)
    {ψ : ℕ → ℤ} (hψ : IntegerRealization (fun x : ℝ => C * x ^ c) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ 1 / 2 < c := by
  by_cases hc : 0 < c
  · obtain ⟨N, hφ⟩ := powerProfileSmooth hC hc
    exact (smoothProfileCriterion hpositive hf hφ hψ hB).trans (powerSpreadIff hC hc)
  · have hn := nonpositivePowerProfileNotNormal hf hC (le_of_not_gt hc) hψ hB
    constructor
    · intro h
      exact False.elim (hn h)
    · intro h
      exact False.elim (hc (by linarith))

/-- Paper: cor:sqrt (Corollary 8.3(a)), the positive power branch. -/
theorem powerProfileNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {C c : ℝ} (hC : 0 < C) (hc : 1 / 2 < c)
    {ψ : ℕ → ℤ} (hψ : IntegerRealization (fun x : ℝ => C * x ^ c) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  (powerProfileNormalIff hpositive hf hC hψ hB).mpr hc

/-- Paper: cor:sqrt (Corollary 8.3(b)), the negative branch uses only the closed F.25. -/
theorem powerProfileNotNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {C c : ℝ} (hC : 0 < C) (hc : c ≤ 1 / 2)
    {ψ : ℕ → ℤ} (hψ : IntegerRealization (fun x : ℝ => C * x ^ c) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) := by
  by_cases hcpos : 0 < c
  · obtain ⟨N, hφ⟩ := powerProfileSmooth hC hcpos
    obtain ⟨Nψ, _, hK⟩ := smoothFloorProfile hφ hψ
    have hs : ¬ SpreadDiverges (fun n : ℕ => deriv (fun x : ℝ => C * x ^ c) (n : ℝ)) := by
      intro h
      exact (not_lt_of_ge hc) ((powerSpreadIff hC hcpos).mp ((smoothSpreadNatIffReal hφ).mp h))
    exact boundedSpreadNonNormality f ψ Nψ 1 ((2 : ℝ) ^ |c - 1|)
      (fun n : ℕ => deriv (fun x : ℝ => C * x ^ c) (n : ℝ)) B
      hf hK hB (boundedSpreadOfNotDiverges hs)
  · exact nonpositivePowerProfileNotNormal hf hC (le_of_not_gt hcpos) hψ hB

/-- Paper: thm:main-profile (Main Theorem), the literal floor-power coefficients.
-/
theorem powerFloorNormalIff (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {C c : ℝ} (hC : 0 < C)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (profileSeries B f (fun k : ℕ => ⌊C * (k : ℝ) ^ c⌋)) ↔ 1 / 2 < c :=
  powerProfileNormalIff hpositive hf hC (Eventually.of_forall fun _ => rfl) hB

/-- Paper: cor:sqrt (Corollary 8.3(a)), every positive real linear coefficient. -/
theorem linearProfileNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {c : ℝ} (hc : 0 < c) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x : ℝ => c * x) ψ) {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) := by
  have hψ' : IntegerRealization (fun x : ℝ => c * x ^ (1 : ℝ)) ψ := by
    simpa only [Real.rpow_one] using hψ
  exact powerProfileNormal hpositive (C := c) (c := 1) hf hc (by norm_num) hψ' hB

end LambertDigits.Profiles.Adaptive
