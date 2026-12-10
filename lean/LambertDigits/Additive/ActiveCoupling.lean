import LambertDigits.Additive.ActiveWindowLimits
import LambertDigits.Additive.ColoredCounts
import LambertDigits.Sieve.SmallAtomsProof

/-! # The genuine coloured coupling at the literal active parameters -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all literal read positions still occupy asymptotically ξ squared. -/
theorem readingLengthOverSquareTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ =>
      ((wordLength w C g Y + margin w C Y + 1 : ℕ) : ℝ) / activeScale w Y ^ 2)
      atTop (𝓝 1) := by
  have hconst := ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
    (activeScaleTendsto hdiv)).const_div_atTop (1 : ℝ)
  have h := ((wordLengthOverSquareTendsto hdiv hC hg).add
    (marginOverSquareTendsto hdiv hC)).add hconst
  simp only [add_zero] at h
  apply h.congr
  intro Y
  simp only [Nat.cast_add,Nat.cast_one,add_div,Function.comp_apply]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual joint offset list has at most ξ cubed entries. -/
theorem offsetsCardBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, ((offsets w C g Y).card : ℝ) ≤ activeScale w Y ^ 3 := by
  filter_upwards [(activeScaleTendsto hdiv).eventually_ge_atTop 2,
    (logScaleTendsto hdiv).eventually_ge_atTop 16,
    (readingLengthOverSquareTendsto hdiv hC hg).eventually
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with Y hξ hν hlength
  have hξ0 : 0 < activeScale w Y := by linarith
  have hD : (dilation w Y : ℝ) ≤ activeScale w Y / 4 := by
    rw [dilationEqPaper]
    simpa only [parameterIndexLambda] using
      LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda (Y := parameterIndex w Y)
        (by simpa only [parameterIndexLambda] using hξ0)
        (by simpa only [parameterIndexNu] using hν)
  have hlen : ((wordLength w C g Y + margin w C Y + 1 : ℕ) : ℝ) ≤
      2 * activeScale w Y ^ 2 := (div_le_iff₀ (pow_pos hξ0 2)).mp hlength.le
  have hmul := mul_le_mul hD hlen (Nat.cast_nonneg _)
    (div_nonneg hξ0.le (by norm_num : (0 : ℝ) ≤ 4))
  have hcube : (8 : ℝ) ≤ activeScale w Y ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hξ 3
    norm_num at h
    exact h
  simp only [offsets,Finset.card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hmul ⊢
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual joint offset diameter fits the permitted prime separation. -/
theorem offsetsDiameterBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, ∀ t ∈ offsets w C g Y, ∀ u ∈ offsets w C g Y,
      |(t : ℝ) - u| < activeScale w Y ^ 12 := by
  filter_upwards [offsetsCardBound hdiv hC hg,
    (activeScaleTendsto hdiv).eventually_ge_atTop 1] with Y hcard hξ t ht u hu
  let L : ℕ := dilation w Y * (wordLength w C g Y + margin w C Y + 1)
  have htN : t ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have huN : u ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  have htR : (t : ℝ) ≤ L := by exact_mod_cast htN
  have huR : (u : ℝ) ≤ L := by exact_mod_cast huN
  have habs : |(t : ℝ) - u| ≤ (L : ℝ) :=
    abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t],
      by linarith [show (0 : ℝ) ≤ u from Nat.cast_nonneg u]⟩
  have hsize : (L : ℝ) + 1 ≤ activeScale w Y ^ 3 := by
    simpa only [offsets,Finset.card_range,Nat.cast_add,Nat.cast_one,L] using hcard
  have hpow : activeScale w Y ^ 3 ≤ activeScale w Y ^ 12 :=
    pow_le_pow_right₀ hξ (by decide : (3 : ℕ) ≤ 12)
  exact habs.trans_lt (by linarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), joint uniform sieve conditions at the true active source scale. -/
theorem sieveParametersEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop,
      (modulus w Y : ℝ) ≤ sampleScale w Y ^ (1/8 : ℝ) ∧
      activeScale w Y ≤ 2 * Real.log (Real.log (sampleScale w Y)) ∧
      ((offsets w C g Y).card : ℝ) ≤ activeScale w Y ^ 3 ∧
      (∀ t ∈ offsets w C g Y, ∀ u ∈ offsets w C g Y,
        |(t : ℝ) - u| < activeScale w Y ^ 12) ∧
      (∀ p ∈ primeWindow w Y, p.Prime ∧ activeScale w Y ^ 12 < (p : ℝ) ∧
        (p : ℝ) ≤ sampleScale w Y ^ ((activeScale w Y ^ 4)⁻¹) ∧
        p.Coprime (modulus w Y)) := by
  filter_upwards [modulusPowerBound hdiv (1/8) (by norm_num),activeScaleUpper w,
    offsetsCardBound hdiv hC hg,offsetsDiameterBound hdiv hC hg,
    eventually_gt_atTop (1 : ℝ)] with Y hQ hξ hT hdiam hY
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hlog : Real.log (Real.log Y) ≤ Real.log (Real.log (sampleScale w Y)) :=
    Real.log_le_log (Real.log_pos hY) (Real.log_le_log hY0 (outputScaleLeSample hY0.le))
  refine ⟨hQ,by linarith,hT,hdiam,?_⟩
  intro p hp
  have hp' := (memPrimeWindow hY0.le p).mp hp
  exact ⟨hp'.1,(Nat.le_ceil (activeScale w Y ^ 12)).trans_lt
    (by exact_mod_cast hp'.2.1),hp'.2.2.1,primeCoprimeModulus hp'.1 hp'.2.1⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal window always consists of primes. -/
theorem windowPrime {w : ℕ → ℕ} {Y : ℝ} {p : ℕ}
    (hp : p ∈ primeWindow w Y) : p.Prime :=
  Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), actual prime values define the colour of the true window. -/
def windowColor (w : ℕ → ℕ) (C : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (Y : ℝ) : primeWindow w Y → Fin (C+1) :=
  LambertDigits.Additive.valueColor w C (primeWindow w Y) (fun p hp => hC p (windowPrime hp))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), one genuine full coloured coupling exists eventually in every residue class. -/
theorem coloredCouplingEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    (C : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : Fin (modulus w Y),
      Nonempty (ColorModelCoupling (sampleScale w Y) (activeScale w Y) (modulus w Y)
        (offsets w C' g Y) (primeWindow w Y) (windowColor w C hC Y) a) := by
  obtain ⟨N₀,ξ₀,_hN₀,_hξ₀,hmodel⟩ :=
    color_model_lemma26_uniform_of_small_atoms LambertDigits.Sieve.small_atoms_uniform
  filter_upwards [(sampleScaleTendsto hdiv).eventually_ge_atTop N₀,
    (activeScaleTendsto hdiv).eventually_ge_atTop ξ₀,
    sieveParametersEventually hdiv hC' hg] with Y hN hξ hp a
  exact hmodel (sampleScale w Y) (activeScale w Y) hN hξ hp.2.1
    (modulus w Y) (modulusPos w Y) hp.1 (offsets w C' g Y) (primeWindow w Y)
    hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 (Fin (C+1)) (windowColor w C hC Y) a

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.offsetsCardBound
#print axioms LambertDigits.Additive.Active.offsetsDiameterBound
#print axioms LambertDigits.Additive.Active.sieveParametersEventually
#print axioms LambertDigits.Additive.Active.coloredCouplingEventually
