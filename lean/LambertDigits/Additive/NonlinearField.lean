import LambertDigits.Additive.NonlinearCoupling
import LambertDigits.Additive.PowerFieldAtoms
import LambertDigits.Arithmetic.Model.PoissonTailRates

/-! # The actual nonlinear field with both original class deletions -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Topology Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
original class uses its literal incidence mask and both original good tests. -/
def readMask (alpha η Y : ℝ) (a : Fin (PaperParameter.Q Y)) : ℕ → Prop :=
  coloredPhaseRead (initialGood alpha Y a) (words η Y) (PaperArray.fullWords Y)
    (PaperParameter.D Y) (readLength alpha Y) a.val (PaperArray.mStar Y)
    (PaperArray.smallBudget Y) (PaperParameter.Q Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear field reads the true Poisson-plus-dependent-rest value at every
original cell, keeping the full unchanged initial class weights. -/
def field (alpha η Y : ℝ) (K : Couplings alpha Y) :
    ReadField (Fin (PaperParameter.Q Y)) (cellCount alpha η Y) (offsets alpha Y).card :=
  nonlinearOmegaField (powerValue alpha) (PaperParameter.w Y) (PaperParameter.windowUpper Y)
    (words η Y) (offsets alpha Y) (PaperParameter.meanPrimes Y) (windowColorBound Y)
    (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
    (PaperParameter.Q Y) (PaperParameter.Q_pos Y) K (readMask alpha η Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), these are
the actual per-offset read multiplicities of the literal nonlinear field. -/
def fieldMultiplicity (alpha η Y : ℝ) :
    Fin (PaperParameter.Q Y) → Fin (offsets alpha Y).card → ℕ :=
  coloredPhaseMultiplicity (words η Y) (PaperArray.fullWords Y) (offsets alpha Y)
    (PaperParameter.D Y) (readLength alpha Y) (PaperParameter.Q Y)
    (PaperArray.mStar Y) (PaperArray.smallBudget Y) (initialGood alpha Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
nonlinear field retains the original uniform class distribution. -/
theorem fieldInitialWeight (alpha η Y : ℝ) (K : Couplings alpha Y)
    (a : Fin (PaperParameter.Q Y)) : (field alpha η Y K).π a=(PaperParameter.Q Y : ℝ)⁻¹ := rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
modulus contains every positive read dilation at sufficiently large scales. -/
theorem dilationDividesModulus {Y : ℝ} (hlam : 1 ≤ scale Y)
    (hnu : 1 ≤ PaperParameter.nu Y) {d : ℕ} (hd : 0 < d)
    (hD : d ≤ PaperParameter.D Y) : d ∣ PaperParameter.Q Y := by
  exact PaperParameter.dvd_Q_of_le_D_sq hlam hnu hd
    (by have := PaperParameter.D_pos Y; nlinarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
field has its full exact geometry, including the square co-degree. -/
theorem fieldGeometryAtScale (alpha : ℝ) {η Y : ℝ} (hη : η ≤ 1/2)
    (hlam : 1 ≤ scale Y) (hnu : 1 ≤ PaperParameter.nu Y) (K : Couplings alpha Y) :
    Geometry (field alpha η Y K) (incidenceCount alpha η Y)
      ((PaperArray.smallBudget Y+1)^2) (PaperArray.mStar Y)
      (fieldMultiplicity alpha η Y) := by
  apply nonlinearOmegaFieldGeometry (powerValue alpha) (PaperParameter.w Y)
    (PaperParameter.windowUpper Y) (words η Y) (PaperArray.fullWords Y)
    (offsets alpha Y) (PaperParameter.meanPrimes Y) (windowColorBound Y)
    (PaperParameter.D Y) (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
    (PaperParameter.Q Y) (PaperArray.mStar Y) (PaperArray.smallBudget Y)
    (PaperParameter.Q_pos Y) (fun _ hd => dilations_pos hd)
    (fun _ hd => dilations_le hd) (dilations_subset_half _ hη)
  intro d hd
  exact dilationDividesModulus hlam hnu (dilations_pos hd) (dilations_le hd)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
field pays its unchanged dependent rest only on the original divisor support. -/
theorem fieldBudgetAtScale (alpha : ℝ) {η Y : ℝ} (hη : η ≤ 1/2)
    (hlam : 1 ≤ scale Y) (hnu : 1 ≤ PaperParameter.nu Y) (K : Couplings alpha Y) :
    (field alpha η Y K).Kbar ≤ 2*((offsets alpha Y).card : ℝ)*
      divisorDensity (PaperParameter.D Y)*Real.log ((PaperParameter.w Y : ℝ)+1) := by
  apply nonlinearOmegaFieldBudget (powerValue alpha) (PaperParameter.w Y)
    (PaperParameter.windowUpper Y) (words η Y) (PaperArray.fullWords Y)
    (offsets alpha Y) (PaperParameter.meanPrimes Y) (windowColorBound Y)
    (PaperParameter.D Y) (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
    (PaperParameter.Q Y) (PaperArray.mStar Y) (PaperArray.smallBudget Y)
    (PaperParameter.Q_pos Y) (fun _ hd => dilations_pos hd)
    (dilations_subset_half _ hη)
  exact fun d hd hD => dilationDividesModulus hlam hnu hd hD

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
Poisson mean is exactly the existing paper window mean. -/
theorem windowMeanEq (Y : ℝ) :
    ModelImport.mean (PaperParameter.meanPrimes Y)=PaperParameter.poissonMean Y := by
  simp only [ModelImport.mean,PaperParameter.poissonMean,one_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every finite
side condition for the shifted floor-power atom cap holds on all large scales. -/
theorem atomParametersEventually : ∀ᶠ Y : ℝ in atTop,
    4 ≤ scale Y ∧ scale Y/2 ≤ ModelImport.mean (PaperParameter.meanPrimes Y) ∧
      ModelImport.mean (PaperParameter.meanPrimes Y) ≤ 2*scale Y ∧
      2*(PaperParameter.w Y : ℝ) ≤ scale Y := by
  filter_upwards [scaleTendsto.eventually_ge_atTop 4,
    PaperParameter.poisson_mean_div_lambda_tendsto.eventually
      (le_mem_nhds (by norm_num : (1/2 : ℝ)<1)),
    PaperParameter.poisson_mean_div_lambda_tendsto.eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ)<2)),
    PaperParameter.w_div_lambda_tendsto.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ)<1/2))] with Y hlambda hlo hup hw
  have hlambda0 : 0 < PaperParameter.lambda Y := by change 4 ≤ PaperParameter.lambda Y at hlambda; linarith
  rw [windowMeanEq]
  refine ⟨hlambda,?_,?_,?_⟩
  · have h := (le_div_iff₀ hlambda0).mp hlo
    change PaperParameter.lambda Y/2 ≤ _
    linarith
  · exact (div_le_iff₀ hlambda0).mp hup
  · have h := (div_le_iff₀ hlambda0).mp hw
    change 2*(PaperParameter.w Y : ℝ) ≤ PaperParameter.lambda Y
    linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the complete
actual nonlinear field has the proved floor-power reference atom bound
uniformly in every coupling, initial class, read and target cell. -/
theorem fieldAtomsEventually {alpha : ℝ} (ha : 0 < alpha) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : Couplings alpha Y, ∀ a i c,
      (field alpha η Y K).referenceHitMass a i c ≤ powerPoissonAtomEnvelope alpha (scale Y) := by
  filter_upwards [atomParametersEventually,
    PaperParameter.nu_tendsto.eventually_ge_atTop 1] with Y hp hnu K a i c
  apply powerOmegaFieldAtomLe ha hp.1 (PaperParameter.w Y) (PaperParameter.windowUpper Y)
    (words η Y) (offsets alpha Y) (PaperParameter.meanPrimes Y)
    (fun _ h => windowPrime Y h) (windowColorBound Y) hp.2.1 hp.2.2.1 hp.2.2.2
    (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
    (PaperParameter.Q Y) (PaperParameter.Q_pos Y) K (readMask alpha η Y)
    (fun _ hd => dilations_pos hd)
  · intro d hd
    exact dilationDividesModulus (by linarith [hp.1]) hnu (dilations_pos hd) (dilations_le hd)
  · intro a i hread
    exact hread.1.1.2 _ (coloredOffsetEquiv (offsets alpha Y) i).property

end LambertDigits.Additive.Nonlinear
