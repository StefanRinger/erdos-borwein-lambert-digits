import LambertDigits.Additive.GroupedVoidCriterion
import LambertDigits.Additive.GroupedFieldNormalization
import LambertDigits.Additive.GroupedAtoms

/-! # The genuine grouped tame model void bound at every real scale -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Topology Classical BigOperators
namespace LambertDigits.Additive.GroupedTame
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual grouped tame field has empty-group density at least exp(-|F|),
with the genuine geometry, uniform-residue intensity, atom and entropy
inputs all discharged, on every large real scale and with no correlation input. -/
theorem fieldVoidEventually (F : Finset ℕ) {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀p v : ℕ,p.Prime → 1≤v → f (p^v)≤C*v)
    {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠY : ℝ in atTop,∀good : Fin (Q Y) → Prop,
      ∀K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a,
        Real.exp (-(F.card : ℝ))-ε≤(field F f C Y η good K).empty := by
  have hη1 : η≤1 := by linarith
  have hspan : (0 : ℝ)<patternSpan F := by exact_mod_cast patternSpanPositive F
  obtain ⟨A,hA,hK⟩ := fieldNormalizedBudgetEventually F f C hη hηhalf
  let G : ℝ := (C : ℝ)+2*((F.sup id : ℕ) : ℝ)+1
  have hG : 0≤G := by dsimp [G]; positivity
  obtain ⟨δ,hδ,Y₀,hcrit⟩ := voidCriterion A G (2*(patternSpan F : ℝ)) (F.card : ℝ)
    hA.le hG (by positivity) (Nat.cast_nonneg _) ε hε
  obtain ⟨Yd,hYd⟩ := dvd_q_threshold
  filter_upwards [hK,eventually_ge_atTop Y₀,eventually_ge_atTop Yd,
    poisson_mean_tendsto.eventually_ge_atTop 2,
    nu_tendsto.eventually_ge_atTop 1,blocksPositiveEventually F C,
    (incidenceRatioTendsto F C hη hη1).eventually
      (ge_mem_nhds (by linarith : (patternSpan F : ℝ)<2*patternSpan F)),
    scaledAtomEventually (F.card : ℝ),fieldIntensityUpperEventually F f C hη hη1 hδ]
    with Y hK hY hdy hμ hν hb hI hatom hmean good K
  have hdQ : ∀d : ℕ,0<d → d≤D Y → d∣Q Y := by
    intro d hd hdD
    exact hYd Y hdy d hd (hdD.trans (by nlinarith [D_pos Y]))
  have hfloor : (mStar Y : ℝ)≤m1 Y :=
    Nat.floor_le (Real.rpow_nonneg (by linarith : 0≤nu Y) _)
  have hq : ∀s i a,(field F f C Y η good K).referenceHitMass s i a≤atomEnvelope Y := by
    intro s i a
    exact (fieldAtoms F f C Y η good K hμ s i a).trans hatom
  exact hcrit Y hY (field F f C Y η good K) (TameParameters.I C Y η)
    (coDegree F C Y) (mStar Y) (multiplicity F C Y η good)
    (fieldGeometry F hf C hC Y η hηhalf hdQ good K)
    (cellCountPositive F C hη hη1 hb) hI (coDegreeLePaper F C Y) hfloor
    (hK good K) hq (hmean good K)

end LambertDigits.Additive.GroupedTame

#print axioms LambertDigits.Additive.GroupedTame.fieldVoidEventually
