import LambertDigits.Pairs.Arithmetic.CountingWindowCharacteristic

/-! # Literal uniform phase samples and independent Poisson limits -/
noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology NNReal
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
def countPhaseMean {k : ℕ} (q ψ : ℕ) (a : ℕ → Fin k → ℕ)
    (θ : Fin k → ℝ) (Y : ℝ) : ℂ :=
  (q : ℂ) / (Y : ℂ) * ∑ m ∈ LambertDigits.Binary.phasePositions q ψ Y,
    windowVectorTest θ (a m)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem countPhaseZeroMean {k : ℕ} (q ψ : ℕ) (a : ℕ → Fin k → ℕ) (Y : ℝ) :
    countPhaseMean q ψ a (fun _ => 0) Y =
      (q : ℂ) / (Y : ℂ) * (LambertDigits.Binary.phasePositions q ψ Y).card := by
  simp [countPhaseMean, windowVectorTest, LambertDigits.Digits.Laws.expI]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The Fourier-normalized counting mean is converted to reciprocal sample
cardinality exactly, before taking the weak limit. -/
theorem uniformPhaseCountCharFun {k q : ℕ} (hq : 0 < q) (ψ : Fin q)
    (a : ℕ → Fin k → ℕ) (θ : EuclideanSpace ℝ (Fin k))
    {Y : ℝ} (hY : 2 * (q : ℝ) ≤ Y) :
    charFun (uniformCountLaw (LambertDigits.Binary.phasePositions q ψ.val Y) a : Measure _) θ =
      countPhaseMean q ψ.val a (fun i => θ i) Y /
        countPhaseMean q ψ.val a (fun _ => 0) Y := by
  have hc := LambertDigits.Binary.phasePositions_card_pos hq ψ.isLt hY
  have hYpos : 0 < Y := lt_of_lt_of_le (by positivity) hY
  rw [uniformCountLawEq _ (card_pos.mp hc), finset_vector_distribution_char_fun, countPhaseZeroMean]
  unfold countPhaseMean LambertDigits.Poisson.Hits.meanFinC
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hYpos.ne'
  have hcc : ((LambertDigits.Binary.phasePositions q ψ.val Y).card : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The actual reciprocal-cardinality law, on the original phase sample,
follows from all its joint characteristic functions on the same filter. -/
theorem uniformPhaseCountsWeak {k q : ℕ} (hq : 0 < q) (ψ : Fin q)
    (a : ℕ → Fin k → ℕ) (μ : Fin k → ℝ≥0)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hchar : ∀ θ : Fin k → ℝ, Tendsto (countPhaseMean q ψ.val a θ) l
      (𝓝 (poissonVectorCF μ θ))) :
    Tendsto (fun Y => uniformCountLaw (LambertDigits.Binary.phasePositions q ψ.val Y) a) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution μ)) := by
  apply vector_weak_of_characteristic
  intro θ
  have hn := hchar (fun i => θ i)
  have hz := hchar (fun _ => 0)
  have hzv : poissonVectorCF μ (fun _ => 0) = 1 := by
    simp [poissonVectorCF, LambertDigits.Digits.Laws.expI]
  rw [hzv] at hz
  have hh := hn.div hz (by norm_num : (1 : ℂ) ≠ 0)
  simp only [div_one] at hh
  apply hh.congr'
  filter_upwards [(eventually_ge_atTop (2 * (q : ℝ))).filter_mono hl] with Y hY
  exact (uniformPhaseCountCharFun hq ψ a θ hY).symm

open LambertDigits.NumberFields.Galois
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem centeredMarkedZeroMean (r R H ψ : ℕ) (Y : ℝ) :
    centeredMarkedPhaseMean d r R H ψ (fun _ => 0) Y =
      (LambertDigits.Binary.phasePeriod r t : ℂ) / (Y : ℂ) *
        (LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod r t) ψ Y).card :=
  countPhaseZeroMean _ _ _ _

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem centeredMarkedPhaseWeakOfCharacteristic (r R H : ℕ)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t))
    (hchar : ∀ θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ,
      Tendsto (centeredMarkedPhaseMean d r R H ψ.val θ) l
        (𝓝 (poissonVectorCF (centeredMarkedRates d r R H ψ.val) θ))) :
    Tendsto (centeredMarkedPhaseLaw d r R H ψ.val) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (centeredMarkedRates d r R H ψ.val))) :=
  uniformPhaseCountsWeak (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) ψ
    (centeredMarkedCounts d r R H) (centeredMarkedRates d r R H ψ.val) hl hchar

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The full actual counting vector converges to independent Poisson
coordinates whenever the original positive excess tends to zero. -/
theorem centeredMarkedPhaseWeak (r R H : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hH : 0 < H)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0))
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t)) :
    Tendsto (centeredMarkedPhaseLaw d r R H ψ.val) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (centeredMarkedRates d r R H ψ.val))) :=
  centeredMarkedPhaseWeakOfCharacteristic d r R H hl ψ
    (centeredPhaseCharacteristic d r R H hr hR hH hl hex ψ)

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.Pairs.Arithmetic.centeredMarkedPhaseWeak
