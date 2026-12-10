import LambertDigits.Entropy.StripSums
import LambertDigits.Entropy.CubeStripComparison
import LambertDigits.Entropy.HaarAveraging

/-! # A2–A4 for the concrete independently shifted Pisot strip partition -/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology

namespace LambertDigits.Entropy

variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- The explicit comparison constant in bits, independent of block length. -/
def stripEntropyLossBit (D : PisotSpectralData A β) (J : ℕ) : ℝ :=
  ((q : ℝ) * Real.logb 2 J) * (2 * (q : ℝ) * (J : ℝ)) *
    (‖D.eigenvector‖ / (β - 1) + D.bound / (1 - D.rho))

theorem stripEntropyLossBit_nonneg (D : PisotSpectralData A β)
    (hβ : 1 < β) (J : ℕ) (hJ : 0 < J) : 0 ≤ stripEntropyLossBit D J := by
  have hlog : 0 ≤ Real.logb 2 J :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ J from hJ))
  have hd : 0 < β - 1 := sub_pos.mpr hβ
  have hρ : 0 < 1 - D.rho := sub_pos.mpr D.rho_lt_one
  unfold stripEntropyLossBit
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog) (by positivity))
    (add_nonneg (div_nonneg (norm_nonneg _) hd.le) (div_nonneg D.bound_nonneg hρ.le))

/-- The boundary-indicator comparison and actual spectral decomposition give A2. -/
theorem averagedCubeBlockEntropy_le_stripEntropy
    (D : PisotSpectralData A β) (hβ : 1 < β) (J : ℕ) (hJ : 0 < J)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) (r : ℕ) (t : UnitAddTorus (Fin q)) :
    LambertDigits.Pisot.Transfer.averagedCubeBlockEntropy A J hJ ν r ≤
      LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν (stripLabel D hβ r t) + stripEntropyLossBit D J := by
  let L : Fin r → UnitAddTorus (Fin q) → Fin q → ℝ :=
    fun k x => realMatrixOrbit A (stripPointLift t x) k.val
  have hL (k : Fin r) : Measurable (L k) :=
    (realMatrixMap A ^ k.val).toContinuousLinearMap.continuous.measurable.comp
      (measurable_stripPointLift t)
  have hquot (k : Fin r) (x : UnitAddTorus (Fin q)) :
      torusQuotient (L k x) = (integerTorusEndomorphism A)^[k.val] x := by
    change torusQuotient (realMatrixOrbit A (stripPointLift t x) k.val) = _
    rw [← torus_iterate_eq_realMatrixOrbit, torusQuotient_stripPointLift]
  have hdiam (k : Fin r) (x y : UnitAddTorus (Fin q))
      (hxy : stripLabel D hβ r t x = stripLabel D hβ r t y) :
      ‖L k y - L k x‖ ≤ stripOrbitError D r k.val := by
    exact stripLabel_orbit_dist_le D hβ r t y x hxy.symm k.val
  have hh := averagedCubeBlockEntropy_le_observation_of_lifts A J hJ ν r
    (stripLabel D hβ r t) (measurable_stripLabel_point D hβ r t) L hL hquot
    (fun k => stripOrbitError D r k.val) (fun k => stripOrbitError_nonneg D hβ r k.val) hdiam
  have hsum : (∑ k : Fin r, stripOrbitError D r k.val) ≤
      ‖D.eigenvector‖ / (β - 1) + D.bound / (1 - D.rho) := by
    simpa only [Fin.sum_univ_eq_sum_range] using stripOrbitError_sum_le D hβ r
  have hlog : 0 ≤ (q : ℝ) * Real.logb 2 J :=
    mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_two
      (by exact_mod_cast (show 1 ≤ J from hJ)))
  apply hh.trans
  apply add_le_add le_rfl
  unfold stripEntropyLossBit
  rw [← Finset.mul_sum]
  calc
    _ = (((q : ℝ) * Real.logb 2 J) * (2 * (q : ℝ) * (J : ℝ))) *
        (∑ k : Fin r, stripOrbitError D r k.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hlog (by positivity))

/-- Exact agreement between the two observation notations used. -/
theorem stripEntropy_eq_translatedObservationEntropy
    (D : PisotSpectralData A β) (hβ : 1 < β)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) (r : ℕ) (t : UnitAddTorus (Fin q)) :
    LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν (stripLabel D hβ r t) =
      LambertDigits.Averages.finiteEntropy
        (translatedObservationMass ν (stripLabel D hβ r 0) t) := by
  unfold LambertDigits.Pisot.Transfer.probabilityObservationEntropy
  congr 1
  funext a
  unfold translatedObservationMass
  congr 1
  ext x
  change stripLabel D hβ r t x = a ↔ stripLabel D hβ r 0 (x - t) = a
  rw [stripLabel_sub]

/-- The Haar side costs exactly the exponential main rate plus a fixed constant. -/
theorem stripHaarEntropyNat_le (D : PisotSpectralData A β) (hβ : 1 < β) (r : ℕ) :
    LambertDigits.Averages.finiteEntropy (haarObservationMass (stripLabel D hβ r 0)) * Real.log 2 ≤
      (r : ℝ) * Real.log β + Real.log (2 * ‖D.coordinate.toContinuousLinearMap‖ + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard := LambertDigits.Pisot.Transfer.probabilityObservationEntropy_le_log_card (LambertDigits.Pisot.Transfer.haarLaw q)
    (stripLabel D hβ r 0) (measurable_stripLabel_point D hβ r 0)
  have hn : (0 : ℝ) < stripAlphabetSize D r := Nat.cast_pos.mpr (stripAlphabetSize_pos D r)
  have hL : 0 < 2 * ‖D.coordinate.toContinuousLinearMap‖ + 1 := by positivity
  have hpow : 0 < β ^ r := pow_pos (lt_trans zero_lt_one hβ) r
  calc
    _ ≤ Real.logb 2 (stripAlphabetSize D r) * Real.log 2 := by
      unfold haarObservationMass
      simpa only [LambertDigits.Pisot.Transfer.probabilityObservationEntropy,
        Fintype.card_fin] using mul_le_mul_of_nonneg_right hcard hlog2.le
    _ = Real.log (stripAlphabetSize D r) := by
      rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
    _ ≤ Real.log ((2 * ‖D.coordinate.toContinuousLinearMap‖ + 1) * β ^ r) :=
      Real.log_le_log hn (stripAlphabetSize_le D hβ r)
    _ = _ := by
      rw [Real.log_mul hL.ne' hpow.ne', Real.log_pow]
      ring

/-- Full averaged cube entropy forces uniformly bounded relative
entropy on the independent strip shifts. -/
theorem bounded_translatedStripRelativeEntropy
    (D : PisotSpectralData A β) (hβ : 1 < β) (J : ℕ) (hJ : 0 < J)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hfull : ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.logb 2 β ≤
      LambertDigits.Pisot.Transfer.averagedCubeBlockEntropy A J hJ ν r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (∫ t, finiteRelativeEntropyNat
        (translatedObservationMass ν (stripLabel D hβ r 0) t)
        (haarObservationMass (stripLabel D hβ r 0))
        ∂(LambertDigits.Pisot.Transfer.haarLaw q : Measure (UnitAddTorus (Fin q)))) ≤ C := by
  let C : ℝ := stripEntropyLossBit D J * Real.log 2 +
    Real.log (2 * ‖D.coordinate.toContinuousLinearMap‖ + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 ≤ C := by
    exact add_nonneg (mul_nonneg (stripEntropyLossBit_nonneg D hβ J hJ) hlog2.le)
      (Real.log_nonneg (by have := norm_nonneg D.coordinate.toContinuousLinearMap; linarith))
  refine ⟨C, hC, ?_⟩
  intro r hr
  have hlower (t : UnitAddTorus (Fin q)) :
      (r : ℝ) * Real.log β - stripEntropyLossBit D J * Real.log 2 ≤
        LambertDigits.Averages.finiteEntropy
          (translatedObservationMass ν (stripLabel D hβ r 0) t) * Real.log 2 := by
    have hh := averagedCubeBlockEntropy_le_stripEntropy D hβ J hJ ν r t
    rw [stripEntropy_eq_translatedObservationEntropy] at hh
    have hb : (r : ℝ) * Real.logb 2 β - stripEntropyLossBit D J ≤
        LambertDigits.Averages.finiteEntropy
          (translatedObservationMass ν (stripLabel D hβ r 0) t) := by linarith [hfull r hr]
    have hm := mul_le_mul_of_nonneg_right hb hlog2.le
    have heq : ((r : ℝ) * Real.logb 2 β - stripEntropyLossBit D J) * Real.log 2 =
        (r : ℝ) * Real.log β - stripEntropyLossBit D J * Real.log 2 := by
      rw [sub_mul, mul_assoc, Real.logb, div_mul_cancel₀ _ hlog2.ne']
    rwa [heq] at hm
  have hh := integral_translatedRelativeEntropy_le ν (stripLabel D hβ r 0)
    (measurable_stripLabel_point D hβ r 0)
    ((r : ℝ) * Real.log β - stripEntropyLossBit D J * Real.log 2) hlower
  have hu := stripHaarEntropyNat_le D hβ r
  dsimp [C]
  linarith

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.averagedCubeBlockEntropy_le_stripEntropy
#print axioms LambertDigits.Entropy.stripHaarEntropyNat_le
#print axioms LambertDigits.Entropy.bounded_translatedStripRelativeEntropy
