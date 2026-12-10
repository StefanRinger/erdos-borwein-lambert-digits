import LambertDigits.Normality.Divergence.ZeroClassClosure
import LambertDigits.Normality.Divergence.ZeroExceptionClosure

/-! # The complete arithmetic zero-block approximation -/

noncomputable section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry

/-- Paper: thm:zero (Theorem 6.2). The true signed event with a quantified relative exponential error for the divergence class. -/
theorem zeroApproximation :
∀ (c r t : ℕ), 2 ≤ c → 1 ≤ r → 1 ≤ t →
    ∀ g : ℕ → ℤ, IsMStarDiv (c ^ r) g →
      ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∃ err : ℕ → ℝ,
        Tendsto (fun L => err L * Real.exp ((supportDensity g + ε / 2) * (L : ℝ)))
          atTop (𝓝 0) ∧
        (∀ᶠ L : ℕ in atTop,
          A * Real.exp (-(supportDensity g + ε / 2) * (L : ℝ)) - err L ≤
            lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
          ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
            A * Real.exp (-(supportDensity g + ε / 2) * (L : ℝ)) - err L ≤
              lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L))) := by
  intro c r t hc hr ht g hg ε hε
  obtain ⟨d, hd⟩ := hg
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  let H := heightBudget d c
  let D := supportDensity d.coeff
  let C := Parameter.mainConstant (c ^ t) ε' D H t
  let A : ℝ := (1 / 4 : ℝ) * Real.exp (-C)
  let err : ℕ → ℝ := Parameter.error (c ^ t) ε' H t r
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : supportDensity g = D := supportDensity_congr hd
  have hseries : seriesValue (c ^ t) g = seriesValue (c ^ t) d.coeff :=
    seriesValue_congr (c ^ t) hd
  have hH : 0 ≤ H := heightBudget_nonneg d hc
  obtain ⟨η, hη, hbad⟩ := zeroExceptionFrequencyUpper c r t hc hr ht d ε' hε' hε'1
  have hclass := zeroGoodFrequencyLower c r t hc hr ht d ε' hε' hε'1 η hη
  refine ⟨A, hA, err, ?_, ?_⟩
  · simpa only [hD] using
      Parameter.error_relative_tendsto_zero (B := c ^ t) (H := H)
        (t := t) (r := r)
        hε' (by omega) (by omega) hH (D + ε / 2)
  · filter_upwards [hbad, hclass] with L hbadL hclassL
    have hactual := actual_event_lower_of_good_and_exception d hc ht
      (fun N => paperWindow d c r t ε' η L N)
      (mainTerm d t ε' L - Parameter.eta L)
      (Parameter.beta (c ^ t) ε' H t r L)
      (fun _ => rfl) hbadL.1 hclassL hbadL.2
    have hexponent := Parameter.main_exponent_bound
      (B := c ^ t) (t := t) (r := r) (L := L) (H := H) hε' hε'1 (by omega) (by omega)
      (supportDensity_nonneg d.coeff) (supportDensity_le_one d.coeff)
    have hrate : (D + ε' / 3) * (L : ℝ) ≤ (D + ε / 2) * L := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg L)
      linarith
    have hexponent' : (1 + Parameter.delta ε') *
        Parameter.averagedHits (c ^ t) ε' D H t r L ≤
        (D + ε / 2) * L + C := by
      dsimp only [D, C] at hrate ⊢
      linarith
    have hmain : A * Real.exp (-(D + ε / 2) * (L : ℝ)) ≤ mainTerm d t ε' L := by
      calc
        _ = (1 / 4 : ℝ) * Real.exp (-((D + ε / 2) * L + C)) := by
          dsimp [A]
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ mainTerm d t ε' L := by
          unfold mainTerm
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          dsimp only [D, H] at hexponent' ⊢
          linarith
    have hlower : A * Real.exp (-(D + ε / 2) * (L : ℝ)) - err L ≤
        (mainTerm d t ε' L - Parameter.eta L) - Parameter.beta (c ^ t) ε' H t r L := by
      dsimp only [err, Parameter.error]
      linarith
    constructor
    · simpa only [hD, hseries] using hlower.trans hactual.1
    · intro hnonneg
      have hdnonneg : ∀ n : ℕ, 0 < n → 0 ≤ d.coeff n := by
        intro n hn
        rw [← hd n hn]
        exact hnonneg n hn
      simpa only [hD, hseries] using hlower.trans (hactual.2 hdnonneg)

#check @zeroApproximation
#print axioms zeroApproximation

end LambertDigits.Normality.Divergence
