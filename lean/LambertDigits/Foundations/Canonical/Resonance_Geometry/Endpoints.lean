import LambertDigits.Foundations.Canonical.Resonance_Geometry.Assumptions
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Limits
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Exceptions
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ClassesClosure

/-! # Section endpoints without an open resonance assumption

The contract `LambertDigits.Resonance.ZeroBlocks.resonanceBound` is unchanged. Both named
arithmetic assemblies are now proved and inserted. The public theorem and
all its corollaries have no remaining assembly or resonance argument.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks

theorem resonance_bound
     :
    LambertDigits.Resonance.ZeroBlocks.resonanceBound := by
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
  obtain ⟨η, hη, hbad⟩ := exceptions_combination c r t hc hr ht d ε' hε' hε'1
  have hclass := classes_combination c r t hc hr ht d ε' hε' hε'1 η hη
  refine ⟨A, hA, err, ?_, ?_⟩
  · simpa only [hD] using
      Parameter.error_relative_tendsto_zero (B := c ^ t) (H := H)
        (t := t) (r := r)
        hε' (by omega) (by omega) hH (D + ε / 2)
  · filter_upwards [hbad, hclass] with L hbadL hclassL
    have hactual := actual_event_lower_of_good_and_exception d hc ht
      (fun N => paperWindow c r t ε' η L N)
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

theorem thm_zero 
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : IsMStar (c ^ r) g) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
        realLowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          realLowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L)) :=
  LambertDigits.Resonance.ZeroBlocks.thm_zero (resonance_bound) hc hr ht hg hε

theorem non_normal 
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : IsMStar (c ^ r) g)
    (hδ : supportDensity g < Real.log (c ^ t : ℕ)) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (seriesValue (c ^ t) g) :=
  LambertDigits.Resonance.ZeroBlocks.non_normal (resonance_bound) hc hr ht hg hδ

theorem non_normal_from_three
    
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hB : 3 ≤ c ^ t) {g : ℕ → ℤ} (hg : IsMStar (c ^ r) g) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (seriesValue (c ^ t) g) :=
  LambertDigits.Resonance.ZeroBlocks.non_normal_from_three (resonance_bound) hc hr ht hB hg

theorem corollary83_resonance
    
    {a B c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ha : a = c ^ r) (hBpow : B = c ^ t) (hB : 3 ≤ B)
    {g : ℕ → ℤ} (hg : IsMStar a g) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) :=
  LambertDigits.Resonance.ZeroBlocks.corollary83_resonance (resonance_bound)
    hc hr ht ha hBpow hB hg

theorem binary_filtered
    
    {g : ℕ → ℤ} (hg : IsMStar 2 g) (hδ : supportDensity g ≤ 2 / 3) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 g) :=
  LambertDigits.Resonance.ZeroBlocks.binary_filtered (resonance_bound) hg hδ

theorem corollary104_mobius_square
     :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 squarefreeTauCoefficients) :=
  LambertDigits.Resonance.ZeroBlocks.corollary104_mobius_square (resonance_bound)

theorem corollary104_coprime
    
    {q : ℕ} (hq : 0 < q) (hdensity : (Nat.totient q : ℝ) / q < Real.log 2) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 (coprimeTauCoefficients q)) :=
  LambertDigits.Resonance.ZeroBlocks.corollary104_coprime (resonance_bound)
    hq hdensity

theorem corollary104_odd
     :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 (coprimeTauCoefficients 2)) :=
  LambertDigits.Resonance.ZeroBlocks.corollary104_odd (resonance_bound)

theorem corollary104_three_dvd_non
     :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 (coprimeTauCoefficients 3)) :=
  LambertDigits.Resonance.ZeroBlocks.corollary104_three_dvd_non (resonance_bound)

theorem corollary104_series
    
    {q : ℕ} (hq : 0 < q) (hdensity : (Nat.totient q : ℝ) / q < Real.log 2) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2
      (∑' n : {n : ℕ+ // Nat.Coprime (n : ℕ) q},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ)) :=
  LambertDigits.Resonance.ZeroBlocks.corollary104_series (resonance_bound) hq hdensity

theorem thm_zero_nat
    
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : IsMStar (c ^ r) g) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
        lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L)) :=
  LambertDigits.Resonance.ZeroBlocks.thm_zero_nat (resonance_bound) hc hr ht hg hε

theorem thm_zero_euler
    
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarData (c ^ r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(eulerSupportDensity d + ε) * (L : ℝ)) ≤
        realLowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ d.coeff n) →
        Real.exp (-(eulerSupportDensity d + ε) * (L : ℝ)) ≤
          realLowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) d.coeff) L)) :=
  LambertDigits.Resonance.ZeroBlocks.thm_zero_euler (resonance_bound) hc hr ht d hε

theorem corollary83_multiplicative_dependent
    
    {a B : ℕ} (ha : 2 ≤ a) (hB : 3 ≤ B) {g : ℕ → ℤ} (hg : IsMStar a g)
    (hdep : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ a ^ u = B ^ v) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) :=
  LambertDigits.Resonance.ZeroBlocks.corollary83_multiplicative_dependent
    (resonance_bound) ha hB hg hdep

#check @resonance_bound
#check @thm_zero
#check @non_normal
#check @non_normal_from_three
#check @corollary83_resonance
#check @binary_filtered
#check @corollary104_mobius_square
#check @corollary104_coprime
#check @corollary104_odd
#check @corollary104_three_dvd_non
#check @corollary104_series
#check @thm_zero_nat
#check @thm_zero_euler
#check @corollary83_multiplicative_dependent
#print axioms resonance_bound
#print axioms thm_zero
#print axioms non_normal
#print axioms non_normal_from_three
#print axioms corollary83_resonance
#print axioms binary_filtered
#print axioms corollary104_mobius_square
#print axioms corollary104_coprime
#print axioms corollary104_odd
#print axioms corollary104_three_dvd_non
#print axioms corollary104_series
#print axioms thm_zero_nat
#print axioms thm_zero_euler
#print axioms corollary83_multiplicative_dependent

end LambertDigits.Resonance.Geometry
