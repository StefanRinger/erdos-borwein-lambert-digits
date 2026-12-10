import LambertDigits.Pairs.Arithmetic.UnmarkedPairLimits
import LambertDigits.Pairs.Arithmetic.UnmarkedCounts
import LambertDigits.Correlation.Natural.EPSPairs

/-! # The separate crossing boundary for the actual map n minus omega n -/

noncomputable section
open Filter Finset
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10). Actual minus
pairs crossing the source boundary u, each counted once.
-/
def omegaMinusCrossing (u : ℝ) : ℕ :=
  (relationCrossing (fun n m => LambertDigits.Arithmetic.Model.hMinus n = LambertDigits.Arithmetic.Model.hMinus m)
    ⌊u⌋₊ ⌊2*u⌋₊).card

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The minus
crossing range is controlled by the larger source endpoint.
-/
theorem omegaMinusCrossingNatBound (u : ℝ) :
    omegaMinusCrossing u ≤ (Nat.log 2 ⌊2*u⌋₊)^2 := by
  apply relationCrossingBound
  intro n m hn hnu hum hmb hnm heq
  exact LambertDigits.Arithmetic.Model.earlier_collision_displacement_minus (by omega) hmb heq

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem omegaMinusCrossingRealBound {u : ℝ} (hu : 1 ≤ u) :
    (omegaMinusCrossing u : ℝ) ≤ (Real.logb 2 (2*u))^2 := by
  have hfloor1 : 1 ≤ ⌊2*u⌋₊ := by
    simpa using Nat.floor_mono (by linarith : (1 : ℝ) ≤ 2*u)
  have hfloorpos : (0 : ℝ) < ⌊2*u⌋₊ := by
    exact_mod_cast (show 0 < ⌊2*u⌋₊ by omega)
  have hlog : (Nat.log 2 ⌊2*u⌋₊ : ℝ) ≤ Real.logb 2 (2*u) :=
    (Real.natLog_le_logb ⌊2*u⌋₊ 2).trans
      (Real.logb_le_logb_of_le (by norm_num) hfloorpos
        (Nat.floor_le (by linarith : (0 : ℝ) ≤ 2*u)))
  have hnat : (omegaMinusCrossing u : ℝ) ≤ (Nat.log 2 ⌊2*u⌋₊ : ℝ)^2 := by
    exact_mod_cast omegaMinusCrossingNatBound u
  have hnonneg : (0 : ℝ) ≤ Nat.log 2 ⌊2*u⌋₊ := Nat.cast_nonneg _
  nlinarith

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The actual
minus crossing pairs have zero relative density on all real scales.
-/
theorem omegaMinusCrossingRate :
    Tendsto (fun u : ℝ => (omegaMinusCrossing u : ℝ)/u) atTop (𝓝 0) := by
  have hd := LambertDigits.Pairs.Logarithmic.logb_sq_div_tendsto.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hd' : Tendsto (fun u : ℝ => (Real.logb 2 (2*u))^2/(2*u))
      atTop (𝓝 0) := by simpa only [Function.comp_def,id_eq] using hd
  have hlog : Tendsto (fun u : ℝ => (Real.logb 2 (2*u))^2/u)
      atTop (𝓝 0) := by
    convert hd'.const_mul 2 using 1
    · ext u
      by_cases hu : u = 0
      · simp [hu]
      · field_simp [hu]
    · norm_num
  apply squeeze_zero' ?_ ?_ hlog
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_le_div_of_nonneg_right (omegaMinusCrossingRealBound hu) (by linarith)

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The minus
cumulative increment retains its genuine source-window and crossing terms.
-/
theorem omegaMinusPairIncrement {u : ℝ} (hu : 0 < u) :
    (omegaMinusPairs (2*u) : ℝ) - (omegaMinusPairs u : ℝ) =
      u * LambertDigits.Arithmetic.Model.Cminus u + (omegaMinusCrossing u : ℝ) := by
  have hs : (omegaMinusPairs (2*u) : ℝ) = (omegaMinusPairs u : ℝ) +
      (LambertDigits.Arithmetic.Model.intervalCollisionCountMinus ⌊u⌋₊ ⌊2*u⌋₊ : ℝ) +
      (omegaMinusCrossing u : ℝ) := by
    have hh := relationDyadicDecomposition
      (fun n m => LambertDigits.Arithmetic.Model.hMinus n = LambertDigits.Arithmetic.Model.hMinus m) hu.le
    have hh' : omegaMinusPairs (2*u) = omegaMinusPairs u +
        LambertDigits.Arithmetic.Model.intervalCollisionCountMinus ⌊u⌋₊ ⌊2*u⌋₊ + omegaMinusCrossing u := by
      simpa only [omegaMinusPairs,omegaMinusCrossing,relationPrefix,relationWindow,
        relationPairs,LambertDigits.Arithmetic.Model.intervalCollisionCountMinus,LambertDigits.Arithmetic.Model.collisionPairsMinus,
        LambertDigits.Arithmetic.Model.hMinus] using hh
    exact_mod_cast hh'
  have hn : u * LambertDigits.Arithmetic.Model.Cminus u =
      (LambertDigits.Arithmetic.Model.intervalCollisionCountMinus ⌊u⌋₊ ⌊2*u⌋₊ : ℝ) := by
    unfold LambertDigits.Arithmetic.Model.Cminus
    field_simp [hu.ne']
  rw [hn]
  linarith

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The true
minus prefix limit gives its local collision limit after removing crossings.
-/
theorem omegaMinusCollisionOfPairs
    (hN : Tendsto (fun x : ℝ => (omegaMinusPairs x : ℝ)/x)
      atTop (𝓝 (1/2))) :
    Tendsto LambertDigits.Arithmetic.Model.Cminus atTop (𝓝 (1/2)) := by
  have hN' : Tendsto (fun x : ℝ =>
      (relationPrefix (fun n m => LambertDigits.Arithmetic.Model.hMinus n = LambertDigits.Arithmetic.Model.hMinus m) x : ℝ)/x)
      atTop (𝓝 (1/2)) := by
    simpa only [omegaMinusPairs,relationPrefix,relationPairs,LambertDigits.Arithmetic.Model.hMinus] using hN
  have hh := relationWindowLimitOfPrefix
    (fun n m => LambertDigits.Arithmetic.Model.hMinus n = LambertDigits.Arithmetic.Model.hMinus m) hN' omegaMinusCrossingRate
  change Tendsto (fun u : ℝ =>
    (LambertDigits.Arithmetic.Model.intervalCollisionCountMinus ⌊u⌋₊ ⌊2*u⌋₊ : ℝ)/u)
    atTop (𝓝 (1/2))
  simpa only [relationWindow,relationPairs,LambertDigits.Arithmetic.Model.Cminus,
    LambertDigits.Arithmetic.Model.intervalCollisionCountMinus,LambertDigits.Arithmetic.Model.collisionPairsMinus] using hh

/-- Paper: cor:res-natural-conditional (Corollary 3.10). Its local
collision limit determines the true cumulative minus pair count. The
needed linear bound is generated from the actual dyadic increment.
-/
theorem omegaMinusPairsOfCollision
    (hC : Tendsto LambertDigits.Arithmetic.Model.Cminus atTop (𝓝 (1/2))) :
    Tendsto (fun x : ℝ => (omegaMinusPairs x : ℝ)/x) atTop (𝓝 (1/2)) := by
  have hi : Tendsto (fun u : ℝ =>
      ((omegaMinusPairs (2*u) : ℝ) - (omegaMinusPairs u : ℝ))/u)
      atTop (𝓝 (1/2)) := by
    have hh := hC.add omegaMinusCrossingRate
    simp only [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [omegaMinusPairIncrement hu]
    field_simp [hu.ne']
  have hinc : ∀ᶠ u : ℝ in atTop,
      (omegaMinusPairs (2*u) : ℝ) - (omegaMinusPairs u : ℝ) ≤ u := by
    filter_upwards [hi.eventually_lt_const (by norm_num : (1/2 : ℝ) < 1),
      eventually_gt_atTop (0 : ℝ)] with u hh hu
    have hb := (div_lt_iff₀ hu).mp hh
    simpa only [one_mul] using hb.le
  have hm : Monotone (fun x : ℝ => (omegaMinusPairs x : ℝ)) := by
    intro x y hxy
    change (omegaMinusPairs x : ℝ) ≤ (omegaMinusPairs y : ℝ)
    rw [omegaMinusPairsEq,omegaMinusPairsEq]
    exact_mod_cast LambertDigits.Pairs.Logarithmic.N2minus_mono hxy
  obtain ⟨C,hCpos,x₀,_,hb⟩ :=
    LambertDigits.Correlation.Natural.linear_majorant_from_dyadic_increments _ hm hinc
  apply LambertDigits.Pairs.Logarithmic.dyadic_reconstruction
    (fun x : ℝ => (omegaMinusPairs x : ℝ)) le_rfl hCpos.le
  · filter_upwards [eventually_ge_atTop x₀] with x hx
    exact ⟨Nat.cast_nonneg _,hb x hx⟩
  · intro j
    exact hi.comp (tendsto_id.const_mul_atTop
      (by positivity : (0 : ℝ) < 1/(2 : ℝ)^(j+1)))

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.omegaMinusCrossingRate
#print axioms LambertDigits.Pairs.Arithmetic.omegaMinusCollisionOfPairs
#print axioms LambertDigits.Pairs.Arithmetic.omegaMinusPairsOfCollision
