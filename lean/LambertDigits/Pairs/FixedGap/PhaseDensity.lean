import LambertDigits.Pairs.FixedGap.PairTypes
import LambertDigits.Pairs.FixedGap.PhaseTypes

/-! # The literal natural phase density at every real scale -/

noncomputable section
open Filter Finset
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), elementary transfer of
an actual positive-prefix density from natural to all real endpoints. -/
theorem realPrefixDensityOfNatural (P : ℕ → Prop) {κ : ℝ}
    (h : Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion P) atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ => (((Ioc 0 ⌊x⌋₊).filter P).card : ℝ) / x)
      atTop (𝓝 κ) := by
  have hh := (h.comp tendsto_nat_floor_atTop).mul
    (tendsto_nat_floor_div_atTop :
      Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)/x) atTop (𝓝 1))
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hn : (⌊x⌋₊ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.floor_pos.mpr hx))
  dsimp only [Function.comp_apply, LambertDigits.Resonance.ZeroBlocks.predicateProportion]
  field_simp

/-- Paper: cor:single-gap (Corollary 4.7), existence of the exact
natural density for every mark set S and signed exponent difference m,
on all real scales. This is unconditional and uses the actual joint types. -/
theorem phaseDensityExists {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) :
    ∃ κ : ℝ, HasPhaseDensity d b m S κ := by
  obtain ⟨κ, hκ⟩ := pairTypePredicateHasDensity d.toGeneralLocalData
    (q := 1) (by decide) b (phaseTypePredicate d m S)
  refine ⟨κ, ?_⟩
  have he :
      (fun n => phaseTypePredicate d m S (LambertDigits.Binary.sourceType d.toGeneralLocalData 1 n,
        LambertDigits.Binary.sourceType d.toGeneralLocalData 1 (n+b))) = phaseEvent d b m S := by
    funext n
    exact propext (phaseTypePredicateOnSource d b m S n)
  rw [he] at hκ
  exact realPrefixDensityOfNatural (phaseEvent d b m S) hκ

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.phaseDensityExists
