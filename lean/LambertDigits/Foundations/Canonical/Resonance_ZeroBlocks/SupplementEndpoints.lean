import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.Endpoints
import LambertDigits.Resonance.ZeroBlocks.ScalesCollection
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.ResidueClassesCollection
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.KernelCollection
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.WeightedRemainderHeight
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.WeightedRemainderExceptions
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.ExceptionsWindow

/-! # Combined optional proof interface for the general resonance continuation

The declarations below check that the main conclusions
and their auxiliary estimates can be used together in one
Lean environment. Each statement is printed together with
the axioms on which its proof depends. These checks concern
the indicated results on zero blocks, Lambert series and
remainders.
-/

#check @LambertDigits.Resonance.ZeroBlocks.thm_zero
#check @LambertDigits.Resonance.ZeroBlocks.lambert_resonant
#check @LambertDigits.Resonance.ZeroBlocks.rad_bernoulli_test_relative
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.mean_residueHitKernel_le_supportDensity
#check @LambertDigits.Resonance.ZeroBlocks.WeightedHeight.residueHeight_le_weight
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.trueHit_prime_overflow_count_le
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.bufferedHit_core_tail_count_le

#print axioms LambertDigits.Resonance.ZeroBlocks.thm_zero
#print axioms LambertDigits.Resonance.ZeroBlocks.lambert_resonant
#print axioms LambertDigits.Resonance.ZeroBlocks.rad_bernoulli_test_relative
#print axioms LambertDigits.Resonance.ZeroBlocks.WeightedHeight.residueHeight_le_weight
#print axioms LambertDigits.Resonance.ZeroBlocks.MStarData.trueHit_prime_overflow_count_le
#print axioms LambertDigits.Resonance.ZeroBlocks.MStarData.bufferedHit_core_tail_count_le
