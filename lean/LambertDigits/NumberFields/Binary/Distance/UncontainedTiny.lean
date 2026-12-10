import LambertDigits.NumberFields.Binary.Distance.NegativeWindowScales
import LambertDigits.NumberFields.Binary.Distance.RealMismatch
import LambertDigits.NumberFields.Binary.Distance.SplitParity

/-! # The complete tiny-height branch for noncontained quadratic fields

Case IV. The uniform negative split-prime mass is used
in the actual root splitting field, and every selected prime contributes
to the original multivalue distance.
-/
noncomputable section
open Filter Finset LambertDigits.NumberFields.Ideals LambertDigits.NumberFields.Binary.TwistedIdeals
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary

variable (K : Type*) [Field K] [NumberField K]

/-- The noncontained real-character branch has a positive linear distance saving. -/
theorem field_uncontained_tiny_distance (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K)
    (hbal : (fieldBinaryAction K h).parityMean = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ,
      ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
        (∀ n : ℕ, ‖g n‖ ≤ 1) → (fieldExponentPrimeData K h).PrimeValues A X g θ →
        LambertDigits.Correlation.Interface.PhaseDistanceAtMost (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) (θ - 1 / 2) →
        ∀ q : ℕ, ∀ hq : NeZero q, (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X →
        ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → χ ≠ 1 →
        (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] FieldSplittingField K)) →
        ∀ t : ℝ, |2 * t| < Real.log X ^ (-1 / 2 : ℝ) →
          c * LambertDigits.Collision.lambda X ≤ LambertDigits.PrimeInputs.distanceSquare g χ t (X ^ (2 : ℕ)) := by
  obtain ⟨c, hc, hmass⟩ := Distance.negativeSplitWindow_small_scales (FieldSplittingField K)
  refine ⟨c, hc, fun A => ?_⟩
  filter_upwards [hmass, Distance.real_mismatch_perturbations_eventually (fieldBinaryAction K h).m,
    LambertDigits.PrimeInputs.eventually_lambda_rpow_le_modulus_bound A,
    LambertDigits.PrimeInputs.modulus_bound_tendsto.eventually_ge_atTop (((splitParityExceptions K).sup id : ℕ) : ℝ),
    eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hmass hpert hAQ hbad hX hlog
  intro g θ hg hprime hnear q hq hqX χ hχ hnon hnot t ht
  letI : NeZero q := hq
  have hsup : LambertDigits.PrimeInputs.smallUpperBound X ≤ X ^ (2 : ℕ) :=
    (LambertDigits.PrimeInputs.exp_log_rpow_le_self (zero_lt_one.trans hX) hlog (by norm_num)).trans (by nlinarith)
  let S : Finset ℕ := (⌊LambertDigits.PrimeInputs.smallUpperBound X⌋₊).primesLE.filter
    (fun p : ℕ => LambertDigits.PrimeInputs.modulusBound X < (p : ℝ) ∧
      p ∈ LambertDigits.Applications.Classical.idealCompletelySplitPrimes (FieldSplittingField K) ∧
      χ (p : ZMod q) = -1)
  have hmem {p : ℕ} (hp : p ∈ S) :
      p.Prime ∧ (p : ℝ) ≤ LambertDigits.PrimeInputs.smallUpperBound X ∧
      LambertDigits.PrimeInputs.modulusBound X < (p : ℝ) ∧
      p ∈ LambertDigits.Applications.Classical.idealCompletelySplitPrimes (FieldSplittingField K) ∧
      χ (p : ZMod q) = -1 := by
    obtain ⟨hp0, hp1⟩ := mem_filter.mp hp
    obtain ⟨hpb, hpp⟩ := Nat.mem_primesLE.mp hp0
    exact ⟨hpp, (Nat.le_floor_iff' hpp.ne_zero).mp hpb, hp1⟩
  have hd := Distance.real_mismatch_set_lower (fieldExponentPrimeData K h) hg hnear hpert.1 χ S
    (fun p hp => Nat.primesLE_mono (Nat.floor_mono hsup) (mem_filter.mp hp).1)
    (fun p hp => hprime p (hmem hp).1 (hAQ.trans_lt (hmem hp).2.2.1)
      ((hmem hp).2.1.trans hsup))
    (fun p hp => by
      have hm := hmem hp
      have hgood : p ∉ splitParityExceptions K := by
        intro hh
        have hs : p ≤ (splitParityExceptions K).sup id := Finset.le_sup (f := id) hh
        have hsR : (p : ℝ) ≤ ((splitParityExceptions K).sup id : ℕ) := by exact_mod_cast hs
        exact (not_le_of_gt hm.2.2.1) (hsR.trans hbad)
      have he := fieldPrimeColor_even_of_split K h hdegree hbal hm.1 hgood hm.2.2.2.1
      change χ (p : ZMod q) = -((-1 : ℂ) ^ (fieldPrimeColor K h p).val)
      rw [he.neg_one_pow]
      exact hm.2.2.2.2)
    (fun p hp => hpert.2 t ht p (hmem hp).1 (hmem hp).2.1)
  have hlow := hmass q inferInstance hqX χ hχ hnon hnot
  exact hlow.trans (by simpa only [negativeSplitWindow, S, one_div] using hd)

#print axioms field_uncontained_tiny_distance
end LambertDigits.NumberFields.Binary
