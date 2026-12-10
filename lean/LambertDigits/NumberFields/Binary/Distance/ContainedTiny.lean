import LambertDigits.NumberFields.Binary.ContainedRepresentatives
import LambertDigits.NumberFields.Binary.ContainedMismatch
import LambertDigits.NumberFields.Binary.Distance.MertensMismatchWindow

/-! # The complete tiny-height branch for contained quadratic fields

Case IV. A finite family of genuine representatives is
fixed before the scale. Their positive actual mismatch classes yield
one uniform bound for all contained quadratic twists, including induced
characters of arbitrarily large modulus within the allowed range.
-/
noncomputable section
open Filter Finset LambertDigits.NumberFields.Ideals
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Binary

private theorem finite_positive_lower {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ w i := by
  let D : ℝ := 1 + ∑ i, (w i)⁻¹
  have hsum : 0 ≤ ∑ i, (w i)⁻¹ := sum_nonneg (fun i _ => (inv_pos.mpr (hw i)).le)
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨D⁻¹, inv_pos.mpr hD, fun i => ?_⟩
  have hi : (w i)⁻¹ ≤ D := by
    have hh := single_le_sum (fun j (_ : j ∈ (univ : Finset ι)) =>
      (inv_pos.mpr (hw j)).le) (mem_univ i)
    dsimp [D]
    linarith
  calc
    D⁻¹ ≤ ((w i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hw i)) hi
    _ = w i := inv_inv _

variable (K : Type*) [Field K] [NumberField K]

/-- The actual contained real-character branch has a positive uniform linear saving. -/
theorem field_contained_tiny_distance (h : HasBinaryValues K)
    (hbad : ¬ (fieldBinaryAction K h).IsParityCharacter) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ,
      ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
        (∀ n : ℕ, ‖g n‖ ≤ 1) → (fieldExponentPrimeData K h).PrimeValues A X g θ →
        LambertDigits.Correlation.Interface.PhaseDistanceAtMost (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) (θ - 1 / 2) →
        ∀ q : ℕ, ∀ hq : NeZero q, (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X →
        ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → χ ≠ 1 →
        Nonempty (quadraticCharacterField q χ →ₐ[ℚ] FieldSplittingField K) →
        ∀ t : ℝ, |2 * t| < Real.log X ^ (-1 / 2 : ℝ) →
          c * LambertDigits.Collision.lambda X ≤ LambertDigits.PrimeInputs.distanceSquare g χ t (X ^ (2 : ℕ)) := by
  let L := FieldSplittingField K
  choose P κ S hκ hM hmis using fun i : ContainedCode L =>
    containedCharacter_mismatch_subclass K h hbad i.representative.character
      i.representative.quadratic i.representative.nonprincipal i.representative.embedded
  obtain ⟨c, hc, hcle⟩ := finite_positive_lower (fun i => κ i / 16)
    (fun i => div_pos (hκ i) (by norm_num))
  refine ⟨c, hc, fun A => ?_⟩
  have hmass : ∀ᶠ X : ℝ in atTop, ∀ i : ContainedCode L,
      (κ i / 16) * LambertDigits.Collision.lambda X ≤
        Distance.primeSetWindowMass (P i) (LambertDigits.PrimeInputs.modulusBound X)
          (LambertDigits.PrimeInputs.smallUpperBound X) :=
    eventually_all.mpr (fun i => Distance.positive_mertens_small_window (P i) (hκ i) (hM i))
  have hfixed : ∀ᶠ X : ℝ in atTop, ∀ i : ContainedCode L,
      ((i.representative.modulus : ℕ) : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X ∧
        (((S i).sup id : ℕ) : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X := by
    apply eventually_all.mpr
    intro i
    exact (LambertDigits.PrimeInputs.modulus_bound_tendsto.eventually_ge_atTop _).and
      (LambertDigits.PrimeInputs.modulus_bound_tendsto.eventually_ge_atTop _)
  filter_upwards [hmass, hfixed,
    Distance.real_mismatch_perturbations_eventually (fieldBinaryAction K h).m,
    LambertDigits.PrimeInputs.eventually_lambda_rpow_le_modulus_bound A,
    eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    LambertDigits.Collision.lambda_tendsto.eventually_ge_atTop 0]
    with X hmass hfixed hpert hAQ hX hlog hl
  intro g θ hg hprime hnear q hq hqX χ hχ hnon hemb t ht
  letI : NeZero q := hq
  let twist : ContainedTwist L := ⟨⟨q, NeZero.pos q⟩, χ, hχ, hnon, hemb⟩
  let i := ContainedCode.ofTwist L twist
  have hsup : LambertDigits.PrimeInputs.smallUpperBound X ≤ X ^ (2 : ℕ) :=
    (LambertDigits.PrimeInputs.exp_log_rpow_le_self (zero_lt_one.trans hX) hlog (by norm_num)).trans (by nlinarith)
  let T := Distance.primeSetWindow (P i) (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X)
  have hmem {p : ℕ} (hp : p ∈ T) :
      p.Prime ∧ (p : ℝ) ≤ LambertDigits.PrimeInputs.smallUpperBound X ∧
      LambertDigits.PrimeInputs.modulusBound X < (p : ℝ) ∧ p ∈ P i := by
    obtain ⟨hp0, hp1⟩ := mem_filter.mp hp
    obtain ⟨hpb, hpp⟩ := Nat.mem_primesLE.mp hp0
    exact ⟨hpp, (Nat.le_floor_iff' hpp.ne_zero).mp hpb, hp1⟩
  have hd := Distance.real_mismatch_set_lower (fieldExponentPrimeData K h) hg hnear hpert.1 χ T
    (fun p hp => Nat.primesLE_mono (Nat.floor_mono hsup) (mem_filter.mp hp).1)
    (fun p hp => hprime p (hmem hp).1 (hAQ.trans_lt (hmem hp).2.2.1)
      ((hmem hp).2.1.trans hsup))
    (fun p hp => by
      have hm := hmem hp
      have hgood : p ∉ S i := by
        intro hh
        have hs : p ≤ (S i).sup id := Finset.le_sup (f := id) hh
        have hsR : (p : ℝ) ≤ ((S i).sup id : ℕ) := by exact_mod_cast hs
        exact (not_le_of_gt hm.2.2.1) (hsR.trans (hfixed i).2)
      have hqp : q < p := by exact_mod_cast hqX.trans_lt hm.2.2.1
      have hrp : (i.representative.modulus : ℕ) < p := by
        exact_mod_cast (hfixed i).1.trans_lt hm.2.2.1
      have heq := ContainedCode.representative_prime_value L twist hm.1 hqp hrp
      dsimp only [twist, ContainedTwist.modulus, ContainedTwist.character, PNat.val] at heq
      have hne := (hmis i p hm.2.2.2 hgood).2
      have hne' : χ (p : ZMod q) ≠ (-1 : ℂ) ^ (fieldPrimeColor K h p).val := by
        intro he
        apply hne
        exact heq.symm.trans (by
          simpa only [twist, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] using he)
      exact Distance.quadratic_mismatch_eq_neg (NeZero.pos q) hm.1 hqp χ hχ _ hne')
    (fun p hp => hpert.2 t ht p (hmem hp).1 (hmem hp).2.1)
  exact (mul_le_mul_of_nonneg_right (hcle i) hl).trans
    ((hmass i).trans (by simpa only [Distance.primeSetWindowMass, T] using hd))

#print axioms field_contained_tiny_distance
end LambertDigits.NumberFields.Binary
