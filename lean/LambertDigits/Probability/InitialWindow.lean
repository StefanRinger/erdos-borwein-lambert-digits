import LambertDigits.Probability.InitialWindowMeasurable

/-!
# S-W over an arbitrary measurable initial space

The modulus is the same explicit modulus as in the finite core. It is
chosen before the initial space, probability measure, field data and
window family.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ}
  (F : MeasurableReadField Ω J k) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Both finite errors remain separate: stopped square remainders and conditional S₂. -/
theorem window_error_mean_le_remainder {r : ℕ} {κ bw L S2Bound : ℝ}
    {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    (W : MeasurableWindowScheme F r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (lam : Ω → Fin J → ℝ) (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hS2 : F.s2Mean μ ≤ S2Bound) (theta : Fin r → ℝ) :
    F.windowErrorMean μ W lam theta ≤ windowConstant r L * (bw / κ) *
      (F.remainderAMean μ I c (L + 2) S2Bound lam / (J : ℝ) +
        Real.sqrt (F.remainderAMean μ I c (L + 2) S2Bound lam / (J : ℝ)) +
          S2Bound / (J : ℝ)) := by
  have hL := target_bound_nonneg μ hJ lam hlam0 hlamL
  have hC := F.compensator_mean_finite μ G hK hJ lam hlam hlam0 hlamL hS2
  have hQ := div_le_div_of_nonneg_right hS2 (Nat.cast_nonneg J)
  exact (F.window_error_mean_le_basis μ hJ W hκ hbw lam hlam hL hlam0 hlamL theta).trans
    (mul_le_mul_of_nonneg_left (add_le_add hC hQ)
      (mul_nonneg (window_constant_pos r L).le (div_nonneg hbw hκ.le)))

/-- A quantitative modulus for each explicit upper budget on the conditional square sum. -/
theorem window_modulus_measurable {r : ℕ} {κ bw L S2Bound epsilon : ℝ}
    {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    (W : MeasurableWindowScheme F r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (hepsilon : 0 < epsilon) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hS2 : F.s2Mean μ ≤ S2Bound)
    (hR : F.remainderAMean μ I c (L + 2) S2Bound lam ≤ windowDelta r L bw κ epsilon * (J : ℝ))
    (hQ : S2Bound ≤ windowDelta r L bw κ epsilon * (J : ℝ)) :
    ∀ theta : Fin r → ℝ, F.windowErrorMean μ W lam theta ≤ epsilon := by
  intro theta
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hR' := (div_le_iff₀ hJr).mpr hR
  have hQ' := (div_le_iff₀ hJr).mpr hQ
  have hroot := Real.sqrt_le_sqrt hR'
  have hsum : F.remainderAMean μ I c (L + 2) S2Bound lam / (J : ℝ) +
      Real.sqrt (F.remainderAMean μ I c (L + 2) S2Bound lam / (J : ℝ)) + S2Bound / (J : ℝ) ≤
      2 * windowDelta r L bw κ epsilon + Real.sqrt (windowDelta r L bw κ epsilon) := by
    linarith
  exact (F.window_error_mean_le_remainder μ G hK hJ W hκ hbw lam hlam hlam0 hlamL hS2 theta).trans
    ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (window_constant_pos r L).le (div_nonneg hbw hκ.le))).trans
        (window_delta_budget r L hbw hκ hepsilon))

#print axioms window_error_mean_le_remainder
#print axioms window_modulus_measurable
end MeasurableReadField

/-- The paper formulation: an arbitrary measurable initial space and actual conditional S₂. -/
theorem window_uniform_measurable (r : ℕ) (L bw κ epsilon : ℝ)
    (_hr : 0 < r) (_hL : 0 < L) (hbw : 0 < bw) (hκ : 0 < κ)
    (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (J k : ℕ) (F : MeasurableReadField Ω J k)
        (I c mStar : ℕ) (m : Ω → Fin k → ℕ),
        (∀ s, Geometry (F.field s) I c mStar (fun _ => m s)) →
        Integrable (fun s => (F.field s).K ()) μ → 0 < J →
        ∀ (W : MeasurableWindowScheme F r κ bw) (lam : Ω → Fin J → ℝ),
          (∀ a, Measurable (fun s => lam s a)) →
          (∀ s a, 0 ≤ lam s a) → (∀ s a, lam s a ≤ L) →
          F.remainderAMean μ I c (L + 2) (F.s2Mean μ) lam ≤ delta * (J : ℝ) →
          F.s2Mean μ ≤ delta * (J : ℝ) →
          ∀ theta : Fin r → ℝ, F.windowErrorMean μ W lam theta ≤ epsilon := by
  refine ⟨windowDelta r L bw κ epsilon, window_delta_pos r L hbw.le hκ hepsilon, ?_⟩
  intro Ω _ μ _ J k F I c mStar m G hK hJ W lam hlam hlam0 hlamL hR hQ
  exact F.window_modulus_measurable μ G hK hJ W hκ hbw.le hepsilon lam hlam hlam0 hlamL le_rfl hR hQ

/-- Extension of the finite S-W interface by the actual measurable initial integral. -/
theorem interface_sw_measurable (r : ℕ) (L bw κ epsilon : ℝ)
    (_hr : 0 < r) (_hL : 0 < L) (hbw : 0 < bw) (hκ : 0 < κ)
    (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (J k : ℕ) (F : MeasurableReadField Ω J k)
        (I c mStar : ℕ) (m : Ω → Fin k → ℕ),
        (∀ s, Geometry (F.field s) I c mStar (fun _ => m s)) →
        Integrable (fun s => (F.field s).K ()) μ → 0 < J →
        ∀ η : ℝ, 0 < η → η ≤ Real.exp (-6) → (∀ s, (F.field s).smallReference η) →
        ∀ (W : MeasurableWindowScheme F r κ bw) (lam : Ω → Fin J → ℝ),
          (∀ a, Measurable (fun s => lam s a)) →
          (∀ s a, 0 ≤ lam s a) → (∀ s a, lam s a ≤ L) →
          F.remainderAMean μ I c (L + 2) (F.s2StarMean μ I mStar η) lam ≤ delta * (J : ℝ) →
          F.s2StarMean μ I mStar η ≤ delta * (J : ℝ) →
          ∀ theta : Fin r → ℝ, F.windowErrorMean μ W lam theta ≤ epsilon := by
  refine ⟨windowDelta r L bw κ epsilon, window_delta_pos r L hbw.le hκ hepsilon, ?_⟩
  intro Ω _ μ _ J k F I c mStar m G hK hJ η hη hηsmall hq W lam hlam hlam0 hlamL hR hQ
  have hS2 := F.antipinning_mean μ G hK hη hηsmall hq
  exact F.window_modulus_measurable μ G hK hJ W hκ hbw.le hepsilon lam hlam hlam0 hlamL hS2 hR hQ

#print axioms window_uniform_measurable
#print axioms interface_sw_measurable
end LambertDigits.Probability
