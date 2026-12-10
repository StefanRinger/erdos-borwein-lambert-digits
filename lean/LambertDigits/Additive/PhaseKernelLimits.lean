import LambertDigits.Additive.PhaseVoidKernel
import LambertDigits.Arithmetic.Model.EntropyElementary

/-! # Normalized phase-kernel errors and the all-real-scale void limit

A phase has fewer target cells than the full field, so its incidence ratio
is a fixed constant that need not be two.  These finite estimates retain
that constant explicitly.  The auxiliary kernel cutoff is fixed before
the scale tends to infinity.
-/
noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i,iii)), the
antipinning budget normalized by the actual number of phase/group cells. -/
theorem phaseS2NormalizedBound {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (I m : ℕ) {a M κ r : ℝ}
    (hκ : 0 ≤ κ) (hK : F.Kbar / J ≤ κ)
    (hm : (m : ℝ) ≤ M) (hM : 0 ≤ M)
    (hI : (I : ℝ) / J ≤ r) (hlog : 0 < Real.log (1 / a)) :
    F.s2Star I m a / J ≤
      r * Real.sqrt a + 3 * M * κ / Real.log (1 / a) := by
  have hK0 : 0 ≤ F.Kbar / J := div_nonneg F.Kbar_nonneg (Nat.cast_nonneg _)
  have hfirst := mul_le_mul_of_nonneg_right hI (Real.sqrt_nonneg a)
  have hsecond := mul_le_mul hm hK hK0 hM
  have hsecond' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsecond (by norm_num : (0 : ℝ) ≤ 3)) hlog.le
  calc
    F.s2Star I m a / J = ((I : ℝ) / J) * Real.sqrt a +
        (3 * ((m : ℝ) * (F.Kbar / J))) / Real.log (1 / a) := by
      unfold ReadField.s2Star
      ring
    _ ≤ _ := add_le_add hfirst (by simpa only [mul_assoc] using hsecond')

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i,iii)), the
normalized void error at any fixed incidence-to-cell ratio. -/
theorem phaseDeltaNormalizedBound {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (I c : ℕ) {B χ r : ℝ}
    (hJ : 0 < J) (hB : 0 ≤ B) (hχ : 0 ≤ χ) (hr : 0 ≤ r)
    (hI : (I : ℝ) / J ≤ r) (hK : (c : ℝ) * F.Kbar / J ≤ χ) :
    F.deltaVoid I c B ≤ 2 * B * χ + 4 * B * Real.sqrt (r * χ) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hII : (I : ℝ) ≤ r * J := (div_le_iff₀ hJr).mp hI
  have hKK : (c : ℝ) * F.Kbar ≤ χ * J := (div_le_iff₀ hJr).mp hK
  have hnum : (c : ℝ) * I * F.Kbar ≤ (r * χ) * (J : ℝ) ^ 2 := by
    have h := mul_le_mul hKK hII (Nat.cast_nonneg I) (by positivity : 0 ≤ χ * (J : ℝ))
    nlinarith
  have hs := Real.sqrt_le_sqrt hnum
  rw [Real.sqrt_mul (mul_nonneg hr hχ), Real.sqrt_sq (Nat.cast_nonneg J)] at hs
  have hs' : Real.sqrt ((c : ℝ) * I * F.Kbar) / J ≤ Real.sqrt (r * χ) :=
    (div_le_iff₀ hJr).mpr hs
  have hfirst := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 2 * B)
  have hsecond := mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 4 * B)
  calc
    F.deltaVoid I c B = 2 * B * ((c : ℝ) * F.Kbar / J) +
        4 * B * (Real.sqrt ((c : ℝ) * I * F.Kbar) / J) := by
      unfold ReadField.deltaVoid
      ring
    _ ≤ _ := add_le_add hfirst hsecond

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i,iii)), the
proved void kernel along every real scale, with no supplied kernel axiom
or correlation input.  The hypotheses are the actual finite field
geometry, atom, intensity and entropy-error estimates. -/
theorem phaseVoidEventually
    (Q J k I c mStar : ℝ → ℕ)
    (F : (Y : ℝ) → ReadField (Fin (Q Y)) (J Y) (k Y))
    (m : (Y : ℝ) → Fin (Q Y) → Fin (k Y) → ℕ) (eta : ℝ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hready : ∀ᶠ Y : ℝ in atTop,
      Geometry (F Y) (I Y) (c Y) (mStar Y) (m Y) ∧
      0 < J Y ∧ 0 < eta Y ∧ eta Y ≤ Real.exp (-6) ∧
      (∀ s i a, (F Y).referenceHitMass s i a ≤ eta Y))
    (hb : ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℝ in atTop, (F Y).b ≤ β + δ)
    (hd : ∀ B : ℝ, 4 < B →
      Tendsto (fun Y : ℝ => (F Y).deltaVoid (I Y) (c Y) B) atTop (𝓝 0))
    (hs : Tendsto (fun Y : ℝ => (F Y).s2Star (I Y) (mStar Y) (eta Y) / J Y)
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, Real.exp (-β) - ε ≤ (F Y).empty := by
  intro ε hε
  obtain ⟨B,hB,δ,hδ,hlast⟩ := phaseVoidLowerBound β hβ ε hε
  have hB0 : 0 < 4*B := by linarith
  have hs' := hs.const_mul (4*B)
  simp only [mul_zero] at hs'
  filter_upwards [hready,hb δ hδ,(hd B hB).eventually (ge_mem_nhds hδ),
    hs'.eventually (ge_mem_nhds hδ)] with Y hready hb hd hs
  rcases hready with ⟨hgeo,hJ,heta,he,hq⟩
  apply hlast (F Y) (I Y) (c Y) (mStar Y) (m Y) hgeo hJ (eta Y) heta he hq
    (F Y).Kbar_nonneg hb hd
  simpa only [mul_div_assoc] using hs

end LambertDigits.Additive
#print axioms LambertDigits.Additive.phaseS2NormalizedBound
#print axioms LambertDigits.Additive.phaseDeltaNormalizedBound
#print axioms LambertDigits.Additive.phaseVoidEventually
