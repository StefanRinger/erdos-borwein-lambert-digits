import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.DitherNoise
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.Resonance

/-! # Resonant frequency blocks vanish under the discrete box noise

An equivalence from `Fin T` to the paper's blocks reindexes the same Fourier
coordinates. If every positional polynomial vanishes and the frequency is
nonzero, the algebraic resonance lemma supplies a nonzero multiple of `s₀`.
The discrete box coefficient therefore vanishes exactly.
-/

open Finset

namespace LambertDigits.Averages

variable {M T q F : ℕ} [NeZero M]

omit [NeZero M] in
/-- A nonzero grid frequency has a nonzero centered integer coordinate after any
block reindexing.
-/
theorem exists_ne_zero_centered_block {κ : Type*} (length : κ → ℕ)
    (e : Fin T ≃ (i : κ) × Fin (length i)) (a : Fin T → ZMod M) (ha : a ≠ 0) :
    ∃ i j, (a (e.symm ⟨i, j⟩)).valMinAbs ≠ 0 := by
  have hne : ∃ j, a j ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  obtain ⟨j, hj⟩ := hne
  refine ⟨(e j).1, (e j).2, ?_⟩
  intro h
  apply hj
  have hc := congrArg (fun z : ℤ => (z : ZMod M)) h
  simpa only [Sigma.eta, Equiv.symm_apply_apply, ZMod.coe_valMinAbs, Int.cast_zero] using hc

/-- **Discrete box form of Lemma.** All resonant blocks force the product
box factor to vanish. The equivalence permits dependent block lengths.
-/
theorem boxDitherSpectrum_eq_zero_of_resonant {κ : Type*} {s₀ : ℕ}
    (length : κ → ℕ) (e : Fin T ≃ (i : κ) × Fin (length i))
    (hq : 0 < q) (hs₀ : 0 < s₀) (hM : q * s₀ = M) (hFM : F ≤ M)
    (a : Fin T → ZMod M) (ha : a ∈ gridFrequencyBox F T) (ha0 : a ≠ 0)
    (hres : ∀ i, ∑ j, (a (e.symm ⟨i, j⟩)).valMinAbs * (s₀ : ℤ) ^ (j : ℕ) = 0) :
    boxDitherSpectrum hq a = 0 := by
  obtain ⟨i, j, hij⟩ := exists_ne_zero_centered_block length e a ha0
  obtain ⟨k, hk, hdiv⟩ := exists_ne_zero_dvd_of_sum_mul_pow_eq_zero
    (by exact_mod_cast hs₀.ne' : (s₀ : ℤ) ≠ 0) (length i)
    (fun j => (a (e.symm ⟨i, j⟩)).valMinAbs) ⟨j, hij⟩ (hres i)
  apply boxDitherSpectrum_eq_zero_of_dvd hq hM a (e.symm ⟨i, k⟩) hk _ hdiv
  rw [← Int.natCast_natAbs]
  exact Nat.cast_lt.mpr (((mem_gridFrequencyBox_iff F a).mp ha _).trans_le hFM)

/-- A surviving nonzero box coefficient has a nonresonant arithmetic block,
which is the input to the Euler-product argument of Lemma.
-/
theorem exists_nonresonant_of_boxDitherSpectrum_ne_zero {κ : Type*} {s₀ : ℕ}
    (length : κ → ℕ) (e : Fin T ≃ (i : κ) × Fin (length i))
    (hq : 0 < q) (hs₀ : 0 < s₀) (hM : q * s₀ = M) (hFM : F ≤ M)
    (a : Fin T → ZMod M) (ha : a ∈ gridFrequencyBox F T) (ha0 : a ≠ 0)
    (hbox : boxDitherSpectrum hq a ≠ 0) :
    ∃ i, ∑ j, (a (e.symm ⟨i, j⟩)).valMinAbs * (s₀ : ℤ) ^ (j : ℕ) ≠ 0 := by
  by_contra h
  push Not at h
  exact hbox (boxDitherSpectrum_eq_zero_of_resonant length e hq hs₀ hM hFM a ha ha0 h)

end LambertDigits.Averages
