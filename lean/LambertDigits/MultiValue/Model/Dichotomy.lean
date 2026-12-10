import LambertDigits.MultiValue.Model.Resonant.Endpoints
import LambertDigits.MultiValue.Model.CommonBase
import LambertDigits.MultiValue.Model.Normality

/-! # The complete multi-value dichotomy

The simultaneous common-base reduction applies to the actual full
coefficient sequence. Positive class mass is used only for the forward
normality direction.
-/

noncomputable section
open scoped Classical
namespace LambertDigits.MultiValue.Model

/-- failure of independence for every active
value forces nonnormality in any integer base at least three.
-/
theorem notNormal_of_no_independent_value {r B : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) (hB : 3 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hdep : ∀ b, ¬LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) := by
  obtain ⟨c, t, hc, ht, hBpow, weight, hweight, hvalue⟩ :=
    common_base_of_no_independent_value B (by omega) a d.two_le_value hdep
  let e := Resonant.Data.ofMultiValue d weight hc hweight hvalue
  have he : ∀ n : ℕ, 0 < n → g n = e.coeff n := hg
  subst B
  exact Resonant.notNormalOfBaseThree e hc ht hB he

/-- the exact normality equivalence when
every active value class has positive relative mass.
-/
theorem multiValue_normal_iff_independent {r B : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) (hB : 3 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hshare : ∀ b, d.HasPositiveMassShare b) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) ↔
      ∃ b, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B := by
  constructor
  · intro hn
    by_contra h
    have hdep : ∀ b, ¬LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B := by
      simpa only [not_exists] using h
    exact notNormal_of_no_independent_value d hB hg hdep hn
  · rintro ⟨b, hb⟩
    exact multiValue_normal_of_independent_class d (by omega) hg b hb (hshare b)

/-- a positive integer at least two is
independent of two exactly when it is not a power of two.
-/
theorem independent_two_iff_not_power {a : ℕ} (ha : 2 ≤ a) :
    LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a 2 ↔
      ¬∃ e : ℕ, a = 2 ^ e := by
  constructor
  · intro hind ⟨e, he⟩
    have hepos : 0 < e := by
      by_contra h
      have : e = 0 := by omega
      simp [this] at he
      omega
    exact hind 1 e (by omega) hepos (by simpa using he)
  · intro hnot u v hu hv heq
    obtain ⟨c, e, t, hc, he, ht, hac, htwo⟩ :=
      LambertDigits.Normality.Divergence.commonPowerOfEqualPowers ha (by decide) hu hv heq
    have hc2 : c ≤ 2 := by rw [htwo]; exact Nat.le_pow (by omega)
    have hceq : c = 2 := by omega
    exact hnot ⟨e, by simpa only [hceq] using hac⟩

/-- the stated positive binary direction.
-/
theorem multiValue_binary_normal_of_not_power {r : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (b : Fin r)
    (hvalue : ¬∃ e : ℕ, a b = 2 ^ e) (hshare : d.HasPositiveMassShare b) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Resonance.ZeroBlocks.seriesValue 2 g) :=
  multiValue_normal_of_independent_class d (by decide) hg b
    ((independent_two_iff_not_power (d.two_le_value b)).mpr hvalue) hshare

#print axioms multiValue_normal_iff_independent
#print axioms multiValue_binary_normal_of_not_power
end LambertDigits.MultiValue.Model
