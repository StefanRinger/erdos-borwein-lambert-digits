import LambertDigits.MultiValue.Model.EmptyValues
import LambertDigits.MultiValue.Model.FiniteExceptions
import LambertDigits.MultiValue.Model.Dichotomy

/-! # The finite values actually attained on active prime classes

For the number-field application, unused labels in an arithmetic
enumeration do not impose artificial dependence hypotheses. Empty
classes can be relabelled without changing a single coefficient.
-/

noncomputable section
open scoped Classical
namespace LambertDigits.MultiValue.Model

/-- dependence is needed only for labels whose
prime class is actually nonempty.
-/
theorem notNormal_of_dependent_active_values
    {r B : ℕ} {a : Fin r → ℕ} (d : MultiValueData a) (hB : 3 ≤ B)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (V : Finset ℕ) (hV : V.Nonempty) (hV2 : ∀ v ∈ V, 2 ≤ v)
    (hused : ∀ b, (d.P b).Nonempty → a b ∈ V)
    (hdep : ∀ v ∈ V, ¬LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent v B) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) := by
  obtain ⟨c, hcV⟩ := hV
  let e := d.replaceEmptyValues (hV2 c hcV)
  have he : ∀ n : ℕ, 0 < n → g n = e.coeff n := hg
  apply notNormal_of_no_independent_value e hB he
  intro b
  change ¬LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (d.valuesWithoutEmpty c b) B
  by_cases hb : (d.P b).Nonempty
  · rw [d.valuesWithoutEmpty_of_nonempty c b hb]
    exact hdep _ (hused b hb)
  · rw [d.valuesWithoutEmpty_of_empty c b hb]
    exact hdep c hcV

/-- the normality dichotomy depends precisely
on the allowed active values once each allowed value occurs with
positive mass and every used label belongs to that set.
-/
theorem normal_iff_independent_allowed_value
    {r B : ℕ} {a : Fin r → ℕ} (d : MultiValueData a) (hB : 3 ≤ B)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (V : Finset ℕ) (hV : V.Nonempty) (hV2 : ∀ v ∈ V, 2 ≤ v)
    (hused : ∀ b, (d.P b).Nonempty → a b ∈ V)
    (hshare : ∀ v ∈ V, ∃ b, a b = v ∧ d.HasPositiveMassShare b) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) ↔
      ∃ v ∈ V, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent v B := by
  constructor
  · intro hn
    by_contra h
    apply notNormal_of_dependent_active_values d hB hg V hV hV2 hused _ hn
    intro v hv hind
    exact h ⟨v, hv, hind⟩
  · rintro ⟨v, hv, hind⟩
    obtain ⟨b, hb, hmass⟩ := hshare v hv
    apply multiValue_normal_of_independent_class d (by omega) hg b _ hmass
    simpa only [hb] using hind

#print axioms notNormal_of_dependent_active_values
#print axioms normal_iff_independent_allowed_value
end LambertDigits.MultiValue.Model
