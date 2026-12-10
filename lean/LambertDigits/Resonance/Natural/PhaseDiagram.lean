import LambertDigits.Resonance.Natural.Endpoints
import LambertDigits.Resonance.Natural.BakerFiniteType
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Endpoints

/-! # The all-active phase diagram with natural word laws

The local-data adapters and primitive-base arithmetic use
`LambertDigits.Binary`. The resonant direction uses the all-scale natural
theorem; the independent direction uses finite-type normality and Baker estimates.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators NNReal

namespace LambertDigits.Binary
open LambertDigits.Resonance.ZeroBlocks Filter
open scoped Topology NNReal
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:res-phase-diagram (Corollary 3.13), reused data/arithmetic statement.
-/
def AllPrimesActive {a : ℕ} (d : MStarData a) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∉ d.S₀ → p ∈ d.P₀

/-- Paper: cor:res-phase-diagram (Corollary 3.13), reused data/arithmetic statement.
-/
def IsMAllActive (a : ℕ) (g : ℕ → ℤ) : Prop :=
  ∃ d : MStarData a, AllPrimesActive d ∧ ∀ n : ℕ, 0 < n → g n = d.coeff n

/-- Paper: cor:res-phase-diagram (Corollary 3.13), reused data/arithmetic statement.
-/
theorem IsMAllActive.isMStar {a : ℕ} {g : ℕ → ℤ} (hg : IsMAllActive a g) :
    IsMStar a g := by
  obtain ⟨d, _, hd⟩ := hg
  exact ⟨d, hd⟩

/-- Paper: cor:res-phase-diagram (Corollary 3.13), reused data/arithmetic statement.
-/
def generalDataOfAllActive {a : ℕ} (d : MStarData a) (hactive : AllPrimesActive d) :
    GeneralLocalData a where
  two_le_a := d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  G := fun p v => (d.G p v : ℤ)
  H := d.H
  G_zero := by intro p hp hn; simp [d.G_zero p hp hn]
  G_one := by intro p hp hn; simp [d.G_one_active p (hactive p hp hn)]
  H_zero := d.H_zero
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by intro p hp hn v; simpa using d.G_growth p hp hn v
  H_growth := d.H_growth

/-- Paper: cor:res-phase-diagram (Corollary 3.13), reused data/arithmetic statement.
-/
theorem generalDataOfAllActive_coeff {a : ℕ} (d : MStarData a)
    (hactive : AllPrimesActive d) (n : ℕ) :
    (generalDataOfAllActive d hactive).coeff n = d.coeff n := rfl

/-- Paper: cor:res-phase-diagram (Corollary 3.13), reused data/arithmetic statement.
-/
theorem generalData_of_IsMAllActive {a : ℕ} {g : ℕ → ℤ} (hg : IsMAllActive a g) :
    ∃ d : GeneralLocalData a, ∀ n : ℕ, 0 < n → g n = d.coeff n := by
  obtain ⟨d, hactive, hd⟩ := hg
  exact ⟨generalDataOfAllActive d hactive, hd⟩

/-- Paper: cor:res-phase-diagram (Corollary 3.13), reused data/arithmetic statement.
-/
def IsPrimitiveBase (c : ℕ) : Prop :=
  ∀ b s : ℕ, 2 ≤ b → 2 ≤ s → c ≠ b ^ s

/-- Paper: cor:res-phase-diagram (Corollary 3.13), reused data/arithmetic statement.
-/
theorem independent_power_iff_not_power {c t B : ℕ}
    (hc : 2 ≤ c) (ht : 1 ≤ t) (hB : 2 ≤ B) (hprimitive : IsPrimitiveBase c) :
    LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (c ^ t) B ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = c ^ r := by
  constructor
  · intro hind ⟨r, hr, hBr⟩
    apply hind r t (by omega) (by omega)
    calc
      (c ^ t) ^ r = c ^ (t * r) := (pow_mul c t r).symm
      _ = c ^ (r * t) := by rw [Nat.mul_comm t r]
      _ = B ^ t := by rw [hBr, pow_mul]
  · intro hnot u v hu hv heq
    have heq' : c ^ (t * u) = B ^ v := by simpa only [pow_mul] using heq
    have htu : 1 ≤ t * u := Nat.mul_pos (by omega) hu
    obtain ⟨b, s, r, hb, hs, hr, hcs, hBr⟩ :=
      common_power_of_equal_powers hc hB htu (by omega) heq'
    have hsone : s = 1 := by
      by_contra hne
      exact hprimitive b s hb (by omega) hcs
    have hcb : c = b := by simpa only [hsone, pow_one] using hcs
    exact hnot ⟨r, hr, by simpa only [hcb] using hBr⟩

/-- Paper: cor:res-phase-diagram (Corollary 3.13), reused data/arithmetic statement.
-/
theorem exists_primitive_power_base (a : ℕ) (ha : 2 ≤ a) :
    ∃ c t : ℕ, 2 ≤ c ∧ 1 ≤ t ∧ IsPrimitiveBase c ∧ a = c ^ t := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hp : IsPrimitiveBase a
    · exact ⟨a, 1, ha, le_rfl, hp, by simp⟩
    · unfold IsPrimitiveBase at hp
      push_neg at hp
      obtain ⟨b, s, hb, hs, hab⟩ := hp
      have hba : b < a := by
        rw [hab]
        exact lt_self_pow₀ (by omega : 1 < b) (by omega : 1 < s)
      obtain ⟨c, t, hc, ht, hprim, hbc⟩ := ih b hba hb
      refine ⟨c, t * s, hc, Nat.mul_pos (by omega) (by omega), hprim, ?_⟩
      rw [hab, hbc, pow_mul]

end LambertDigits.Binary

namespace LambertDigits.Resonance.Natural
open LambertDigits.Binary LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Laws

/-- Paper: cor:res-phase-diagram (Corollary 3.13), every integer base.
-/
theorem allActivePhaseDiagram_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c t B : ℕ} (hc : 2 ≤ c) (ht : 1 ≤ t)
    (hprimitive : IsPrimitiveBase c) (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : IsMAllActive (c ^ t) g) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = c ^ r := by
  constructor
  · intro hn hpower
    obtain ⟨r, hr, hBr⟩ := hpower
    subst B
    obtain ⟨d, hactive, hd⟩ := hg
    have hnot := generalNotNormal_from_AS hAS
      (generalDataOfAllActive d hactive) hc hr ht
    have hseries : seriesValue (c ^ r) g =
        seriesValue (c ^ r) (generalDataOfAllActive d hactive).coeff :=
      seriesValue_congr (c ^ r) hd
    rw [← hseries] at hnot
    exact hnot hn
  · intro hnot
    have hind := (independent_power_iff_not_power hc ht hB hprimitive).mpr hnot
    obtain ⟨d, hactive, hd⟩ := hg
    exact LambertDigits.Resonance.Geometry.Converse.thm_i_finite_type hB d hd
      (finiteType_of_independent d.two_le_a hB hind)

/-- Paper: cor:res-phase-diagram (Corollary 3.13), every excluded base.
-/
theorem allActiveNatural_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarData (c ^ t)) (hactive : AllPrimesActive d) :
    LambertDigits.Certificates.GeneralNaturalConclusion (r := r)
      (generalDataOfAllActive d hactive) :=
  generalNaturalConclusion_of_theoremAS hAS
    (generalDataOfAllActive d hactive) hc hr ht

/-- Paper: cor:res-phase-diagram (Corollary 3.13), original coefficients and phase.
-/
theorem allActiveExcludedPhaseWord_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarData (c ^ t)) (hactive : AllPrimesActive d)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (ψ : ℕ) (hψ : ψ < phasePeriod r t) (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
      (seriesValue (c ^ r) g) L v) atTop
      (𝓝 (((signedCircleLaw (seriesValue (c ^ r) g)
        (proxyCircleLaw (r := r) (generalDataOfAllActive d hactive) ψ))
        (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) := by
  have hseries : seriesValue (c ^ r) g =
      seriesValue (c ^ r) (generalDataOfAllActive d hactive).coeff :=
    seriesValue_congr (c ^ r) hg
  rw [hseries]
  exact (allActiveNatural_from_AS hAS hc hr ht d hactive).2.1 ψ hψ L v

/-- Paper: cor:res-phase-diagram (Corollary 3.13), unrestricted original words.
-/
theorem allActiveExcludedWord_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarData (c ^ t)) (hactive : AllPrimesActive d)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    Tendsto (wordNaturalFrequency (c ^ r) (seriesValue (c ^ r) g) L v) atTop
      (𝓝 ((∑ ψ : Fin (phasePeriod r t),
        (((signedCircleLaw (seriesValue (c ^ r) g)
          (proxyCircleLaw (r := r) (generalDataOfAllActive d hactive) ψ.val))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
              (phasePeriod r t : ℝ))) := by
  have hseries : seriesValue (c ^ r) g =
      seriesValue (c ^ r) (generalDataOfAllActive d hactive).coeff :=
    seriesValue_congr (c ^ r) hg
  rw [hseries]
  exact (allActiveNatural_from_AS hAS hc hr ht d hactive).2.2 L v

/-- Paper: cor:res-phase-diagram (Corollary 3.13), existence of the primitive base.
-/
theorem allActivePhaseDiagram_exists_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {a : ℕ} {g : ℕ → ℤ} (hg : IsMAllActive a g) :
    ∃ c t : ℕ, 2 ≤ c ∧ 1 ≤ t ∧ IsPrimitiveBase c ∧ a = c ^ t ∧
      ∀ B : ℕ, 2 ≤ B →
        (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔
          ¬ ∃ r : ℕ, 1 ≤ r ∧ B = c ^ r) := by
  have ha : 2 ≤ a := by obtain ⟨d, _, _⟩ := hg; exact d.two_le_a
  obtain ⟨c, t, hc, ht, hprimitive, haeq⟩ := exists_primitive_power_base a ha
  refine ⟨c, t, hc, ht, hprimitive, haeq, ?_⟩
  intro B hB
  subst a
  exact allActivePhaseDiagram_from_AS hAS hc ht hprimitive hB hg

#print axioms LambertDigits.Binary.generalDataOfAllActive_coeff
#print axioms LambertDigits.Binary.independent_power_iff_not_power
#print axioms LambertDigits.Binary.exists_primitive_power_base
#print axioms allActivePhaseDiagram_from_AS
#print axioms allActiveNatural_from_AS
#print axioms allActiveExcludedPhaseWord_from_AS
#print axioms allActiveExcludedWord_from_AS
#print axioms allActivePhaseDiagram_exists_from_AS

end LambertDigits.Resonance.Natural
