import LambertDigits.Profiles.Adaptive.PositiveFlatReadEntropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.SubsetEntropy

/-! # The complete flat correction record and its actual AP entropy cost -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages PositiveSource LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), all actual row/position
coordinates of the flat correction record.
-/
abbrev ReadIndex (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) :=
  {d // d ∈ LambertDigits.Foundations.Entropy.dilations (dilation s Y)} × Fin (extendedLength B Y+1)

/-- Paper: prop:positive (Proposition F.32), the actual full flat
correction vector on the original common source.
-/
def readCorrectionVector (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ) (an : ReadPoint s Y) (dj : ReadIndex B s Y) : ℤ :=
  readCorrection ψ f s Y dj.1.val dj.2.val an.2

/-- Paper: prop:positive (Proposition F.32), the complete flat
correction vector has entropy o(M ell), uniformly through flat scales.
-/
theorem flatReadVectorEntropySmall
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      ∃ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
        (readSample s Y hN).H (readCorrectionVector ψ f B s Y) ≤
          ε*(LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ) := by
  filter_upwards [flatReadEntropyUniformlySmall hK hs hB hf (half_pos hε),
    (extendedLengthRatioTendsto hB).eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ) < 3/2)),
    LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_ge_atTop 2]
    with Y hscalar hratio hell
  change 2 ≤ ell Y at hell
  intro hflat
  obtain ⟨hN,hscalar⟩ := hscalar hflat
  refine ⟨hN,?_⟩
  have he : (0 : ℝ) < ell Y := by exact_mod_cast (show 0 < ell Y by omega)
  have hl : (extendedLength B Y : ℝ)+1 ≤ 2*(ell Y : ℝ) := by
    have hh := (div_le_iff₀ he).mp hratio
    have he2 : (2 : ℝ) ≤ ell Y := by exact_mod_cast hell
    linarith
  calc
    _ ≤ ∑ dj : ReadIndex B s Y,
        (readSample s Y hN).H (fun an => readCorrectionVector ψ f B s Y an dj) :=
      (readSample s Y hN).H_pi_fintype_le_sum_bits _
    _ ≤ ∑ _dj : ReadIndex B s Y, ε/2 := by
      apply sum_le_sum
      intro dj _
      exact (hscalar dj.1.val dj.1.property dj.2.val (by omega)).le
    _ = (ε/2)*(LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*
        ((extendedLength B Y : ℝ)+1) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,ReadIndex,Fintype.card_prod,
        Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ ε*(LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hl
        (show 0 ≤ (ε/2)*(LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card by positivity)
      nlinarith

/-- Paper: prop:positive (Proposition F.32), the equal-weight AP
average of the genuine full-record entropy is bounded by the same mixture.
-/
theorem readAverageEntropyLeMixture (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ)
    (s : ℕ → ℝ) (Y : ℝ)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y) :
    (1/(frameworkModulus (dilation s Y) : ℝ))*
      (∑ a : Fin (frameworkModulus (dilation s Y)),
        (progressionSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val
          (framework_modulus_pos _) hN).H
            (fun n => readCorrectionVector ψ f B s Y ⟨a,n⟩)) ≤
      (readSample s Y hN).H (readCorrectionVector ψ f B s Y) := by
  have h := (Sample.uniformOn (univ : Finset (Fin (frameworkModulus (dilation s Y))))
    (by exact ⟨⟨0,framework_modulus_pos _⟩,mem_univ _⟩)).H_mixture_ge_average
      (fun a => progressionSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val
        (framework_modulus_pos _) hN) (readCorrectionVector ψ f B s Y)
  simpa only [Sample.uniformOn,card_univ,Fintype.card_fin,← mul_sum,
    readSample,progressionMixture] using h

/-- Paper: prop:positive (Proposition F.32), the actual AP-average
flat correction entropy is o(M ell); no uniform per-AP moment is asserted.
-/
theorem flatReadAverageEntropySmall
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      ∃ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
        (1/(frameworkModulus (dilation s Y) : ℝ))*
          (∑ a : Fin (frameworkModulus (dilation s Y)),
            (progressionSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val
              (framework_modulus_pos _) hN).H
                (fun n => readCorrectionVector ψ f B s Y ⟨a,n⟩)) ≤
            ε*(LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ) := by
  filter_upwards [flatReadVectorEntropySmall hK hs hB hf hε] with Y hY
  intro hflat
  obtain ⟨hN,hbound⟩ := hY hflat
  exact ⟨hN,(readAverageEntropyLeMixture ψ f B s Y hN).trans hbound⟩

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatReadVectorEntropySmall
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatReadAverageEntropySmall
