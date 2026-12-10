import LambertDigits.Profiles.Adaptive.SharpnessRootLattice
import LambertDigits.Profiles.Adaptive.SampleEvents

/-! # Actual Poisson mass near translated root-lattice boundaries -/
noncomputable section
open Finset Real LambertDigits.Arithmetic.Model
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.Sharpness
open LambertDigits.Arithmetic.Model.PaperParameter (poissonMass)
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), a central
Poisson radius is at most half the mean at all sufficiently large means.
-/
theorem centralRadiusLeHalf {μ : ℝ} {R : ℕ} (hμ : 0<μ)
    (hlarge : 4*(R : ℝ)^2 ≤ μ) : (R : ℝ)*sqrt μ ≤ μ/2 := by
  have hs := sqrt_nonneg μ
  have hr : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have hsq := sq_sqrt hμ.le
  have hroot : 2*(R : ℝ) ≤ sqrt μ := by nlinarith
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hroot)]

/-- Paper: rem:profile-window-sharpness (Remark F.34), the literal
finite set of Poisson indices in the central lattice neighbourhood.
-/
def centralLatticeIndices (μ phase δ : ℝ) (R : ℕ) : Finset ℕ :=
  (range (⌈2*μ⌉₊+1)).filter (fun n=>
    |(n : ℝ)-μ| ≤ (R : ℝ)*sqrt μ ∧ nearInteger phase δ (4*sqrt (n : ℝ)))

/-- Paper: rem:profile-window-sharpness (Remark F.34), no central
Poisson index is discarded by the finite enclosure.
-/
theorem centralLatticeMem {μ phase δ : ℝ} {R n : ℕ} (hμ : 0<μ)
    (hlarge : 4*(R : ℝ)^2 ≤ μ)
    (hdev : |(n : ℝ)-μ| ≤ (R : ℝ)*sqrt μ)
    (hnear : nearInteger phase δ (4*sqrt (n : ℝ))) :
    n∈centralLatticeIndices μ phase δ R := by
  have hhalf := centralRadiusLeHalf hμ hlarge
  have hn : (n : ℝ) ≤ 2*μ := by have hhi := (abs_le.mp hdev).2; linarith
  have hceil : n ≤ ⌈2*μ⌉₊ := by exact_mod_cast hn.trans (Nat.le_ceil (2*μ))
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hdev,hnear⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34), the original
Poisson law on a finite set is bounded by its exact atom cap.
-/
theorem poissonFiniteEvent {μ : ℝ} (hμ : 2 ≤ μ) (S : Finset ℕ) :
    (poissonDistribution μ (by linarith)).eventMass (fun n=>n∈S) ≤
      (S.card : ℝ)*(2/sqrt μ) := by
  unfold DiscreteDistribution.eventMass
  rw [tsum_eq_sum (s:=S) (fun n hn=>by simp [hn])]
  calc
    _ = ∑n∈S,poissonMass μ n := by
      apply sum_congr rfl
      intro n hn
      simp only [if_pos hn]
      rfl
    _ ≤ ∑_n∈S,2/sqrt μ := sum_le_sum (fun n _=>poisson_mass_le_two_div_sqrt hμ n)
    _ = _ := by simp

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
central Poisson lattice mass, uniformly in the translated phase.
-/
theorem poissonCentralLattice {μ phase δ : ℝ} {R : ℕ} (hμ : 2 ≤ μ)
    (hlarge : 4*(R : ℝ)^2 ≤ μ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (poissonDistribution μ (by linarith)).eventMass
      (fun n=>|(n : ℝ)-μ| ≤ (R : ℝ)*sqrt μ ∧
        nearInteger phase δ (4*sqrt (n : ℝ))) ≤
      (8*(R : ℝ)+5)*(4*δ+2/sqrt μ) := by
  have hμpos : 0<μ := by linarith
  let S := centralLatticeIndices μ phase δ R
  have hsub := (poissonDistribution μ hμpos.le).event_mass_mono
    (fun n=>|(n : ℝ)-μ| ≤ (R : ℝ)*sqrt μ ∧ nearInteger phase δ (4*sqrt (n : ℝ)))
    (fun n=>n∈S) (fun n hn=>centralLatticeMem hμpos hlarge hn.1 hn.2)
  apply (hsub.trans (poissonFiniteEvent hμ S)).trans
  have hcard : (S.card : ℝ) ≤ (8*(R : ℝ)+5)*(2*δ*sqrt μ+1) := by
    apply centralNearIntegerCard S hμpos hδ0 hδ1
    · intro n hn
      exact (mem_filter.mp hn).2.1
    · intro n hn
      have hh := (abs_le.mp (mem_filter.mp hn).2.1).2
      have hr := centralRadiusLeHalf hμpos hlarge
      linarith
    · intro n hn
      exact (mem_filter.mp hn).2.2
  calc
    _ ≤ ((8*(R : ℝ)+5)*(2*δ*sqrt μ+1))*(2/sqrt μ) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp; ring

/-- Paper: rem:profile-window-sharpness (Remark F.34), the entire
Poisson root-lattice event has an explicit phase-uniform mass bound.
-/
theorem poissonNearInteger {μ phase δ : ℝ} {R : ℕ} (hμ : 2 ≤ μ)
    (hR : 0<R) (hlarge : 4*(R : ℝ)^2 ≤ μ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (poissonDistribution μ (by linarith)).eventMass
      (fun n=>nearInteger phase δ (4*sqrt (n : ℝ))) ≤
      (8*(R : ℝ)+5)*(4*δ+2/sqrt μ)+1/(R : ℝ)^2 := by
  have hμpos : 0<μ := by linarith
  have hRpos : 0<(R : ℝ) := by exact_mod_cast hR
  let E := fun n : ℕ=>|(n : ℝ)-μ| ≤ (R : ℝ)*sqrt μ ∧ nearInteger phase δ (4*sqrt (n : ℝ))
  let T := fun n : ℕ=>(R : ℝ)*sqrt μ ≤ |(n : ℝ)-μ|
  have htail : (poissonDistribution μ hμpos.le).eventMass T ≤ 1/(R : ℝ)^2 := by
    have h := LambertDigits.Digits.Foundation.EntropyTransfer.poisson_event_variance_bound hμpos.le
      {n|(R : ℝ)*sqrt μ ≤ |(n : ℝ)-μ|} (mul_pos hRpos (sqrt_pos.mpr hμpos)) (fun _ hn=>hn)
    have heq : μ/((R : ℝ)*sqrt μ)^2=1/(R : ℝ)^2 := by
      rw [mul_pow,sq_sqrt hμpos.le]
      field_simp
    rw [heq] at h
    exact h
  calc
    _ ≤ (poissonDistribution μ hμpos.le).eventMass (fun n=>E n ∨ T n) := by
      apply DiscreteDistribution.event_mass_mono
      intro n hn
      by_cases hc : |(n : ℝ)-μ| ≤ (R : ℝ)*sqrt μ
      · exact Or.inl ⟨hc,hn⟩
      · exact Or.inr (le_of_lt (not_le.mp hc))
    _ ≤ (poissonDistribution μ hμpos.le).eventMass E+
        (poissonDistribution μ hμpos.le).eventMass T :=
      DiscreteDistribution.event_mass_or_le _ _ _
    _ ≤ _ := add_le_add (poissonCentralLattice hμ hlarge hδ0 hδ1) htail

end LambertDigits.Profiles.Adaptive.Sharpness
#print axioms LambertDigits.Profiles.Adaptive.Sharpness.poissonNearInteger
