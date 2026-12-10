import LambertDigits.Thin.SparseEvents
import LambertDigits.Thin.SparseMean
import LambertDigits.Thin.SigmaCRT

/-!
# The full K3 bounds on the actual sample

The lower window position and upper divisor endpoints are established for
every admissible choice. The σ choice continues to depend on N.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The window bounds actually used in (K3) and the four counts. -/
structure SparseWindowBounds (b X L₁ L₂ : ℕ) (N N' : ℤ) : Prop where
  minimum_le : (b : ℤ) ≤ N
  first_center : (L₁ : ℤ) + 1 ≤ N
  second_center : (L₁ : ℤ) + 1 ≤ N'
  first_upper : N ≤ X
  second_upper : N' ≤ X
  first_endpoint : N + L₂ ≤ X
  first_window : ∀ i ∈ Icc (-(L₁ : ℤ)) (L₂ : ℤ), 1 ≤ N + i ∧ N + i ≤ X
  second_window : ∀ i ∈ Icc (-(L₁ : ℤ)) (L₂ : ℤ), 1 ≤ N' + i ∧ N' + i ≤ 2 * X

/-- K3 for every concrete choice whenever L₁ + L₂ < b. -/
theorem sparse_sample_window_bounds {b M z L₁ L₂ : ℕ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hL : L₁ + L₂ < b)
    {w : ℤ × ℤ}
    (hw : w ∈ sparseInitialSample M z (sparseSampleLength b M (smallPrimeProduct z)))
    {σ t' : ℤ} (hσ : σ ∈ allowedSigma M z (sparseInitialPosition b M z w))
    (ht' : t' ∈ Icc (1 : ℤ) (sparseSampleLength b M (smallPrimeProduct z) : ℤ)) :
    SparseWindowBounds b (sparseUpperPosition b M (smallPrimeProduct z)) L₁ L₂
      (sparseInitialPosition b M z w)
      (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t') := by
  let P := smallPrimeProduct z
  let T := sparseSampleLength b M P
  let X := sparseUpperPosition b M P
  let N := sparseInitialPosition b M z w
  let N' := sparseNextPosition M P N σ t'
  change SparseWindowBounds b X L₁ L₂ N N'
  have hP : 1 ≤ P := smallPrimeProduct_pos z
  have hscale := (sparseScale_ge hb hM hP).1
  have hT : 1 ≤ T := by dsimp [T, sparseSampleLength]; nlinarith
  obtain ⟨hm₀, ht⟩ := mem_product.mp hw
  have hm₀I := (mem_filter.mp hm₀).1
  have hσI := (mem_filter.mp hσ).1
  obtain ⟨hNb, hNhalf, hNN', hN'X⟩ := sparse_position_bounds hb hM hP hT hm₀I ht hσI ht'
  change (b : ℤ) ≤ N at hNb
  change N ≤ 2 * (b : ℤ) * M * P * T at hNhalf
  change N ≤ N' at hNN'
  change N' ≤ 4 * (b : ℤ) * M * P * T at hN'X
  have hXeq : (X : ℤ) = 4 * (b : ℤ) * M * P * T := by
    simp only [X, sparseUpperPosition, T, Nat.cast_mul, Nat.cast_ofNat]
  have hXb : (b : ℤ) ≤ X := by exact_mod_cast (sparseUpperPosition_ge hb hM hP).2
  have hN'X' : N' ≤ X := by rwa [hXeq]
  have hNX : N ≤ X := hNN'.trans hN'X'
  have hLZ : (L₁ : ℤ) + L₂ < b := by exact_mod_cast hL
  have hNlo : (L₁ : ℤ) + 1 ≤ N := by omega
  have hN'lo : (L₁ : ℤ) + 1 ≤ N' := by omega
  have hMPT : (1 : ℤ) ≤ (M : ℤ) * P * T := by
    have hMN : 1 ≤ M * P * T := by nlinarith
    exact_mod_cast hMN
  have hb0 : (0 : ℤ) ≤ b := by exact_mod_cast Nat.zero_le b
  have hbhalf : (b : ℤ) ≤ 2 * (b : ℤ) * M * P * T := by
    have h := mul_le_mul_of_nonneg_left hMPT hb0
    nlinarith
  have hNend : N + L₂ ≤ X := by rw [hXeq]; nlinarith
  refine ⟨hNb, hNlo, hN'lo, hNX, hN'X', hNend, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    exact ⟨by omega, by omega⟩
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    exact ⟨by omega, by omega⟩

def residualFirstLength (B q : ℕ) (c : ℕ → ℤ) (K : ℕ) : ℕ :=
  sparseFirstLength B q (reciprocalCoeffMass c) (residualMinimum c K)

def residualSecondLength (B q : ℕ) (c : ℕ → ℤ) (K : ℕ) : ℕ :=
  sparseSecondLength B q (reciprocalCoeffMass c) (residualUpperPosition c K)

theorem residualWindowLength_eq (B q : ℕ) (c : ℕ → ℤ) (K : ℕ) :
    residualWindowLength B q c K = residualFirstLength B q c K + residualSecondLength B q c K := rfl

/-- After choosing the external parameters, K3 holds for every admissible sample choice. -/
theorem eventually_residual_sample_window_bounds {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {c : ℕ → ℤ} (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) :
    ∀ᶠ K : ℕ in atTop,
      let b := residualMinimum c K
      let M := supportLcm c K
      let z := sparseSmallPrimeCutoff b
      let T := sparseSampleLength b M (smallPrimeProduct z)
      ∀ w ∈ sparseInitialSample M z T,
        ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
          ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
            SparseWindowBounds b (residualUpperPosition c K)
              (residualFirstLength B q c K) (residualSecondLength B q c K)
              (sparseInitialPosition b M z w)
              (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t') := by
  filter_upwards [eventually_residualWindowLength_lt_minimum hB q hinf hS] with K hK
  dsimp only
  intro w hw σ hσ t' ht'
  exact sparse_sample_window_bounds (residualMinimum_pos hinf K) (supportLcm_pos c K)
    (by simpa only [residualWindowLength_eq] using hK) hw hσ ht'

/-- The event-covering theorem on precisely the sample constructed in the paper. -/
theorem eventually_residual_three_events_cover {B q : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q)
    {c : ℕ → ℤ} (hc : IsThin c) (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) (r : ℤ)
    (hx : lambertSeries B c = (r : ℝ) / q) :
    ∀ᶠ K : ℕ in atTop,
      let b := residualMinimum c K
      let M := supportLcm c K
      let z := sparseSmallPrimeCutoff b
      let T := sparseSampleLength b M (smallPrimeProduct z)
      let L₁ := residualFirstLength B q c K
      let L₂ := residualSecondLength B q c K
      ∀ w ∈ sparseInitialSample M z T,
        ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
          ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
            sparseBadOne c M L₁ L₂ (sparseInitialPosition b M z w) ∨
            sparseBadTwo c M b (sparseInitialPosition b M z w) ∨
            sparseBadThree c M L₁ L₂
              (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t') := by
  filter_upwards [eventually_residual_sample_window_bounds hB q hinf hS] with K hK
  dsimp only
  intro w hw σ hσ t' ht'
  have hbounds := hK w hw σ hσ t' ht'
  have hX := (sparseUpperPosition_ge (residualMinimum_pos hinf K) (supportLcm_pos c K)
    (smallPrimeProduct_pos (sparseSmallPrimeCutoff (residualMinimum c K)))).1
  apply sparse_three_events_cover hB hq hc r hx (residualMinimum_mem hinf K)
    (sparsePosition_dvd _ _ _ _ _) (sparseNextPosition_modEq _ _ _ _ _).symm
    hbounds.first_center hbounds.second_center hbounds.first_upper hbounds.second_upper
  · exact sparseFirstLength_spec hB q _ _
  · exact (sparseSecondLength_spec hB q (reciprocalCoeffMass_nonneg c) hX).2

#print axioms sparse_sample_window_bounds
#print axioms eventually_residual_three_events_cover

end LambertDigits.Thin
