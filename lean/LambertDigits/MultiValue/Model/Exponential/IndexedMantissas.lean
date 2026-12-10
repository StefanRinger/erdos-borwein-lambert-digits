import LambertDigits.MultiValue.Model.Exponential.MultiMantissas

/-! # The mantissa count on actual injectively indexed member sites

actual member sites form a subset of one complete
cell window. The full finite-type estimate is first applied to that
window with its bounded nonpivot deviation vectors, then transported
back to the individual member labels. No equidistribution statement
on a selected or conditioned subset is used.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset Filter LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

variable {rank : ℕ}

/-- A common window threshold for the complete multi-class mantissa
estimate; its existence was proved from the scalar finite-type theorem. -/
def multiMantissaThreshold {a alpha kappa c₀ : ℝ}
    (ha : 1 < a) (hkappa : 2 ≤ kappa) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-kappa) ≤ |alpha - (p : ℝ) / q|)
    {theta : Fin rank → ℝ} (pivot : Fin rank) (htheta : theta pivot = 1) : ℕ :=
  Classical.choose (eventually_atTop.mp
    (multi_power_member_intervals_of_width ha hkappa hc₀ htype pivot htheta))

section Sites

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual member indices, retaining their true locations in the
full interval. This is unrelated to the subsequently opened-card set. -/
def indexedMemberSites {Δ : ℕ} (index : ι → Fin Δ) : Finset ℕ :=
  univ.image (fun i => (index i : ℕ))

theorem indexedMemberSites_subset {Δ : ℕ} (index : ι → Fin Δ) :
    indexedMemberSites index ⊆ range Δ := by
  intro h hh
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hh
  exact mem_range.mpr (index i).isLt

/-- The literal count on individual sites equals the displayed integer
window count, since the site index map is injective. -/
theorem indexed_mantissa_interval_count_eq
    (a alpha : ℝ) (theta : Fin rank → ℝ) (epsilon : ℤ → Fin rank → ℤ)
    (j₀ : ℤ) {Δ : ℕ} (index : ι → Fin Δ) (hinj : Function.Injective index)
    (ρ : ι → ℝ) (hρ : ∀ x, ρ x = multiPowerMantissaValue a alpha theta epsilon
      (j₀ + ((index x : ℕ) : ℤ))) (u v : ℝ) :
    (((univ : Finset ι).filter (fun x => u ≤ ρ x ∧ ρ x ≤ v)).card : ℝ) =
      multiPowerMantissaCountOn a alpha theta epsilon j₀ (indexedMemberSites index) u v := by
  let f : ι → ℕ := fun x => (index x : ℕ)
  have hf : Function.Injective f := fun x y h => hinj (Fin.ext h)
  have hset : ((univ : Finset ι).filter (fun x => u ≤ ρ x ∧ ρ x ≤ v)).image f =
      (indexedMemberSites index).filter (fun (h : ℕ) =>
        u ≤ multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ∧
          multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ≤ v) := by
    ext h
    constructor
    · intro hh
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hh
      refine mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩, ?_⟩
      simpa only [hρ x, f] using (mem_filter.mp hx).2
    · intro hh
      obtain ⟨hsite, hinterval⟩ := mem_filter.mp hh
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hsite
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      simpa only [hρ x] using hinterval
  unfold multiPowerMantissaCountOn
  rw [← hset, card_image_of_injective _ hf]

/-- the coefficient-interval count used by the real
and Pisot towers, with the exact nonpivot multiplicity. Bounds are
required only at actual member sites.
-/
theorem indexed_mantissa_interval_count_le_of_threshold
    {a alpha kappa c₀ : ℝ} (ha : 1 < a) (hkappa : 2 ≤ kappa) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-kappa) ≤ |alpha - (p : ℝ) / q|)
    {theta : Fin rank → ℝ} (pivot : Fin rank) (htheta : theta pivot = 1)
    {Δ : ℕ} (hΔ : multiMantissaThreshold ha hkappa hc₀ htype pivot htheta ≤ Δ)
    (j₀ : ℤ) (index : ι → Fin Δ) (hinj : Function.Injective index)
    (epsilon : ℤ → Fin rank → ℤ) (L0 : ℕ)
    (hbound : ∀ x, ∀ b : NonPivot pivot,
      -(L0 : ℤ) ≤ epsilon (j₀ + ((index x : ℕ) : ℤ)) b ∧
        epsilon (j₀ + ((index x : ℕ) : ℤ)) b ≤ L0)
    (ρ : ι → ℝ) (hρeq : ∀ x, ρ x = multiPowerMantissaValue a alpha theta epsilon
      (j₀ + ((index x : ℕ) : ℤ)))
    (rhoMin : ℝ) (hrhoMin : 0 < rhoMin) (hrange : ∀ x, rhoMin ≤ ρ x)
    (u v : ℝ) (hwidth : v - u ≤ rhoMin * Real.log a * cellWidth kappa Δ) :
    (((univ : Finset ι).filter (fun x => u ≤ ρ x ∧ ρ x ≤ v)).card : ℝ) ≤
      4 * (Δ : ℝ) * cellWidth kappa Δ * ((2 * L0 + 1) ^ (rank - 1) : ℕ) := by
  rw [indexed_mantissa_interval_count_eq a alpha theta epsilon j₀ index hinj ρ hρeq u v]
  apply (Classical.choose_spec (eventually_atTop.mp
    (multi_power_member_intervals_of_width ha hkappa hc₀ htype pivot htheta))) Δ hΔ
      j₀ epsilon L0 (indexedMemberSites index) (indexedMemberSites_subset index)
  · intro h hh b
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hh
    exact hbound x b
  · exact hrhoMin
  · intro h hh
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hh
    rw [← hρeq x]
    exact hrange x
  · exact hwidth

/-- The actual member site factor has the indexed profile form whenever
the profile records its true class deviations at those sites. -/
theorem multiSiteMantissa_eq_indexed (a alpha : ℝ) (theta : Fin rank → ℝ)
    (exponent : ι → Fin rank → ℤ) (center : Fin rank → ℤ) (j : ι → ℕ)
    (epsilon : ℤ → Fin rank → ℤ) (j₀ : ℤ) {Δ : ℕ} (index : ι → Fin Δ)
    (hindex : ∀ x, (j x : ℤ) = j₀ + ((index x : ℕ) : ℤ))
    (hprofile : ∀ x b, epsilon (j x) b = exponent x b - center b) (x : ι) :
    multiSiteMantissa a alpha theta (exponent x) center (j x) =
      multiPowerMantissaValue a alpha theta epsilon (j₀ + ((index x : ℕ) : ℤ)) := by
  rw [← hindex x]
  unfold multiSiteMantissa multiPowerMantissaValue
  congr 1
  congr 1
  apply sum_congr rfl
  intro b hb
  rw [hprofile x b, Int.cast_sub]

end Sites

#print axioms indexed_mantissa_interval_count_le_of_threshold
#print axioms multiSiteMantissa_eq_indexed

end LambertDigits.MultiValue.Model.Exponential
