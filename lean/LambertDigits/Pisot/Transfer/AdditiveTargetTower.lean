import LambertDigits.Pisot.Transfer.TargetIntervals
import LambertDigits.Foundations.Canonical.Foundations_Entropy.PoissonCentral

/-! # An additive Poisson target tower on the actual cube itineraries

The general tower from the entropy frame is reused directly. The new ingredients are the
geometric parameters for an arbitrary real base β > 1 and the connection
to the actual target intervals from Lemma.
-/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.Pivot LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical

namespace LambertDigits.Pisot.Transfer

def betaPivotWeight (β : ℝ) (j : ℕ) : ℝ := 1 / β ^ j

theorem betaPivotWeight_pos {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    0 < betaPivotWeight β j := by unfold betaPivotWeight; positivity

theorem betaPivotWeight_antitone {β : ℝ} (hβ : 1 ≤ β) {i j : ℕ} (hij : i ≤ j) :
    betaPivotWeight β j ≤ betaPivotWeight β i :=
  one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le zero_lt_one hβ) _)
    (pow_le_pow_right₀ hβ hij)

theorem betaPivotWeight_add (β : ℝ) (i j : ℕ) :
    betaPivotWeight β (i + j) = betaPivotWeight β i * betaPivotWeight β j := by
  simp only [betaPivotWeight, pow_add, one_div_mul_one_div]

theorem betaPivotWeight_succ (β : ℝ) (j : ℕ) :
    betaPivotWeight β (j + 1) = betaPivotWeight β j / β := by
  rw [betaPivotWeight_add]
  simp [betaPivotWeight, div_eq_mul_inv]

def betaPivotRange (β R : ℝ) (js : List ℕ) : ℝ :=
  (js.map (fun j => R * betaPivotWeight β j)).sum

/-- The exact geometric-series constant for every β>1. The finite
positions may have arbitrary omissions. -/
theorem betaPivotRange_le {β R : ℝ} (hβ : 1 < β) (hR : 0 ≤ R)
    (js : List ℕ) {H : ℕ}
    (hsort : js.Pairwise (fun i j => i < j)) (hmin : ∀ j ∈ js, H ≤ j) :
    betaPivotRange β R js ≤ (β / (β - 1)) * R * betaPivotWeight β H := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hG : 0 < β / (β - 1) := div_pos hβ0 (sub_pos.mpr hβ)
  induction js generalizing H with
  | nil =>
      simp only [betaPivotRange, List.map_nil, List.sum_nil]
      exact mul_nonneg (mul_nonneg hG.le hR) (betaPivotWeight_pos hβ0 H).le
  | cons j js ih =>
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hsort
      have htailmin : ∀ t ∈ js, j + 1 ≤ t := by
        intro t ht
        exact hfirst t ht
      have htailbound := ih htail htailmin
      have hhead := betaPivotWeight_antitone hβ.le (hmin j (by simp))
      have hidentity : R * betaPivotWeight β j +
          (β / (β - 1)) * R * betaPivotWeight β (j + 1) =
        (β / (β - 1)) * R * betaPivotWeight β j := by
        rw [betaPivotWeight_succ]
        field_simp [hβ0.ne', (sub_pos.mpr hβ).ne']
        <;> ring
      change R * betaPivotWeight β j + betaPivotRange β R js ≤ _
      calc
        _ ≤ R * betaPivotWeight β j +
            (β / (β - 1)) * R * betaPivotWeight β (j + 1) := add_le_add le_rfl htailbound
        _ = (β / (β - 1)) * R * betaPivotWeight β j := hidentity
        _ ≤ _ := mul_le_mul_of_nonneg_left hhead (mul_nonneg hG.le hR)

def betaPoissonSummand {μ ν β : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hβ : 1 < β) (j : ℕ) : FiniteSummand :=
  poissonCentralSummand hμ hν (betaPivotWeight β j)
    (betaPivotWeight_pos (lt_trans zero_lt_one hβ) j)

def betaPoissonList {μ ν β : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hβ : 1 < β) (js : List ℕ) : List FiniteSummand :=
  js.map (betaPoissonSummand hμ hν hβ)

theorem betaPoissonSummand_width {μ ν β : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hβ : 1 < β) (j : ℕ) :
    (betaPoissonSummand hμ hν hβ j).upper - (betaPoissonSummand hμ hν hβ j).lower =
      (2 * ν * sqrt μ) * betaPivotWeight β j :=
  poisson_central_summand_width hμ hν _ _

theorem betaPoissonList_width {μ ν β : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hβ : 1 < β) (js : List ℕ) :
    widthSum (betaPoissonList hμ hν hβ js) = betaPivotRange β (2 * ν * sqrt μ) js := by
  simp only [widthSum, betaPoissonList, List.map_map, Function.comp_def,
    betaPoissonSummand_width, betaPivotRange]

theorem betaPoisson_short {μ ν β δscale : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hβ : 1 < β) (hδscale : 0 ≤ δscale) (js : List ℕ) {k margin ell : ℕ}
    (hsep : js.Pairwise (fun j t => j + k < t))
    (hword : ∀ j ∈ js, j + margin ≤ ell)
    (hnum : δscale * betaPivotWeight β margin +
      (β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β k < 1) :
    ShortAtEveryPivot (betaPoissonList hμ hν hβ js) (δscale * betaPivotWeight β ell) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hR : 0 ≤ 2 * ν * sqrt μ := by positivity
  induction js with
  | nil => trivial
  | cons j js ih =>
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hsep
      have hsort : js.Pairwise (fun a b => a < b) := htail.imp (by intro a b hab; omega)
      have hmin : ∀ t ∈ js, j + k ≤ t := by
        intro t ht
        exact (hfirst t ht).le
      have htailbound := betaPivotRange_le hβ hR js hsort hmin
      have hdelta := mul_le_mul_of_nonneg_left
        (betaPivotWeight_antitone hβ.le (hword j (by simp))) hδscale
      change (δscale * betaPivotWeight β ell + widthSum (betaPoissonList hμ hν hβ js) <
          betaPivotWeight β j) ∧
        ShortAtEveryPivot (betaPoissonList hμ hν hβ js) (δscale * betaPivotWeight β ell)
      refine ⟨?_, ih htail (fun t ht => hword t (by simp [ht]))⟩
      rw [betaPoissonList_width]
      calc
        _ ≤ δscale * betaPivotWeight β (j + margin) +
            (β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β (j + k) :=
          add_le_add hdelta htailbound
        _ = betaPivotWeight β j * (δscale * betaPivotWeight β margin +
            (β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β k) := by
          rw [betaPivotWeight_add, betaPivotWeight_add]
          ring
        _ < betaPivotWeight β j * 1 := mul_lt_mul_of_pos_left hnum (betaPivotWeight_pos hβ0 j)
        _ = betaPivotWeight β j := mul_one _

theorem betaPoisson_total_width {μ ν β gap : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hβ : 1 < β) (js : List ℕ) {k H0 : ℕ}
    (hsep : js.Pairwise (fun j t => j + k < t)) (hmin : ∀ j ∈ js, H0 ≤ j)
    (hsize : (β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β H0 < gap) :
    widthSum (betaPoissonList hμ hν hβ js) < gap := by
  rw [betaPoissonList_width]
  have hsort : js.Pairwise (fun a b => a < b) := hsep.imp (by intro a b hab; omega)
  have hR : 0 ≤ 2 * ν * sqrt μ := by positivity
  exact (betaPivotRange_le hβ hR js hsort hmin).trans_lt hsize

/-- Concrete use of the existing arbitrary-target Poisson tower. Only
numeric scale and actual position conditions remain in the hypothesis. -/
theorem beta_poisson_target_tower {ι : Type*} {μ ν β δscale gap : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β) (hδscale : 0 ≤ δscale)
    (js : List ℕ) {k margin H0 ell : ℕ}
    (hsep : js.Pairwise (fun j t => j + k < t))
    (hmin : ∀ j ∈ js, H0 ≤ j) (hword : ∀ j ∈ js, j + margin ≤ ell)
    (hnum : δscale * betaPivotWeight β margin +
      (β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β k < 1)
    (hsize : (β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β H0 < gap)
    (hgap : 0 < gap) (a b : ι → ℝ)
    (hlen : ∀ i, b i - a i ≤ δscale * betaPivotWeight β ell)
    (htarget : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i) (σ : ℝ) :
    finiteSumEventMass (betaPoissonList hμ hν hβ js)
      (fun x => if σ + x ∈ ⋃ i, Set.Icc (a i) (b i) then 1 else 0) ≤
        (6 / sqrt μ) ^ js.length := by
  let scales : List {s : ℝ // 0 < s} := js.map (fun j =>
    ⟨betaPivotWeight β j, betaPivotWeight_pos (lt_trans zero_lt_one hβ) j⟩)
  have hlist : scales.map (fun s => poissonCentralSummand hμ hν s.val s.property) =
      betaPoissonList hμ hν hβ js := by
    simp only [scales, List.map_map, betaPoissonList, Function.comp_def]
    rfl
  have hs := betaPoisson_short hμ hν hβ hδscale js hsep hword hnum
  have hw := betaPoisson_total_width hμ hν hβ js hsep hmin hsize
  have ht := poisson_central_tower hμ hν scales a b
    (mul_nonneg hδscale (betaPivotWeight_pos (lt_trans zero_lt_one hβ) ell).le)
    hgap hlen htarget (by rw [hlist]; exact hs) (by rw [hlist]; exact hw) σ
  simpa only [hlist, scales, List.length_map] using ht

/-- The one-row atom bound is for the literal torus cube itinerary.
The common prime value c may be negative; its sign is handled by the
proved interval normalization, not by changing the observed word. -/
theorem poisson_cubeItinerary_atom {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (e : Fin q → ℝ) (he0 : e ≠ 0) (he : realMatrixMap A e = β • e)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∃ C_T gap : ℝ, 0 < C_T ∧ 0 < gap ∧
      ∀ μ ν : ℝ, ∀ hμ : 1 ≤ μ, ∀ hν : 2 ≤ ν,
      ∀ c : ℝ, c ≠ 0 → ∀ js : List ℕ, ∀ k margin H0 ell : ℕ, 1 ≤ ell →
      js.Pairwise (fun j t => j + k < t) →
      (∀ j ∈ js, H0 ≤ j) → (∀ j ∈ js, j + margin ≤ ell) →
      ((C_T / |c|) * betaPivotWeight β margin +
        (β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β k < 1) →
      ((β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β H0 < gap / |c|) →
      ∀ θ offset : Fin q → ℝ, ∀ σ : ℝ, ∀ w : Fin ell → Fin q → Fin J,
      finiteSumEventMass (betaPoissonList hμ hν hβ js)
        (fun x => if cubeItinerary A J hJ θ
          (torusQuotient (offset + (σ + c * x) • e)) ell 0 = w then 1 else 0) ≤
        (6 / sqrt μ) ^ js.length := by
  obtain ⟨C_T, gap, hC_T, hgap, htargets⟩ := lemma_9_1_targets A β hβ e he0 he J hJ hgrid
  refine ⟨C_T, gap, hC_T, hgap, ?_⟩
  intro μ ν hμ hν c hc js k margin H0 ell hell hsep hmin hword hnum hsize θ offset σ w
  obtain ⟨I, _hI, a, b, hcover, hlen, hseparated⟩ := htargets ell hell θ offset w
  obtain ⟨a', b', hdivide, hlen', hsep'⟩ := separated_intervals_divide a b
    (C_T / β ^ ell) gap c hc (fun i => (hlen i).1) (fun i => (hlen i).2) hseparated
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hδscale : 0 ≤ C_T / |c| := div_nonneg hC_T.le hcabs.le
  have hgap' : 0 < gap / |c| := div_pos hgap hcabs
  have hlen'' : ∀ i, b' i - a' i ≤ (C_T / |c|) * betaPivotWeight β ell := by
    intro i
    have hh := (hlen' i).2
    convert hh using 1 <;> simp only [betaPivotWeight] <;> ring
  have hbound := beta_poisson_target_tower hμ hν hβ hδscale js hsep hmin hword
    hnum hsize hgap' a' b' hlen'' hsep' (σ / c)
  have hpoint (x : ℝ) :
      (if cubeItinerary A J hJ θ (torusQuotient (offset + (σ + c * x) • e)) ell 0 = w
        then (1 : ℝ) else 0) ≤
      (if σ / c + x ∈ ⋃ i, Set.Icc (a' i) (b' i) then (1 : ℝ) else 0) := by
    by_cases hx : cubeItinerary A J hJ θ
        (torusQuotient (offset + (σ + c * x) • e)) ell 0 = w
    · have hmem : σ + c * x ∈ torusItineraryLineTarget A J hJ θ offset e w := hx
      have hold := hcover hmem
      have hscalar : c * (σ / c + x) = σ + c * x := by field_simp [hc]
      have hnew := (hdivide (σ / c + x)).mp (by rw [hscalar]; exact hold)
      simp only [if_pos hx, if_pos hnew, le_refl]
    · simp only [if_neg hx]
      split_ifs <;> norm_num
  exact (finiteSumEventMass_mono _ _ _ (fun x _ _ => hpoint x)).trans hbound

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.beta_poisson_target_tower
#print axioms LambertDigits.Pisot.Transfer.poisson_cubeItinerary_atom
