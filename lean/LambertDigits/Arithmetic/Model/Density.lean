import LambertDigits.Arithmetic.Model.MinusElementary
import Mathlib.Order.LiminfLimsup

/-!
# The literal statement about lower natural density

Density is defined over positive prefixes {1,…,N}. No ordinary
density limit is asserted. The epsilon threshold form of the main
theorems gives a lower limit; correspondingly, the image set has
upper limit at most 1−exp(−1).
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Arithmetic.Model

def positiveImage (h : ℕ → ℕ) : Set ℕ :=
  {m | ∃ n : ℕ, 1 ≤ n ∧ h n = m}

def prefixProportion (A : Set ℕ) (N : ℕ) : ℝ :=
  (prefixCount (fun m => m ∈ A) (N : ℝ) : ℝ) / N

def lowerNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (prefixProportion A) atTop

def upperNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (prefixProportion A) atTop

theorem prefixCount_nat_le (p : ℕ → Prop) (N : ℕ) :
    prefixCount p (N : ℝ) ≤ N := by
  simpa [prefixCount] using card_filter_le (Icc 1 N) p

theorem prefix_proportion_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ prefixProportion A N :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prefix_proportion_le_one (A : Set ℕ) (N : ℕ) : prefixProportion A N ≤ 1 := by
  by_cases hN : N = 0
  · simp [prefixProportion, hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply (div_le_one hNr).mpr
  exact_mod_cast prefixCount_nat_le (fun m => m ∈ A) N

theorem prefixCount_nat_compl_add (A : Set ℕ) (N : ℕ) :
    prefixCount (fun m => m ∈ A) (N : ℝ) +
      prefixCount (fun m => m ∈ Aᶜ) (N : ℝ) = N := by
  simpa [prefixCount] using
    card_filter_add_card_filter_not (s := Icc 1 N) (fun m => m ∈ A)

/-- Converting a real prefix threshold to all sufficiently large
natural prefixes; every denominator is explicitly positive. -/
theorem prefix_proportion_lower_value_eventually (A : Set ℕ) (a : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      (a - ε) * x ≤ (prefixCount (fun m => m ∈ A) x : ℝ))
    (b : ℝ) (hb : b < a) : ∀ᶠ N : ℕ in atTop, b ≤ prefixProportion A N := by
  obtain ⟨x0, hx0, hx⟩ := h (a - b) (by linarith)
  refine eventually_atTop.mpr ⟨max 1 ⌈x0⌉₊, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hceil : ⌈x0⌉₊ ≤ N := (le_max_right _ _).trans hN
  have hxN : x0 ≤ (N : ℝ) := (Nat.le_ceil x0).trans (by exact_mod_cast hceil)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (le_div_iff₀ hNr).mpr
  have hh := hx (N : ℝ) hxN
  linarith

theorem lower_density_ge_of_prefix (A : Set ℕ) (a : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      (a - ε) * x ≤ (prefixCount (fun m => m ∈ A) x : ℝ)) :
    a ≤ lowerNaturalDensity A := by
  have hco : atTop.IsCoboundedUnder (· ≥ ·) (prefixProportion A) :=
    isCoboundedUnder_ge_of_le atTop (prefix_proportion_le_one A)
  have hb : atTop.IsBoundedUnder (· ≥ ·) (prefixProportion A) :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall (prefix_proportion_nonneg A))⟩
  exact (le_liminf_iff' hco hb).mpr (prefix_proportion_lower_value_eventually A a h)

theorem upper_density_compl_le_of_prefix (A : Set ℕ) (a : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      (a - ε) * x ≤ (prefixCount (fun m => m ∈ A) x : ℝ)) :
    upperNaturalDensity Aᶜ ≤ 1 - a := by
  have hco : atTop.IsCoboundedUnder (· ≤ ·) (prefixProportion Aᶜ) :=
    isCoboundedUnder_le_of_le atTop (prefix_proportion_nonneg Aᶜ)
  have hb : atTop.IsBoundedUnder (· ≤ ·) (prefixProportion Aᶜ) :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall (prefix_proportion_le_one Aᶜ))⟩
  apply (limsup_le_iff' hco hb).mpr
  intro b hbgt
  have hlow := prefix_proportion_lower_value_eventually A a h (1 - b) (by linarith)
  filter_upwards [hlow, eventually_ge_atTop (1 : ℕ)] with N hlowN hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum : (prefixCount (fun m => m ∈ A) (N : ℝ) : ℝ) +
      (prefixCount (fun m => m ∈ Aᶜ) (N : ℝ) : ℝ) = N := by
    exact_mod_cast prefixCount_nat_compl_add A N
  have hl := (le_div_iff₀ hNr).mp hlowN
  apply (div_le_iff₀ hNr).mpr
  linarith

theorem prefixCount_nonimage_plus (x : ℝ) :
    prefixCount (fun m => m ∈ (positiveImage hPlus)ᶜ) x = V x := by
  have hp : (fun m => m ∈ (positiveImage hPlus)ᶜ) = (fun m => Hplus m = 0) := by
    funext m
    apply propext
    simp only [Set.mem_compl_iff, positiveImage, Set.mem_ofPred_eq,
      not_exists, not_and, Hplus_eq_zero_iff]
  rw [hp]
  rfl

theorem prefixCount_nonimage_minus (x : ℝ) :
    prefixCount (fun m => m ∈ (positiveImage hMinus)ᶜ) x = Vminus x := by
  have hp : (fun m => m ∈ (positiveImage hMinus)ᶜ) = (fun m => Hminus m = 0) := by
    funext m
    apply propext
    simp only [Set.mem_compl_iff, positiveImage, Set.mem_ofPred_eq,
      not_exists, not_and, Hminus_eq_zero_iff]
  rw [hp]
  rfl

theorem plus_densities_of_empty_global (h : emptyGlobal) :
    Real.exp (-1) ≤ lowerNaturalDensity (positiveImage hPlus)ᶜ ∧
      upperNaturalDensity (positiveImage hPlus) ≤ 1 - Real.exp (-1) := by
  have hp : ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      (Real.exp (-1) - ε) * x ≤
        (prefixCount (fun m => m ∈ (positiveImage hPlus)ᶜ) x : ℝ) := by
    simpa only [prefixCount_nonimage_plus, emptyGlobal] using h
  exact ⟨lower_density_ge_of_prefix _ _ hp,
    by simpa only [compl_compl] using upper_density_compl_le_of_prefix _ _ hp⟩

theorem minus_densities_of_empty_global (h : emptyMinusGlobal) :
    Real.exp (-1) ≤ lowerNaturalDensity (positiveImage hMinus)ᶜ ∧
      upperNaturalDensity (positiveImage hMinus) ≤ 1 - Real.exp (-1) := by
  have hp : ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      (Real.exp (-1) - ε) * x ≤
        (prefixCount (fun m => m ∈ (positiveImage hMinus)ᶜ) x : ℝ) := by
    simpa only [prefixCount_nonimage_minus, emptyMinusGlobal] using h
  exact ⟨lower_density_ge_of_prefix _ _ hp,
    by simpa only [compl_compl] using upper_density_compl_le_of_prefix _ _ hp⟩

#print axioms plus_densities_of_empty_global
#print axioms minus_densities_of_empty_global

end LambertDigits.Arithmetic.Model
