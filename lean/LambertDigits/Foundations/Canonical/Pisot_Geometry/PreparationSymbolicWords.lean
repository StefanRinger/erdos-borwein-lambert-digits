import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationKernel
import LambertDigits.Foundations.Canonical.Pisot_Geometry.PreparationPositiveDensity

/-! # Positive word densities in the full symbolic shift

Every finite word is realized by the canonical expansion of its rational grid
point. This identifies the natural-valued codes used in the entropy proof with
all symbolic words, and transfers positive densities to the paper's convention
of positions `1,…,X`.
-/

open Classical Finset Filter Topology Real

namespace LambertDigits.Averages

/-- The canonical code of the rational left endpoint of its cylinder is the
given code.
-/
theorem wordCode_nat_div_pow {B : ℕ} (hB : 0 < B) (r v : ℕ) (hv : v < B ^ r) :
    wordCode B r ((v : ℝ) / (B : ℝ) ^ r) = v := by
  have hpow : (0 : ℝ) < (B : ℝ) ^ r := pow_pos (by exact_mod_cast hB) r
  have hv₀ : (0 : ℝ) ≤ (v : ℝ) / (B : ℝ) ^ r := by positivity
  have hv₁ : (v : ℝ) / (B : ℝ) ^ r < 1 := by
    rw [div_lt_one hpow]
    exact_mod_cast hv
  rw [wordCode, Int.fract_eq_self.mpr ⟨hv₀, hv₁⟩,
    show (B : ℝ) ^ r * ((v : ℝ) / (B : ℝ) ^ r) = v by field_simp,
    Nat.floor_natCast]

/-- Every finite symbolic word is the canonical prefix of a rational cylinder
endpoint; no ambiguous expansion is used.
-/
theorem exists_code_of_symbolic_word {B : ℕ} (hB : 0 < B) (r : ℕ)
    (w : Fin r → Fin B) : ∃ v : Fin (B ^ r),
      wordAt (canonicalDigits hB ((v.val : ℝ) / (B : ℝ) ^ r)) 0 r = w := by
  let F (v : Fin (B ^ r)) :=
    wordAt (canonicalDigits hB ((v.val : ℝ) / (B : ℝ) ^ r)) 0 r
  have hinj : Function.Injective F := by
    intro v u heq
    apply Fin.ext
    have hcode := (wordAt_canonical_eq_iff hB r _ _).mp heq
    simpa only [wordCode_nat_div_pow hB r v.val v.isLt,
      wordCode_nat_div_pow hB r u.val u.isLt] using hcode
  have hcard : Fintype.card (Fin (B ^ r)) = Fintype.card (Fin r → Fin B) := by simp
  exact (Fintype.bijective_iff_injective_and_card F).mpr ⟨hinj, hcard⟩ |>.2 w

/-- Occurrences of a symbolic word among positions `0,…,X-1`
(Theorem, matching the original normality convention).
-/
noncomputable def symbolicWordCount {B r : ℕ} (z : ℕ → Fin B)
    (w : Fin r → Fin B) (X : ℕ) : ℕ :=
  ((range X).filter fun m => wordAt z m r = w).card

/-- Occurrences of a symbolic word among the paper's positions `1,…,X`.
-/
noncomputable def symbolicWordCountPos {B r : ℕ} (z : ℕ → Fin B)
    (w : Fin r → Fin B) (X : ℕ) : ℕ :=
  ((Icc 1 X).filter fun m => wordAt z m r = w).card

/-- Strictly positive lower natural density for every symbolic word. This is the explicit eventual linear counting formulation.
-/
def HasPositiveSymbolicWordDensity {B : ℕ} (z : ℕ → Fin B) : Prop :=
  ∀ r : ℕ, ∀ w : Fin r → Fin B, ∃ c > 0, ∀ᶠ X : ℕ in atTop,
    c * X ≤ (symbolicWordCount z w X : ℝ)

/-- All symbolic words inherit the proved lower densities of natural-valued
word codes.
-/
theorem HasPositiveLowerWordDensity.symbolic {B : ℕ} (hB : 0 < B) {α : ℝ}
    (h : HasPositiveLowerWordDensity B α) :
    HasPositiveSymbolicWordDensity (canonicalDigits hB α) := by
  intro r w
  obtain ⟨v, hv⟩ := exists_code_of_symbolic_word hB r w
  have hiff (m : ℕ) : wordAt (canonicalDigits hB α) m r = w ↔
      wordCode B r ((B : ℝ) ^ m * α) = v := by
    rw [← hv, wordAt_canonical_shift, wordAt_canonical_eq_iff,
      wordCode_nat_div_pow hB r v.val v.isLt]
  have heq (X : ℕ) : symbolicWordCount (canonicalDigits hB α) w X =
      wordCount B r α X v := by
    unfold symbolicWordCount wordCount
    congr 1
    exact filter_congr fun m _ => hiff m
  simpa only [heq] using h r v v.isLt

/-- Moving the counting interval from `[0,X)` to `[1,X]` loses at most one
occurrence.
-/
theorem symbolicWordCount_le_pos_add_one {B r : ℕ} (z : ℕ → Fin B)
    (w : Fin r → Fin B) (X : ℕ) :
    symbolicWordCount z w X ≤ symbolicWordCountPos z w X + 1 := by
  have hsub : (range X).filter (fun m => wordAt z m r = w) ⊆
      insert 0 ((Icc 1 X).filter fun m => wordAt z m r = w) := by
    intro m hm
    obtain ⟨hmX, hword⟩ := mem_filter.mp hm
    by_cases hm₀ : m = 0
    · exact mem_insert.mpr (Or.inl hm₀)
    · apply mem_insert.mpr ∘ Or.inr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (mem_range.mp hmX).le⟩, hword⟩
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- Strictly positive symbolic word densities also hold with exactly the
paper's counting convention `1 ≤ m ≤ X`.
-/
theorem HasPositiveSymbolicWordDensity.eventually_pos_count {B : ℕ} {z : ℕ → Fin B}
    (h : HasPositiveSymbolicWordDensity z) (r : ℕ) (w : Fin r → Fin B) :
    ∃ c > 0, ∀ᶠ X : ℕ in atTop, c * X ≤ (symbolicWordCountPos z w X : ℝ) := by
  obtain ⟨c, hc, hev⟩ := h r w
  have hgrowth : Tendsto (fun X : ℕ => c * X) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_natCast_atTop_atTop
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hev, hgrowth.eventually_ge_atTop 2] with X hX hlarge
  have hshift : (symbolicWordCount z w X : ℝ) ≤ symbolicWordCountPos z w X + 1 := by
    exact_mod_cast symbolicWordCount_le_pos_add_one z w X
  linarith

end LambertDigits.Averages
