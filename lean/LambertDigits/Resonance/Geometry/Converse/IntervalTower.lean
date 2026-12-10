import LambertDigits.Resonance.Geometry.Converse.MantissasIntervals
import LambertDigits.Resonance.Geometry.Converse.ChartsChain
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CanonicalWords

/-!
# Deterministic interval isolation at an actual tower pivot

The omitted tail is bounded on the whole prefix class. If the pivot range
plus tail is shorter than the target gap, every accepted placement uses
the same target interval. Its pivot therefore belongs to one interval of
length targetWidth + tailWidth. The target can be an actual digit word.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.EntropyTransfer

def periodicInterval (period anchor width x : ℝ) : Prop :=
  ∃ k : ℤ, anchor + period * k ≤ x ∧ x ≤ anchor + period * k + width

theorem periodic_index_eq_of_close {period anchor width x y : ℝ} {k l : ℤ}
    (hperiod : 0 < period)
    (hx : anchor + period * k ≤ x ∧ x ≤ anchor + period * k + width)
    (hy : anchor + period * l ≤ y ∧ y ≤ anchor + period * l + width)
    (hclose : |x - y| < period - width) : k = l := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hclose
  rcases lt_trichotomy k l with hkl | hkl | hlk
  · have hgap : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
    have hm := mul_le_mul_of_nonneg_left hgap hperiod.le
    nlinarith
  · exact hkl
  · have hgap : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l + 1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_left hgap hperiod.le
    nlinarith

/-- Uniform on a prefix class; there is no probabilistic assumption. -/
theorem tower_pivot_in_one_interval {Ω : Type*}
    (P : Ω → Prop) (pivot rest : Ω → ℝ)
    (base period anchor width H τ : ℝ) (hperiod : 0 < period)
    (hgap : H + τ < period - width)
    (hpivot : ∀ ω, P ω → 0 ≤ pivot ω ∧ pivot ω ≤ H)
    (hrest : ∀ ω, P ω → 0 ≤ rest ω ∧ rest ω ≤ τ)
    (htarget : ∀ ω, P ω → periodicInterval period anchor width (base + pivot ω + rest ω)) :
    ∃ u : ℝ, ∀ ω, P ω → u ≤ pivot ω ∧ pivot ω ≤ u + (width + τ) := by
  by_cases hnonempty : ∃ ω, P ω
  · obtain ⟨ω₀, hω₀⟩ := hnonempty
    obtain ⟨k, hk⟩ := htarget ω₀ hω₀
    refine ⟨anchor + period * k - base - τ, ?_⟩
    intro ω hω
    obtain ⟨l, hl⟩ := htarget ω hω
    have hclose : |(base + pivot ω₀ + rest ω₀) - (base + pivot ω + rest ω)| <
        period - width := by
      obtain ⟨hP₀, hPH₀⟩ := hpivot ω₀ hω₀
      obtain ⟨hP, hPH⟩ := hpivot ω hω
      obtain ⟨hR₀, hRτ₀⟩ := hrest ω₀ hω₀
      obtain ⟨hR, hRτ⟩ := hrest ω hω
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hkl := periodic_index_eq_of_close hperiod hk hl hclose
    rw [← hkl] at hl
    obtain ⟨hr₀, hrτ⟩ := hrest ω hω
    constructor <;> linarith
  · refine ⟨0, ?_⟩
    intro ω hω
    exact False.elim (hnonempty ⟨ω, hω⟩)

/-- An actual ordinary length-L word is contained in its literal periodic
target of interval width B^(-L). Only the harmless right endpoint is closed. -/
theorem wordCodeFin_periodic_target {B : ℕ} (hB : 0 < B)
    (L : ℕ) (x : ℝ) (c : Fin (B ^ L)) (hcode : wordCodeFin hB L x = c) :
    periodicInterval 1 ((c : ℕ) / (B : ℝ) ^ L) (1 / (B : ℝ) ^ L) x := by
  have hp : 0 < (B : ℝ) ^ L := pow_pos (Nat.cast_pos.mpr hB) L
  have hf : ⌊(B : ℝ) ^ L * Int.fract x⌋₊ = (c : ℕ) := by
    exact congrArg Fin.val hcode
  have hb := (Nat.floor_eq_iff (mul_nonneg hp.le (Int.fract_nonneg x))).mp hf
  have hlo : ((c : ℕ) : ℝ) / (B : ℝ) ^ L ≤ Int.fract x :=
    (div_le_iff₀ hp).mpr (by nlinarith [hb.1])
  have hhi : Int.fract x ≤ ((c : ℕ) : ℝ) / (B : ℝ) ^ L + 1 / (B : ℝ) ^ L := by
    rw [← add_div]
    exact (le_div_iff₀ hp).mpr (by nlinarith [hb.2])
  refine ⟨⌊x⌋, ?_, ?_⟩
  · change ((c : ℕ) : ℝ) / (B : ℝ) ^ L ≤ x - (⌊x⌋ : ℝ) at hlo
    nlinarith
  · change x - (⌊x⌋ : ℝ) ≤
      ((c : ℕ) : ℝ) / (B : ℝ) ^ L + 1 / (B : ℝ) ^ L at hhi
    nlinarith

theorem word_tower_pivot_in_one_interval {Ω : Type*} {B : ℕ}
    (hB : 0 < B) (L : ℕ) (c : Fin (B ^ L))
    (P : Ω → Prop) (pivot rest : Ω → ℝ) (base H τ : ℝ)
    (hgap : H + τ < 1 - 1 / (B : ℝ) ^ L)
    (hpivot : ∀ ω, P ω → 0 ≤ pivot ω ∧ pivot ω ≤ H)
    (hrest : ∀ ω, P ω → 0 ≤ rest ω ∧ rest ω ≤ τ)
    (hword : ∀ ω, P ω → wordCodeFin hB L (base + pivot ω + rest ω) = c) :
    ∃ u : ℝ, ∀ ω, P ω →
      u ≤ pivot ω ∧ pivot ω ≤ u + (1 / (B : ℝ) ^ L + τ) :=
  tower_pivot_in_one_interval P pivot rest base 1 ((c : ℕ) / (B : ℝ) ^ L)
    (1 / (B : ℝ) ^ L) H τ (by norm_num) hgap hpivot hrest
    (fun ω hω => wordCodeFin_periodic_target hB L _ c (hword ω hω))

theorem periodicInterval_scale_pos {γ anchor width x : ℝ} (hγ : 0 < γ)
    (h : periodicInterval 1 anchor width (γ * x)) :
    periodicInterval (1 / γ) (anchor / γ) (width / γ) x := by
  obtain ⟨k, hlo, hhi⟩ := h
  refine ⟨k, ?_, ?_⟩
  · have he : anchor / γ + (1 / γ) * (k : ℝ) = (anchor + (k : ℝ)) / γ := by ring
    rw [he]
    exact (div_le_iff₀ hγ).mpr (by nlinarith)
  · have he : anchor / γ + (1 / γ) * (k : ℝ) + width / γ =
        (anchor + (k : ℝ) + width) / γ := by ring
    rw [he]
    exact (le_div_iff₀ hγ).mpr (by nlinarith)

theorem periodicInterval_scale_neg {γ anchor width x : ℝ} (hγ : γ < 0)
    (h : periodicInterval 1 anchor width (γ * x)) :
    periodicInterval (1 / (-γ)) (-(anchor + width) / (-γ)) (width / (-γ)) x := by
  obtain ⟨k, hlo, hhi⟩ := h
  have hg : 0 < -γ := neg_pos.mpr hγ
  refine ⟨-k, ?_, ?_⟩
  · rw [Int.cast_neg]
    have he : -(anchor + width) / (-γ) + (1 / (-γ)) * (-(k : ℝ)) =
        -(anchor + (k : ℝ) + width) / (-γ) := by ring
    rw [he]
    exact (div_le_iff₀ hg).mpr (by nlinarith)
  · rw [Int.cast_neg]
    have he : -(anchor + width) / (-γ) + (1 / (-γ)) * (-(k : ℝ)) + width / (-γ) =
        -(anchor + (k : ℝ)) / (-γ) := by ring
    rw [he]
    exact (le_div_iff₀ hg).mpr (by nlinarith)

/-- Division by the possibly negative exceptional constant C_* changes
the anchor and orientation, while gap and width use its absolute value. -/
theorem scaled_word_periodic_target {B : ℕ} (hB : 0 < B)
    (L : ℕ) (c : Fin (B ^ L)) {γ : ℝ} (hγ : γ ≠ 0) :
    ∃ anchor : ℝ, ∀ x : ℝ, wordCodeFin hB L (γ * x) = c →
      periodicInterval (1 / |γ|) anchor ((1 / (B : ℝ) ^ L) / |γ|) x := by
  rcases lt_or_gt_of_ne hγ with hn | hp
  · refine ⟨-(((c : ℕ) : ℝ) / (B : ℝ) ^ L + 1 / (B : ℝ) ^ L) / (-γ), ?_⟩
    intro x hx
    simpa only [abs_of_neg hn] using
      periodicInterval_scale_neg hn (wordCodeFin_periodic_target hB L _ c hx)
  · refine ⟨(((c : ℕ) : ℝ) / (B : ℝ) ^ L) / γ, ?_⟩
    intro x hx
    simpa only [abs_of_pos hp] using
      periodicInterval_scale_pos hp (wordCodeFin_periodic_target hB L _ c hx)

theorem scaled_word_tower_pivot_in_one_interval {Ω : Type*} {B : ℕ}
    (hB : 0 < B) (L : ℕ) (c : Fin (B ^ L)) {γ : ℝ} (hγ : γ ≠ 0)
    (P : Ω → Prop) (pivot rest : Ω → ℝ) (base H τ : ℝ)
    (hgap : H + τ < 1 / |γ| - (1 / (B : ℝ) ^ L) / |γ|)
    (hpivot : ∀ ω, P ω → 0 ≤ pivot ω ∧ pivot ω ≤ H)
    (hrest : ∀ ω, P ω → 0 ≤ rest ω ∧ rest ω ≤ τ)
    (hword : ∀ ω, P ω → wordCodeFin hB L (γ * (base + pivot ω + rest ω)) = c) :
    ∃ u : ℝ, ∀ ω, P ω → u ≤ pivot ω ∧
      pivot ω ≤ u + ((1 / (B : ℝ) ^ L) / |γ| + τ) := by
  obtain ⟨anchor, htarget⟩ := scaled_word_periodic_target hB L c hγ
  exact tower_pivot_in_one_interval P pivot rest base (1 / |γ|) anchor
    ((1 / (B : ℝ) ^ L) / |γ|) H τ (div_pos (by norm_num) (abs_pos.mpr hγ))
    hgap hpivot hrest (fun ω hω => htarget _ (hword ω hω))

#print axioms tower_pivot_in_one_interval
#print axioms wordCodeFin_periodic_target
#print axioms word_tower_pivot_in_one_interval
#print axioms scaled_word_tower_pivot_in_one_interval

end LambertDigits.Resonance.Geometry.Converse
