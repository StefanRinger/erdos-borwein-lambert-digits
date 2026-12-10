import LambertDigits.Resonance.Geometry.Converse.IntervalTower

/-! General separated interval targets. -/

namespace LambertDigits.Foundations.Analytic
noncomputable section
open Set
open scoped Classical

/-- Paper: X:atom. A target contained in a family of
closed intervals of width at most `width`, separated by at least `gap`.
The argument also works without a countability restriction on the family.
-/
def SeparatedIntervalCover (target : Set ℝ) (width gap : ℝ) : Prop :=
  ∃ family : Set (ℝ × ℝ),
    (∀ I ∈ family, I.1 ≤ I.2 ∧ I.2 - I.1 ≤ width) ∧
    (∀ I ∈ family, ∀ J ∈ family, I ≠ J →
      I.2 + gap ≤ J.1 ∨ J.2 + gap ≤ I.1) ∧
    ∀ x ∈ target, ∃ I ∈ family, I.1 ≤ x ∧ x ≤ I.2

/-- Paper: X:atom. An arbitrary outer vector shift
preserves the literal target width and gap.
-/
theorem separatedIntervalCoverTranslate {target : Set ℝ} {width gap : ℝ}
    (h : SeparatedIntervalCover target width gap) (shift : ℝ) :
    SeparatedIntervalCover {x | x + shift ∈ target} width gap := by
  obtain ⟨family, hwidth, hsep, hcover⟩ := h
  let f : ℝ × ℝ → ℝ × ℝ := fun I => (I.1 - shift, I.2 - shift)
  refine ⟨f '' family, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨I, hI, rfl⟩ := hI
    dsimp only [f]
    constructor <;> linarith [(hwidth I hI).1, (hwidth I hI).2]
  · intro I hI J hJ hne
    obtain ⟨I, hI, rfl⟩ := hI
    obtain ⟨J, hJ, rfl⟩ := hJ
    have hij : I ≠ J := by
      intro he
      exact hne (congrArg f he)
    dsimp only [f]
    rcases hsep I hI J hJ hij with hh | hh
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro x hx
    obtain ⟨I, hI, hlo, hhi⟩ := hcover (x + shift) hx
    refine ⟨f I, ⟨I, hI, rfl⟩, ?_, ?_⟩ <;> dsimp only [f] <;> linarith

/-- Paper: X:atom. The actual pivot-compatible
placements lie in one interval, including a negative exceptional factor.
The omitted tail contributes exactly `tail` to its length.
-/
theorem scaledSeparatedTowerPivotInterval {Ω : Type*}
    {target : Set ℝ} {width gap factor : ℝ}
    (hcover : SeparatedIntervalCover target width gap) (hfactor : factor ≠ 0)
    (P : Ω → Prop) (pivot rest : Ω → ℝ) (base bound tail : ℝ)
    (hgap : bound + tail < gap / |factor|)
    (hpivot : ∀ ω, P ω → 0 ≤ pivot ω ∧ pivot ω ≤ bound)
    (hrest : ∀ ω, P ω → 0 ≤ rest ω ∧ rest ω ≤ tail)
    (htarget : ∀ ω, P ω → factor * (base + pivot ω + rest ω) ∈ target) :
    ∃ lower : ℝ, ∀ ω, P ω →
      lower ≤ pivot ω ∧ pivot ω ≤ lower + (width / |factor| + tail) := by
  obtain ⟨family, hwidth, hsep, hcover⟩ := hcover
  by_cases hnonempty : ∃ ω, P ω
  · obtain ⟨ω₀, hω₀⟩ := hnonempty
    obtain ⟨I, hI, hIlo, hIhi⟩ := hcover _ (htarget ω₀ hω₀)
    have hinside : ∀ ω, P ω →
        I.1 ≤ factor * (base + pivot ω + rest ω) ∧
          factor * (base + pivot ω + rest ω) ≤ I.2 := by
      intro ω hω
      obtain ⟨J, hJ, hJlo, hJhi⟩ := hcover _ (htarget ω hω)
      have hnear : |(base + pivot ω₀ + rest ω₀) -
          (base + pivot ω + rest ω)| < gap / |factor| := by
        obtain ⟨hp0, hp1⟩ := hpivot ω₀ hω₀
        obtain ⟨hq0, hq1⟩ := hpivot ω hω
        obtain ⟨hr0, hr1⟩ := hrest ω₀ hω₀
        obtain ⟨hs0, hs1⟩ := hrest ω hω
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hclose : |factor * (base + pivot ω₀ + rest ω₀) -
          factor * (base + pivot ω + rest ω)| < gap := by
        rw [← mul_sub, abs_mul]
        calc
          _ < |factor| * (gap / |factor|) :=
            mul_lt_mul_of_pos_left hnear (abs_pos.mpr hfactor)
          _ = gap := by field_simp [abs_ne_zero.mpr hfactor]
      have hij : I = J := by
        by_contra hne
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hclose
        rcases hsep I hI J hJ hne with hh | hh <;> linarith
      simpa only [← hij] using And.intro hJlo hJhi
    rcases lt_or_gt_of_ne hfactor with hn | hp
    · have hpos : 0 < -factor := neg_pos.mpr hn
      refine ⟨(-I.2) / (-factor) - base - tail, ?_⟩
      intro ω hω
      obtain ⟨hlo, hhi⟩ := hinside ω hω
      obtain ⟨hr0, hr1⟩ := hrest ω hω
      have hl : (-I.2) / (-factor) ≤ base + pivot ω + rest ω :=
        (div_le_iff₀ hpos).mpr (by nlinarith)
      have hu : base + pivot ω + rest ω ≤ (-I.1) / (-factor) :=
        (le_div_iff₀ hpos).mpr (by nlinarith)
      have hw : (-I.1) / (-factor) - (-I.2) / (-factor) ≤ width / (-factor) := by
        convert div_le_div_of_nonneg_right (hwidth I hI).2 hpos.le using 1 <;> ring
      rw [abs_of_neg hn]
      constructor <;> linarith
    · refine ⟨I.1 / factor - base - tail, ?_⟩
      intro ω hω
      obtain ⟨hlo, hhi⟩ := hinside ω hω
      obtain ⟨hr0, hr1⟩ := hrest ω hω
      have hl : I.1 / factor ≤ base + pivot ω + rest ω :=
        (div_le_iff₀ hp).mpr (by nlinarith)
      have hu : base + pivot ω + rest ω ≤ I.2 / factor :=
        (le_div_iff₀ hp).mpr (by nlinarith)
      have hw : I.2 / factor - I.1 / factor ≤ width / factor := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (hwidth I hI).2 hp.le
      rw [abs_of_pos hp]
      constructor <;> linarith
  · refine ⟨0, ?_⟩
    intro ω hω
    exact False.elim (hnonempty ⟨ω, hω⟩)

#print axioms separatedIntervalCoverTranslate
#print axioms scaledSeparatedTowerPivotInterval

end
end LambertDigits.Foundations.Analytic
