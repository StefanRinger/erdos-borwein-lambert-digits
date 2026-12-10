import LambertDigits.Additive.GroupedCells
import LambertDigits.Additive.Model.TameParameters
import LambertDigits.Arithmetic.Model.PositionsTransfer

/-! # Exact grouped block normalization at every real scale -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.GroupedTame
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
unchanged tame margin occupies at most half the word at all large real scales. -/
theorem twiceMarginLeEventually (C : ℕ) :
    ∀ᶠY : ℝ in atTop,2*TameParameters.x0 C Y ≤ ell Y := by
  filter_upwards [(TameParameters.x0_div_ell_tendsto C).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ)<1/2)),ell_tendsto.eventually_ge_atTop 1]
    with Y hx he
  have heR : (0 : ℝ)<ell Y := by exact_mod_cast he
  have h := (div_le_iff₀ heR).mp hx
  have hh : 2*(TameParameters.x0 C Y : ℝ) ≤ ell Y := by linarith
  exact_mod_cast hh

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual number of complete pattern blocks tends to infinity through every real scale. -/
theorem blocksTendsto (F : Finset ℕ) (C : ℕ) :
    Tendsto (fun Y => patternBlocks F (TameParameters.x0 C Y) (ell Y)) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [twiceMarginLeEventually C,
    ell_tendsto.eventually_ge_atTop (2*(patternSpan F*K+F.sup id))] with Y hx he
  unfold patternBlocks
  apply (Nat.le_div_iff_mul_le (patternSpanPositive F)).mpr
  have hmul : patternSpan F*K+F.sup id ≤ ell Y-TameParameters.x0 C Y := by omega
  simpa only [Nat.mul_comm] using (show patternSpan F*K ≤ ell Y-TameParameters.x0 C Y-F.sup id by omega)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
actual retained word eventually contains a positive number of complete groups. -/
theorem blocksPositiveEventually (F : Finset ℕ) (C : ℕ) :
    ∀ᶠY : ℝ in atTop,0 < patternBlocks F (TameParameters.x0 C Y) (ell Y) :=
  (blocksTendsto F C).eventually_ge_atTop 1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual integer grouping loses only a fixed finite remainder. -/
theorem blockRemainderBounds (F : Finset ℕ) (x₀ ell : ℕ)
    (hb : 0 < patternBlocks F x₀ ell) :
    patternSpan F*patternBlocks F x₀ ell ≤ ell-x₀ ∧
      ell-x₀ ≤ patternSpan F*patternBlocks F x₀ ell+(F.sup id+patternSpan F) := by
  have hl := Nat.mul_div_le (ell-x₀-F.sup id) (patternSpan F)
  have hrem := Nat.mod_lt (ell-x₀-F.sup id) (patternSpanPositive F)
  have hid := Nat.mod_add_div (ell-x₀-F.sup id) (patternSpan F)
  have hpos := Nat.mul_pos (patternSpanPositive F) hb
  change patternSpan F*patternBlocks F x₀ ell ≤ ell-x₀-F.sup id at hl
  change (ell-x₀-F.sup id)%patternSpan F+
    patternSpan F*patternBlocks F x₀ ell=ell-x₀-F.sup id at hid
  constructor <;> omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal interior/group ratio tends to the grouping span, without a new scale assumption. -/
theorem interiorOverBlocksTendsto (F : Finset ℕ) (C : ℕ) :
    Tendsto (fun Y : ℝ => ((ell Y-TameParameters.x0 C Y : ℕ) : ℝ)/
      patternBlocks F (TameParameters.x0 C Y) (ell Y)) atTop (𝓝 (patternSpan F : ℝ)) := by
  have hblocksR : Tendsto
      (fun Y : ℝ => (patternBlocks F (TameParameters.x0 C Y) (ell Y) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (blocksTendsto F C)
  have herr := hblocksR.const_div_atTop ((F.sup id+patternSpan F : ℕ) : ℝ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ herr
  filter_upwards [blocksPositiveEventually F C] with Y hb
  have hbR : (0 : ℝ)<patternBlocks F (TameParameters.x0 C Y) (ell Y) := by exact_mod_cast hb
  obtain ⟨hlo,hhi⟩ := blockRemainderBounds F (TameParameters.x0 C Y) (ell Y) hb
  have hloR : (patternSpan F : ℝ)*(patternBlocks F (TameParameters.x0 C Y) (ell Y) : ℝ) ≤
      ((ell Y-TameParameters.x0 C Y : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhiR : ((ell Y-TameParameters.x0 C Y : ℕ) : ℝ) ≤
      (patternSpan F : ℝ)*(patternBlocks F (TameParameters.x0 C Y) (ell Y) : ℝ)+
        ((F.sup id+patternSpan F : ℕ) : ℝ) := by exact_mod_cast hhi
  have hnonneg : 0 ≤ ((ell Y-TameParameters.x0 C Y : ℕ) : ℝ)/
      patternBlocks F (TameParameters.x0 C Y) (ell Y)-(patternSpan F : ℝ) := by
    have h := (le_div_iff₀ hbR).mpr hloR
    linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hnonneg]
  apply (le_div_iff₀ hbR).mpr
  have heq : (((ell Y-TameParameters.x0 C Y : ℕ) : ℝ)/
      patternBlocks F (TameParameters.x0 C Y) (ell Y)-(patternSpan F : ℝ))*
      patternBlocks F (TameParameters.x0 C Y) (ell Y)=
      ((ell Y-TameParameters.x0 C Y : ℕ) : ℝ)-(patternSpan F : ℝ)*
        patternBlocks F (TameParameters.x0 C Y) (ell Y) := by field_simp
  rw [heq]
  linarith

end LambertDigits.Additive.GroupedTame
