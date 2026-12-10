import LambertDigits.Additive.TruncationBounds
import LambertDigits.Additive.TruncationResidueDensity

/-! # Finite truncation errors for literal nonvalue patterns -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal count of original nonvalue patterns on every real dyadic interval. -/
def patternDyadicVoidCount (w : ℕ → ℕ) (F : Finset ℕ) (Y : ℝ) : ℕ :=
  dyadicCount (fun m => ∀ f ∈ F, H w (m+f)=0) Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
all-real-scale lower-bound form used before removing the fixed truncation. -/
def PatternDyadicLower (w : ℕ → ℕ) (F : Finset ℕ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀Y : ℝ, Y₀ ≤ Y →
    (d-ε)*Y ≤ (patternDyadicVoidCount w F Y : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), a
literal shifted discrepancy is charged injectively to a positive target. -/
theorem patternShiftedDisagreementLe (w v : ℕ → ℕ) (A B M f : ℕ) (hf : f ≤ M) :
    ((Ioc A B).filter (fun m => H w (m+f) ≠ H v (m+f))).card ≤
      ((Icc 1 (B+M)).filter (fun m => H w m ≠ H v m)).card := by
  apply card_le_card_of_injOn (fun m => m+f)
  · intro m hm
    obtain ⟨hm,hneq⟩ := mem_filter.mp hm
    have hmAB := mem_Ioc.mp hm
    change m+f ∈ (Icc 1 (B+M)).filter (fun m => H w m ≠ H v m)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hneq⟩
  · intro a _ b _ hab
    exact Nat.add_right_cancel hab

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
changed pattern is charged to at most |F| original shifted count discrepancies. -/
theorem patternDisagreementCountLe (w v : ℕ → ℕ) (F : Finset ℕ) (A B : ℕ) :
    ((Ioc A B).filter (fun m => ∃ f ∈ F, H w (m+f) ≠ H v (m+f))).card ≤
      F.card*((Icc 1 (B+F.sup id)).filter (fun m => H w m ≠ H v m)).card := by
  have heq : (Ioc A B).filter (fun m => ∃ f ∈ F, H w (m+f) ≠ H v (m+f)) =
      F.biUnion (fun f => (Ioc A B).filter (fun m => H w (m+f) ≠ H v (m+f))) := by
    ext m
    simp only [mem_filter,mem_biUnion]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ f ∈ F, ((Ioc A B).filter (fun m => H w (m+f) ≠ H v (m+f))).card :=
      card_biUnion_le
    _ ≤ ∑ _f ∈ F, ((Icc 1 (B+F.sup id)).filter (fun m => H w m ≠ H v m)).card :=
      sum_le_sum (fun f hf => patternShiftedDisagreementLe w v A B (F.sup id) f (Finset.le_sup (f := id) hf))
    _ = _ := by simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
two-sided finite pattern-count error uses only the original wild-source bound. -/
theorem patternTruncationCountBound (w v : ℕ → ℕ) (F : Finset ℕ) (P k : ℕ)
    (hagree : ∀n : ℕ, n ≠ 0 → ¬Wild P k n → w n=v n) (Y : ℝ) :
    |(patternDyadicVoidCount w F Y : ℝ)-(patternDyadicVoidCount v F Y : ℝ)| ≤
      2*(F.card : ℝ)*((⌊2*Y⌋₊+F.sup id : ℕ) : ℝ)*Delta P k := by
  have hcomp := LambertDigits.Resonance.ZeroBlocks.abs_filter_card_sub_le (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊)
    (fun m => ∀f∈F,H w (m+f)=0) (fun m => ∀f∈F,H v (m+f)=0)
    (fun m => ∃f∈F,H w (m+f)≠H v (m+f)) (fun m hm hgood => by
      have heq : ∀f∈F,H w (m+f)=H v (m+f) := by
        intro f hf
        by_contra h
        exact hgood ⟨f,hf,h⟩
      constructor <;> intro h f hf
      · rw [←heq f hf]; exact h f hf
      · rw [heq f hf]; exact h f hf)
  have hc := patternDisagreementCountLe w v F ⌊Y⌋₊ ⌊2*Y⌋₊
  have hcR : (((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter
      (fun m => ∃f∈F,H w (m+f)≠H v (m+f))).card : ℝ) ≤
      (F.card : ℝ)*(((Icc 1 (⌊2*Y⌋₊+F.sup id)).filter
        (fun m => H w m≠H v m)).card : ℝ) := by exact_mod_cast hc
  have hp := H_disagreement_prefix_le w v P k hagree
    (x := ((⌊2*Y⌋₊+F.sup id : ℕ) : ℝ)) (Nat.cast_nonneg _)
  simp only [prefixCount,Nat.floor_natCast] at hp
  change |(patternDyadicVoidCount w F Y : ℝ)-(patternDyadicVoidCount v F Y : ℝ)| ≤ _ at hcomp
  calc
    _ ≤ _ := hcomp
    _ ≤ _ := by
      convert hcR using 1 <;> congr 3 <;> ext n <;> simp
    _ ≤ (F.card : ℝ)*(2*((⌊2*Y⌋₊+F.sup id : ℕ) : ℝ)*Delta P k) :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
normalized original pattern discrepancy is uniformly small for a fixed cut. -/
theorem patternTruncationMeanBound (w v : ℕ → ℕ) (F : Finset ℕ) (P k : ℕ)
    (hagree : ∀n : ℕ, n ≠ 0 → ¬Wild P k n → w n=v n)
    {Y : ℝ} (hY : 1 ≤ Y) (hFY : ((F.sup id : ℕ) : ℝ) ≤ Y) :
    |(patternDyadicVoidCount w F Y : ℝ)/Y-(patternDyadicVoidCount v F Y : ℝ)/Y| ≤
      6*(F.card : ℝ)*Delta P k := by
  have hY0 : 0 < Y := by linarith
  have hsize : ((⌊2*Y⌋₊+F.sup id : ℕ) : ℝ) ≤ 3*Y := by
    rw [Nat.cast_add]
    have hfloor := Nat.floor_le (by positivity : 0 ≤ 2*Y)
    linarith
  have hdelta : 0 ≤ Delta P k := LambertDigits.Binary.badTypeError_nonneg P k
  rw [←sub_div,abs_div,abs_of_pos hY0]
  calc
    _ ≤ (2*(F.card : ℝ)*((⌊2*Y⌋₊+F.sup id : ℕ) : ℝ)*Delta P k)/Y :=
      div_le_div_of_nonneg_right (patternTruncationCountBound w v F P k hagree Y) hY0.le
    _ ≤ (2*(F.card : ℝ)*(3*Y)*Delta P k)/Y := by gcongr
    _ = _ := by field_simp; ring

end LambertDigits.Additive
