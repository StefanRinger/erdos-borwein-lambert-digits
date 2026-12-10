import LambertDigits.Additive.GroupedPatternExterior
import LambertDigits.Additive.GroupedEnumeration

/-! # Exact uniform grouped starts and their original AP position transfer -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), a
finite consecutive starting-position sum has its literal shifted interval. -/
theorem groupedConsecutiveSum (a : ℕ → ℝ) (x₀ K : ℕ) :
    (∑v∈range K,a (x₀+1+v))=∑x∈Ioc x₀ (x₀+K),a x := by
  apply sum_bij (fun v _ => x₀+1+v)
  · intro v hv
    have hv := mem_range.mp hv
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro v hv u hu h
    omega
  · intro x hx
    have hx := mem_Ioc.mp hx
    refine ⟨x-x₀-1,mem_range.mpr (by omega),by omega⟩
  · intro v hv
    rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
true uniform residue average is exactly the original consecutive word test. -/
theorem groupedWordAverageEq (a : ℕ → ℝ) (F : Finset ℕ) (x₀ ell m : ℕ) :
    (∑r : Fin (patternSpan F),groupedWordTest a F x₀ ell r m)/(patternSpan F : ℝ)=
      intervalWordTest a x₀ (x₀+patternSpan F*patternBlocks F x₀ ell) m := by
  let K := patternBlocks F x₀ ell
  have hs : (∑r : Fin (patternSpan F),∑u∈range K,a (m+groupedStart F x₀ r u))=
      ∑x∈Ioc x₀ (x₀+patternSpan F*K),a (m+x) := by
    calc
      _ = ∑r : Fin (patternSpan F),∑u : Fin K,a (m+groupedStart F x₀ r u.val) := by
        apply sum_congr rfl
        intro r hr
        exact (Fin.sum_univ_eq_sum_range (fun u => a (m+groupedStart F x₀ r u)) K).symm
      _ = ∑v : Fin (patternSpan F*K),a (m+(x₀+1+v.val)) :=
        sumGroupedStarts F x₀ K (fun x => a (m+x))
      _ = ∑v∈range (patternSpan F*K),a (m+(x₀+1+v)) :=
        Fin.sum_univ_eq_sum_range (fun v => a (m+(x₀+1+v))) _
      _ = _ := groupedConsecutiveSum (fun x => a (m+x)) x₀ _
  simp only [groupedWordTest,←sum_div,div_div]
  change (∑r : Fin (patternSpan F),∑u∈range K,a (m+groupedStart F x₀ r u))/
    ((K : ℝ)*(patternSpan F : ℝ))=_
  rw [hs]
  simp only [K,intervalWordTest,Nat.add_sub_cancel_left,Nat.cast_mul,mul_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
uniform grouping residue preserves every actual dilation in the original output mean. -/
theorem groupedOutputAverageEq (a : ℕ → ℝ) (F ds : Finset ℕ) (x₀ ell n : ℕ) :
    (∑r : Fin (patternSpan F),groupedOutputMean a F ds x₀ ell r n)/(patternSpan F : ℝ)=
      (∑d∈ds,intervalWordTest a x₀ (x₀+patternSpan F*patternBlocks F x₀ ell)
        (coverIndex d n))/(ds.card : ℝ) := by
  unfold groupedOutputMean
  simp_rw [←sum_div]
  rw [sum_comm]
  calc
    _ = (∑d∈ds,(∑r : Fin (patternSpan F),groupedWordTest a F x₀ ell r (coverIndex d n))/
        (patternSpan F : ℝ))/(ds.card : ℝ) := by simp_rw [←sum_div]; ring
    _ = _ := by simp_rw [groupedWordAverageEq]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual grouped output mean uses the unchanged full AP source measure. -/
def groupedSampleOutputMean (a : ℕ → ℝ) (F ds : Finset ℕ) (x₀ ell : ℕ)
    (N : ℝ) (Q : ℕ) : ℝ :=
  samplesMean N Q (fun n =>
    (∑r : Fin (patternSpan F),groupedOutputMean a F ds x₀ ell r n)/(patternSpan F : ℝ))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original AP grouped output mean is exactly a bounded consecutive-word mean. -/
theorem groupedSampleOutputMeanEq (a : ℕ → ℝ) (F : Finset ℕ)
    (D Q x₀ ell : ℕ) (η Y : ℝ) (hQ : 0 < Q) :
    groupedSampleOutputMean a F (dilations D η) x₀ ell ((D : ℝ)*Y) Q=
      sampleRestrictedWordMean a D Q x₀ (x₀+patternSpan F*patternBlocks F x₀ ell) η Y := by
  unfold groupedSampleOutputMean
  simp_rw [groupedOutputAverageEq]
  unfold sampleRestrictedWordMean
  simp_rw [←sum_point_mass_mul hQ,←mul_div_assoc,mul_sum,←sum_div]
  rw [sum_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
true consecutive grouped-start interval stays inside the original readable word. -/
theorem groupedEndpointLe {F : Finset ℕ} {x₀ ell : ℕ} (hx : x₀ ≤ ell) :
    x₀+patternSpan F*patternBlocks F x₀ ell ≤ ell := by
  have h := Nat.mul_div_le (ell-x₀-F.sup id) (patternSpan F)
  change patternSpan F*patternBlocks F x₀ ell ≤ ell-x₀-F.sup id at h
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual grouped AP mean has the ordinary dyadic position bound, with only the original ell/Y error. -/
theorem groupedSampleOutputUpperDyadic (a : ℕ → ℝ) (ha0 : ∀n,0 ≤ a n)
    (ha1 : ∀n,a n ≤ 1) (F : Finset ℕ) {D Q x₀ ell : ℕ} {η Y : ℝ}
    (hD : 0 < D) (hQ : 0 < Q) (hY : 0 < Y) (hη : 0 < η) (hη1 : η ≤ 1)
    (hx : x₀ ≤ ell) (hblocks : 0 < patternBlocks F x₀ ell) :
    groupedSampleOutputMean a F (dilations D η) x₀ ell ((D : ℝ)*Y) Q ≤
      dyadicMean a Y+4*η+3/Y+
        (4*((Q : ℝ)+D)/((D : ℝ)*Y)+2*(ell : ℝ)/Y) := by
  rw [groupedSampleOutputMeanEq a F D Q x₀ ell η Y hQ]
  have hpositive : x₀ < x₀+patternSpan F*patternBlocks F x₀ ell :=
    Nat.lt_add_of_pos_right (Nat.mul_pos (patternSpanPositive F) hblocks)
  have h := sampleRestrictedWordUpperDyadic a ha0 ha1 hD hQ hY hη hη1 hpositive
  apply h.trans
  have hend : ((x₀+patternSpan F*patternBlocks F x₀ ell : ℕ) : ℝ) ≤ ell := by
    exact_mod_cast groupedEndpointLe (F := F) hx
  gcongr

end LambertDigits.Additive
