import LambertDigits.Rates.Pisot.WordPrefix
import LambertDigits.Rates.Pisot.CutoffTail

/-! # The actual Parry cutoff law controls every individual natural word -/
noncomputable section
open Filter Real Finset Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy
open LambertDigits.Rates.Parry
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {β x : ℝ}

/-- Invalid natural words have both actual and reference mass zero. -/
theorem invalid_greedy_word_zero (hβ : 0≤β) (hx : x∈Ico (0:ℝ) 1)
    {r : ℕ} (w : Fin r→ℕ) (hw : ¬∀j,w j<⌊β⌋₊+1) {Y : ℝ} (hY : 1≤Y) :
    wordFrequency (greedyDigit β x) r Y w=0 ∧
      (parryMeasure β).real (greedyCylinder β r w)=0 := by
  have hcy : greedyCylinder β r w=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    apply hw
    intro j
    have he := congrFun hz.2 j
    rw [←he]
    exact Nat.lt_succ_of_le (greedyDigit_le_floor hβ ⟨hz.1.1,hz.1.2.le⟩ _)
  refine ⟨?_,by rw [hcy]; simp⟩
  rw [wordFrequency_eq_sample _ _ hY]
  unfold LambertDigits.Averages.Sample.law
  apply Finset.sum_eq_zero
  intro n hn
  exfalso
  apply hw
  intro j
  have hj := congrFun (Finset.mem_filter.mp hn).2 j
  rw [←hj]
  exact Nat.lt_succ_of_le (greedyDigit_le_floor hβ ⟨hx.1,hx.2.le⟩ _)

/-- A single genuine cutoff-TV bound controls all individual words,
without a restriction on their length relative to the sample. -/
theorem all_greedy_words_of_cutoff_tv (hβ : IsPisot β) (hx : x∈Ico (0:ℝ) 1)
    {K ν Y ε : ℝ} (hK : 1≤K*log β) (hν : exp 1≤ν) (hY : 1≤Y)
    (hε : 0≤ε)
    (hTV : finiteTV (dyadicGreedyLaw β x (pisotWordCutoff K ν) Y hY).mass
      (parryWordLaw hβ (pisotWordCutoff K ν)).mass≤ε) :
    ∀r:ℕ,∀w:Fin r→ℕ,
      |wordFrequency (greedyDigit β x) r Y w-
        (parryMeasure β).real (greedyCylinder β r w)|≤
      ε+(parryWeightSum β).toReal*pisotWordRate ν := by
  have hn1 : 1≤ν := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hν
  have htail := pisotWordCutoff_reference_tail (Cmass:=(parryWeightSum β).toReal)
    hβ.1 hK hν ENNReal.toReal_nonneg
  intro r w
  by_cases hw : ∀j,w j<⌊β⌋₊+1
  · let wf : FiniteGreedyWord β r := fun j=>⟨w j,hw j⟩
    have hp : (dyadicGreedyLaw β x r Y hY).mass wf = wordFrequency (greedyDigit β x) r Y w :=
      dyadicGreedyLaw_mass (by linarith [hβ.1]) hx r Y hY wf
    have hq : (parryWordLaw hβ r).mass wf=(parryMeasure β).real (greedyCylinder β r w) :=
      parryWordLaw_mass hβ r wf
    rw [←hp,←hq]
    by_cases hr : r≤pisotWordCutoff K ν
    · have hsmall := (abs_atom_le_finiteTV (dyadicGreedyLaw β x r Y hY) (parryWordLaw hβ r) wf).trans
        ((greedy_prefix_tv_le hβ hr Y hY).trans hTV)
      exact hsmall.trans (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (pisotWordRate_nonneg hn1)))
    · have hlong := long_word_discrepancy_le_prefix_tv (x:=x) hβ (Nat.le_of_lt (lt_of_not_ge hr)) Y hY wf
      exact hlong.trans (add_le_add hTV htail)
  · have hh := invalid_greedy_word_zero (by linarith [hβ.1]) hx w hw hY
    rw [hh.1,hh.2,sub_self,abs_zero]
    exact add_nonneg hε (mul_nonneg ENNReal.toReal_nonneg (pisotWordRate_nonneg hn1))

/-- The genuine Parry cylinder is always a reference mass in `[0,1]`. -/
theorem parry_word_reference_bounds (hβ : IsPisot β) (r : ℕ) (w : Fin r→ℕ) :
    0≤(parryMeasure β).real (greedyCylinder β r w) ∧
      (parryMeasure β).real (greedyCylinder β r w)≤1 := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.all_greedy_words_of_cutoff_tv
