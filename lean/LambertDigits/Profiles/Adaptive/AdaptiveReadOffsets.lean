import LambertDigits.Profiles.Adaptive.AdaptiveReadSource
import LambertDigits.Profiles.Adaptive.PositiveSourceTransfer

/-! # Exact adaptive read offsets on the actual source

Profile-independent ceiling and offset identities from the framework.
-/
noncomputable section
open Filter Finset Real
open scoped Classical BigOperators Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages PositiveSource LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual natural ceiling convention.
-/
def readCeilingIndex (d n : ℕ) : ℕ := ⌈(n : ℝ) / d⌉₊

/-- Paper: prop:positive (Proposition F.32), the exact ceiling-offset identity at the original arithmetic source.
-/
theorem readCeilingBounds {d : ℕ} (hd : 0 < d) (s : ℕ) :
    s ≤ d*readCeilingIndex d s ∧ d*readCeilingIndex d s < s+d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : (s : ℝ)/(d : ℝ) ≤ (readCeilingIndex d s : ℝ) :=
    Nat.le_ceil ((s : ℝ)/(d : ℝ))
  have hhi : (readCeilingIndex d s : ℝ) < (s : ℝ)/(d : ℝ)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlo' := (div_le_iff₀ hdR).mp hlo
  have hhi' := mul_lt_mul_of_pos_right hhi hdR
  have he : ((s : ℝ)/(d : ℝ)+1)*(d : ℝ) = (s : ℝ)+d := by
    rw [add_mul, div_mul_cancel₀ _ hdR.ne', one_mul]
  rw [he] at hhi'
  constructor
  · have h : (s : ℝ) ≤ (d : ℝ)*(readCeilingIndex d s : ℝ) := by
      simpa only [mul_comm] using hlo'
    exact_mod_cast h
  · have h : (d : ℝ)*(readCeilingIndex d s : ℝ) < (s : ℝ)+d := by
      simpa only [mul_comm] using hhi'
    exact_mod_cast h

/-- Paper: prop:positive (Proposition F.32), the actual candidate offset.
-/
def readSite (d s j : ℕ) : ℕ := d*(readCeilingIndex d s+j)
/-- Paper: prop:positive (Proposition F.32), the actual candidate offset.
-/
def readOffset (d s j : ℕ) : ℕ := readSite d s j-s

/-- Paper: prop:positive (Proposition F.32), the exact ceiling-offset identity at the original arithmetic source.
-/
theorem readSiteCovers {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    s ≤ readSite d s j := by
  have h := (readCeilingBounds hd s).1
  unfold readSite
  rw [Nat.mul_add]
  omega

/-- Paper: prop:positive (Proposition F.32), the exact ceiling-offset identity at the original arithmetic source.
-/
theorem readOffsetAdd {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    s+readOffset d s j = readSite d s j := by
  have h := readSiteCovers hd s j
  unfold readOffset
  omega

/-- Paper: prop:positive (Proposition F.32), the exact ceiling-offset identity at the original arithmetic source.
-/
theorem readOffsetLt {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    readOffset d s j < d*(j+1) := by
  have h := readCeilingBounds hd s
  unfold readOffset readSite
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- Paper: prop:positive (Proposition F.32), the exact ceiling-offset identity at the original arithmetic source.
-/
theorem readOffsetStep {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    readOffset d s j = readOffset d s 0+d*j := by
  have h := (readCeilingBounds hd s).1
  unfold readOffset readSite
  simp only [Nat.add_zero,Nat.mul_add]
  omega

/-- Paper: prop:positive (Proposition F.32), the exact ceiling-offset identity at the original arithmetic source.
-/
theorem readOffsetModEq {d n s : ℕ} (hd : 0 < d) (hns : Nat.ModEq d n s)
    (j : ℕ) : readOffset d n j = readOffset d s j := by
  have hn : Nat.ModEq d (n+readOffset d n 0) 0 := by
    rw [readOffsetAdd hd]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hs : Nat.ModEq d (s+readOffset d s 0) 0 := by
    rw [readOffsetAdd hd]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have ht := hns.add_left_cancel (hn.trans hs.symm)
  have htn : readOffset d n 0 < d := by
    simpa only [Nat.zero_add,Nat.mul_one] using readOffsetLt hd n 0
  have hts : readOffset d s 0 < d := by
    simpa only [Nat.zero_add,Nat.mul_one] using readOffsetLt hd s 0
  have he := ht.eq_of_lt_of_lt htn hts
  rw [readOffsetStep hd n j,readOffsetStep hd s j,he]

/-- Paper: prop:positive (Proposition F.32), the exact ceiling-offset identity at the original arithmetic source.
-/
theorem readOffsetSourceIdentity {D d n s : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hns : Nat.ModEq (frameworkModulus D) n s) (j : ℕ) :
    n+readOffset d s j = d*(readCeilingIndex d n+j) := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)) _
  rw [← readOffsetModEq hd (hns.of_dvd hdQ) j]
  exact readOffsetAdd hd n j

/-- Paper: prop:positive (Proposition F.32), both ceiling conventions name exactly the same integer.
-/
theorem readNumberNatCast (d j n : ℕ) :
    readNumber d j (n : ℤ) = readCeilingIndex d n + j := by
  have he : readCeilingPosition d j (n : ℤ) = ((readCeilingIndex d n + j : ℕ) : ℤ) := by
    simp only [readCeilingPosition, readCeilingIndex, Int.cast_natCast, Nat.cast_add]
    rw [Int.natCast_ceil_eq_ceil (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d))]
  rw [readNumber, he, Int.natAbs_natCast]

/-- Paper: prop:positive (Proposition F.32), every mixture point belongs to its actual natural residue class.
-/
theorem readPointOriginal {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    an.2.toNat ∈ residueClassesSample (sampleScale s Y) (frameworkModulus (dilation s Y)) an.1 ∧
      (an.2.toNat : ℤ) = an.2 := by
  have hN0 : 0 ≤ sampleScale s Y := by
    have hQ : (0 : ℝ) ≤ frameworkModulus (dilation s Y) := Nat.cast_nonneg _
    linarith
  change an ∈ (univ : Finset (Fin (frameworkModulus (dilation s Y)))).sigma
    (fun a => progressionSet (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val) at han
  have hint := (mem_sigma.mp han).2
  rw [← residue_classes_sample_int_image hN0 (framework_modulus_pos _) an.1] at hint
  obtain ⟨n, hn, hcast⟩ := mem_image.mp hint
  have hnat : an.2.toNat = n := by rw [← hcast, Int.toNat_natCast]
  constructor
  · rwa [hnat]
  · rw [hnat]
    exact hcast

/-- Paper: prop:positive (Proposition F.32), the residue is retained in the actual ceiling read.
-/
theorem readPointModEq {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    Nat.ModEq (frameworkModulus (dilation s Y)) an.2.toNat an.1.val := by
  have hmod := (mem_filter.mp (readPointOriginal hN han).1).2
  change an.2.toNat % frameworkModulus (dilation s Y) = an.1.val % frameworkModulus (dilation s Y)
  rwa [Nat.mod_eq_of_lt an.1.isLt]

/-- Paper: prop:positive (Proposition F.32), the actual adaptive offset belongs to the complete joint model field.
-/
def readOffsetCoordinate {s : ℕ → ℝ} {Y : ℝ} {B d j : ℕ}
    (a : ℕ) (hd : 0 < d) (hdD : d ≤ dilation s Y) (hj : j ≤ extendedLength B Y) :
    Offset (offsets B s Y) :=
  ⟨readOffset d a j, by
    apply mem_range.mpr
    have h := readOffsetLt hd a j
    have hbound := Nat.mul_le_mul hdD (Nat.add_le_add_right hj 1)
    exact Nat.lt_succ_of_lt (h.trans_le hbound)⟩

/-- Paper: prop:positive (Proposition F.32), the actual read counter is exactly the corresponding coordinate of the jointly coupled vector.
-/
theorem readCounterEqModel {s : ℕ → ℝ} {Y : ℝ} {B d j : ℕ}
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hd : 0 < d) (hdD : d ≤ dilation s Y) (hj : j ≤ extendedLength B Y)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    readCounter s Y d j an.2 = count (offsets B s Y) (primeWindow s Y) an.2.toNat
      (readOffsetCoordinate an.1.val hd hdD hj) := by
  have hsite := readOffsetSourceIdentity hd hdD (readPointModEq hN han) j
  have hn := readNumberNatCast d j an.2.toNat
  rw [(readPointOriginal hN han).2] at hn
  unfold readCounter
  rw [hn, ← hsite]
  rfl

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readOffsetSourceIdentity
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readCounterEqModel
