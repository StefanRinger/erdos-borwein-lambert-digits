import LambertDigits.Profiles.Adaptive.PoissonDeviation
import LambertDigits.Arithmetic.Model.PoissonAtom
import Mathlib.Data.Finset.Max

/-! # Finite square-root lattice counts for the sharpness construction -/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.Sharpness

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual narrow
neighbourhood of the integer lattice with an arbitrary translated phase.
-/
def nearInteger (phase δ x : ℝ) : Prop :=
  ∃z : ℤ,|x-((z : ℝ)+phase)| ≤ δ

/-- Paper: rem:profile-window-sharpness (Remark F.34), an elementary
square-root comparison retains the true Poisson central radius.
-/
theorem sqrtCentralDifference {x μ R : ℝ} (hx : 0 ≤ x) (hμ : 0<μ)
    (hdev : |x-μ| ≤ R*sqrt μ) : |sqrt x-sqrt μ| ≤ R := by
  have hroot := sqrt_pos.mpr hμ
  have hid : (sqrt x-sqrt μ)*(sqrt x+sqrt μ)=x-μ := by
    nlinarith [sq_sqrt hx,sq_sqrt hμ.le]
  have hprod : |sqrt x-sqrt μ| * (sqrt x+sqrt μ)=|x-μ| := by
    rw [←hid,abs_mul,abs_of_nonneg (by positivity : 0 ≤ sqrt x+sqrt μ)]
  have hmul : |sqrt x-sqrt μ| * sqrt μ ≤ |x-μ| := by
    rw [←hprod]
    exact mul_le_mul_of_nonneg_left (by linarith [sqrt_nonneg x]) (abs_nonneg _)
  exact (mul_le_mul_iff_left₀ hroot).mp (by simpa only [mul_comm] using hmul.trans hdev)

/-- Paper: rem:profile-window-sharpness (Remark F.34), bounded roots in
one narrow lattice band have a genuinely short interval of integral arguments.
-/
theorem rootBandSpan {μ δ center : ℝ} (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    {m n : ℕ} (hm : (m : ℝ) ≤ 2*μ) (hn : (n : ℝ) ≤ 2*μ)
    (hmc : |4*sqrt (m : ℝ)-center| ≤ δ)
    (hnc : |4*sqrt (n : ℝ)-center| ≤ δ) :
    |(n : ℝ)-(m : ℝ)| ≤ 2*δ*sqrt μ := by
  have hmroot : sqrt (m : ℝ) ≤ 2*sqrt μ := by
    apply (sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [sq_sqrt hμ]
  have hnroot : sqrt (n : ℝ) ≤ 2*sqrt μ := by
    apply (sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [sq_sqrt hμ]
  have hgap : |sqrt (n : ℝ)-sqrt (m : ℝ)| ≤ δ/2 := by
    obtain ⟨hmlo,hmhi⟩ := abs_le.mp hmc
    obtain ⟨hnlo,hnhi⟩ := abs_le.mp hnc
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hid : (n : ℝ)-(m : ℝ)=
      (sqrt (n : ℝ)-sqrt (m : ℝ))*(sqrt (n : ℝ)+sqrt (m : ℝ)) := by
    nlinarith [sq_sqrt (Nat.cast_nonneg n),sq_sqrt (Nat.cast_nonneg m)]
  rw [hid,abs_mul,abs_of_nonneg (by positivity : 0 ≤ sqrt (n : ℝ)+sqrt (m : ℝ))]
  calc
    _ ≤ (δ/2)*(4*sqrt μ) :=
      mul_le_mul hgap (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Paper: rem:profile-window-sharpness (Remark F.34), an actual finite
natural set of real span A contains at most A+1 points.
-/
theorem natCardLeOfSpan (S : Finset ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hspan : ∀m∈S,∀n∈S,|(n : ℝ)-(m : ℝ)| ≤ A) : (S.card : ℝ) ≤ A+1 := by
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    let n := S.max' hS
    have hm := min'_mem S hS
    have hn := max'_mem S hS
    have hmn : m ≤ n := min'_le S n hn
    have hsub : S⊆Icc m n := fun x hx=>mem_Icc.mpr ⟨min'_le S x hx,le_max' S x hx⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hcNat : S.card+m ≤ n+1 := by omega
    have hcReal : (S.card : ℝ)+(m : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hcNat
    have hs := (abs_le.mp (hspan m hm n hn)).2
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hS,card_empty,Nat.cast_zero]
    linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34), one genuine
square-root band contains at most 2δ√μ+1 Poisson indices.
-/
theorem rootBandCard (S : Finset ℕ) {μ δ center : ℝ} (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (hbound : ∀n∈S,(n : ℝ) ≤ 2*μ)
    (hnear : ∀n∈S,|4*sqrt (n : ℝ)-center| ≤ δ) :
    (S.card : ℝ) ≤ 2*δ*sqrt μ+1 :=
  natCardLeOfSpan S (by positivity) (fun m hm n hn=>
    rootBandSpan hμ hδ (hbound m hm) (hbound n hn) (hnear m hm) (hnear n hn))

/-- Paper: rem:profile-window-sharpness (Remark F.34), the finite
integer labels that can meet the central root window for any phase.
-/
def centralLabels (μ phase : ℝ) (R : ℕ) : Finset ℤ :=
  Icc (⌊4*sqrt μ-phase⌋-(4*(R : ℤ)+2))
    (⌊4*sqrt μ-phase⌋+(4*(R : ℤ)+2))

/-- Paper: rem:profile-window-sharpness (Remark F.34), phase translation
does not alter the exact cardinality of the integer label enclosure.
-/
theorem centralLabelsCard (μ phase : ℝ) (R : ℕ) :
    (centralLabels μ phase R).card=8*R+5 := by
  simp only [centralLabels,Int.card_Icc]
  omega

/-- Paper: rem:profile-window-sharpness (Remark F.34), every actual
central root near a translated lattice point uses one of the bounded labels.
-/
theorem rootNearLabelMem {μ δ phase : ℝ} {R n : ℕ} (hμ : 0<μ) (hδ : δ ≤ 1)
    (hdev : |(n : ℝ)-μ| ≤ (R : ℝ)*sqrt μ) {z : ℤ}
    (hnear : |4*sqrt (n : ℝ)-((z : ℝ)+phase)| ≤ δ) :
    z∈centralLabels μ phase R := by
  have hroot := sqrtCentralDifference (Nat.cast_nonneg n) hμ hdev
  obtain ⟨hlo,hhi⟩ := abs_le.mp hroot
  obtain ⟨hzlo,hzhi⟩ := abs_le.mp hnear
  have hfloorLo := Int.floor_le (4*sqrt μ-phase)
  have hfloorHi := Int.lt_floor_add_one (4*sqrt μ-phase)
  have hleft : ((⌊4*sqrt μ-phase⌋-(4*(R : ℤ)+2) : ℤ) : ℝ) ≤ z := by
    push_cast
    linarith
  have hright : (z : ℝ) ≤ ((⌊4*sqrt μ-phase⌋+(4*(R : ℤ)+2) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact mem_Icc.mpr ⟨by exact_mod_cast hleft,by exact_mod_cast hright⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34), the real
central lattice event has an explicit phase-uniform finite cardinality.
-/
theorem centralNearIntegerCard (S : Finset ℕ) {μ δ phase : ℝ} {R : ℕ}
    (hμ : 0<μ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdev : ∀n∈S,|(n : ℝ)-μ| ≤ (R : ℝ)*sqrt μ)
    (hbound : ∀n∈S,(n : ℝ) ≤ 2*μ)
    (hnear : ∀n∈S,nearInteger phase δ (4*sqrt (n : ℝ))) :
    (S.card : ℝ) ≤ (8*(R : ℝ)+5)*(2*δ*sqrt μ+1) := by
  let T (z : ℤ) : Finset ℕ := S.filter (fun n=>|4*sqrt (n : ℝ)-((z : ℝ)+phase)| ≤ δ)
  have hsub : S⊆(centralLabels μ phase R).biUnion T := by
    intro n hn
    obtain ⟨z,hz⟩ := hnear n hn
    exact mem_biUnion.mpr ⟨z,rootNearLabelMem hμ hδ1 (hdev n hn) hz,
      mem_filter.mpr ⟨hn,hz⟩⟩
  have hcard : S.card ≤ ∑z∈centralLabels μ phase R,(T z).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hcardR : (S.card : ℝ) ≤ ∑z∈centralLabels μ phase R,((T z).card : ℝ) := by
    exact_mod_cast hcard
  apply hcardR.trans
  calc
    _ ≤ ∑_z∈centralLabels μ phase R,(2*δ*sqrt μ+1) := by
      apply sum_le_sum
      intro z hz
      exact rootBandCard (T z) hμ.le hδ0
        (fun n hn=>hbound n (mem_filter.mp hn).1) (fun _ hn=>(mem_filter.mp hn).2)
    _ = _ := by simp [centralLabelsCard]; ring

end LambertDigits.Profiles.Adaptive.Sharpness
