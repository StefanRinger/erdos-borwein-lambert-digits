import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.Source
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.Gain

/-!
# The actual reading positions, remainder values, and model names

The remainder contains exactly one value for each position actually read.
Its representation as a full offset vector sets every other coordinate
to zero and stores no information there. The model names are the canonical
digits of the affine, truncated rows written out in the paper.
-/

noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology

namespace LambertDigits.Examples.Poisson
open LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.ExampleParameters

set_option backward.isDefEq.respectTransparency false

/-- Exactly the union of the actual row positions j=1,...,ell+H0. -/
def omegaReadOffsets (Y : ℝ) (s : ℕ) : Finset ℕ :=
  (dilations (D Y)).biUnion fun d =>
    (Ioc 0 (ell Y + H0 Y)).image (candidatesOffset d s)

theorem dilation_pos {D : ℕ} (d : ↥(dilations D)) : 0 < d.val := by
  have hd := (mem_Ioc.mp d.property).1
  omega

theorem dilation_le {D : ℕ} (d : ↥(dilations D)) : d.val ≤ D :=
  (mem_Ioc.mp d.property).2

/-- Total index; the fallback does not occur at a read position. -/
def omegaReadIndex (Y : ℝ) (s : ℕ) (d : ↥(dilations (D Y))) (j : ℕ) :
    Fin (offsetCount Y) :=
  candidatesOffsetFin (Nat.zero_lt_succ _) s (d,j)

theorem omega_read_index_value {Y : ℝ} (s : ℕ) (d : ↥(dilations (D Y)))
    {j : ℕ} (hj : j ≤ ell Y + H0 Y) :
    (omegaReadIndex Y s d j).val = candidatesOffset d.val s j := by
  have hlt : candidatesOffset d.val s j < offsetCount Y := by
    have h₁ := candidates_offset_lt (dilation_pos d) s j
    have h₂ : d.val * (j+1) ≤ D Y * (ell Y + H0 Y + 1) :=
      Nat.mul_le_mul (dilation_le d) (Nat.add_le_add_right hj 1)
    unfold offsetCount
    omega
  simp only [omegaReadIndex, candidatesOffsetFin, dif_pos hlt]

theorem omega_read_offsets_contains {Y : ℝ} (s : ℕ)
    (d : ↥(dilations (D Y))) {j : ℕ} (hj : j ∈ Ioc 0 (ell Y + H0 Y)) :
    candidatesOffset d.val s j ∈ omegaReadOffsets Y s := by
  exact mem_biUnion.mpr ⟨d.val, d.property, mem_image.mpr ⟨j,hj,rfl⟩⟩

/-- The exact read set is contained in the proven thin divisibility mask. -/
theorem omega_read_offsets_subset (Y : ℝ) (s : ℕ) :
    omegaReadOffsets Y s ⊆ readMask (D Y) (offsetField Y) s := by
  intro t ht
  obtain ⟨d,hd,ht⟩ := mem_biUnion.mp ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  have hdD := (mem_Ioc.mp hd).2
  have hjL := (mem_Ioc.mp hj).2
  apply mem_filter.mpr
  constructor
  · apply mem_range.mpr
    have h₁ := candidates_offset_lt hd0 s j
    have h₂ := Nat.mul_le_mul hdD (Nat.add_le_add_right hjL 1)
    change candidatesOffset d s j < D Y * (ell Y + H0 Y + 1) + 1
    omega
  · refine ⟨d,hd,?_⟩
    rw [candidates_offset_add hd0]
    exact dvd_mul_right _ _

/-- Each shared read offset is one coordinate; unread coordinates are constants. -/
def omegaRemainderVector (Y : ℝ) (s n : ℕ) : omegaModel Y :=
  fun i => if i.val ∈ omegaReadOffsets Y s
    then remainderCount (D Y) (primeWindowSet Y) (n+i.val) else 0

/-- Only null-mass source points are replaced by zero in this finite record. -/
def omegaRemainderSource (Y : ℝ) (s : Fin (frameworkModulus (D Y))) (q : ℕ) : ℕ :=
  if omegaSource Y s q ∈ residueClassesSample (N Y) (frameworkModulus (D Y)) s
    then omegaSource Y s q else 0

def omegaW (Y : ℝ) (s : Fin (frameworkModulus (D Y))) (q : ℕ) : ℕ :=
  (omegaModelCode Y).code (omegaRemainderVector Y s.val (omegaRemainderSource Y s q))

/-- A finite alphabet containing the actual record at every coded source point,
including the zero-mass totalization points. -/
def omegaRestAlphabet (Y : ℝ) : Finset ℕ :=
  Finset.univ.biUnion fun s : Fin (frameworkModulus (D Y)) =>
    (insert 0 (residueClassesSample (N Y) (frameworkModulus (D Y)) s)).image
      (fun n => (omegaModelCode Y).code (omegaRemainderVector Y s.val n))

theorem omegaW_mem (Y : ℝ) (s : Fin (frameworkModulus (D Y))) (q : ℕ) :
    omegaW Y s q ∈ omegaRestAlphabet Y := by
  apply mem_biUnion.mpr
  refine ⟨s,mem_univ _,mem_image.mpr ⟨omegaRemainderSource Y s q,?_,rfl⟩⟩
  unfold omegaRemainderSource
  split_ifs with h
  · exact mem_insert_of_mem h
  · exact mem_insert_self _ _

/-- The residue class fixes every small-prime correction in every row. -/
def omegaGamma (Y : ℝ) (s : ℕ) (d : ↥(dilations (D Y))) (j : ℕ) : ℕ :=
  smallCount (D Y) (Roughness.ceilIndex d.val s+j)

/-- After fixing w, all omitted and small primes form a deterministic translation. -/
def omegaTranslation (Y : ℝ) (s : Fin (frameworkModulus (D Y))) (w : ℕ)
    (d : ↥(dilations (D Y))) : ℝ :=
  ∑ j ∈ Ioc 0 (ell Y + H0 Y), binaryWeight j *
    (((omegaModelCode Y).decode w (omegaReadIndex Y s.val d j) : ℝ) +
      omegaGamma Y s.val d j)

/-- The exact model-name function used in the Poisson atom bound. -/
def omegaModelName (Y : ℝ) (_θ : PUnit.{1}) (s : Fin (frameworkModulus (D Y)))
    (w z : ℕ) : ↥(dilations (D Y)) → Fin (ell Y) → ℕ :=
  fun d => modelDigitsName 2 (ell Y)
    (omegaTranslation Y s w d +
      ∑ i, Poisson.readMatrix Y s d i * ((omegaModelCode Y).decode z i : ℝ))

/-- The coarse record has a separate lossless countable code. -/
def omegaRecordCode (Y : ℝ) : SourcesCode (Fin (offsetCount Y) → Option ℕ) :=
  natSourcesCode (Fin (offsetCount Y) → Option ℕ)

def omegaEta (Y : ℝ) (s : Fin (frameworkModulus (D Y))) (_w z : ℕ) : ℕ :=
  (omegaRecordCode Y).code (Poisson.record Y s ((omegaModelCode Y).decode z))

def omegaGain (Y : ℝ) (_s : Fin (frameworkModulus (D Y))) (_w e : ℕ) : ℝ :=
  Poisson.recordGain Y ((omegaRecordCode Y).decode e)

/-- The sieve count is literally the count used by the omega structure lemma. -/
theorem omega_actual_count_eq_window {Y : ℝ} (n : ℕ) (i : Fin (offsetCount Y))
    (hni : n + i.val ≠ 0) :
    omegaActualCount Y n i = windowCount (primeWindowSet Y) (n+i.val) := by
  unfold omegaActualCount windowCount
  congr 1
  ext p
  simp only [mem_filter, mem_inter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hdvd⟩
    exact ⟨⟨(mem_filter.mp hp).2.1,hdvd,hni⟩,hp⟩
  · rintro ⟨⟨_,hdvd,_⟩,hp⟩
    exact ⟨hp,hdvd⟩

/-- Exact coefficient decomposition at every actual read position. -/
theorem omega_structure {Y : ℝ} {n : ℕ} (s : Fin (frameworkModulus (D Y)))
    (hns : Nat.ModEq (frameworkModulus (D Y)) n s.val)
    (hP : ∀ p ∈ primeWindowSet Y, D Y < p)
    (d : ↥(dilations (D Y))) {j : ℕ} (hj : j ∈ Ioc 0 (ell Y + H0 Y)) :
    ArithmeticFunction.cardDistinctFactors (Roughness.ceilIndex d.val n+j) =
      omegaActualCount Y n (omegaReadIndex Y s.val d j) +
        omegaRemainderVector Y s.val n (omegaReadIndex Y s.val d j) + omegaGamma Y s.val d j := by
  have hd := dilation_pos d
  have hdD := dilation_le d
  have hj0 := (mem_Ioc.mp hj).1
  have hm : 0 < Roughness.ceilIndex d.val n+j := by omega
  have hm' : 0 < Roughness.ceilIndex d.val s.val+j := by omega
  have hoff := candidates_offset_source_identity hd hdD hns j
  have hsmall : smallCount (D Y) (Roughness.ceilIndex d.val n+j) =
      omegaGamma Y s.val d j := by
    apply small_count_constant_framework_modulus hd hdD hm hm'
    have hs : s.val + candidatesOffset d.val s.val j =
        d.val * (Roughness.ceilIndex d.val s.val+j) := candidates_offset_add hd s.val j
    rw [← hoff, ← hs]
    exact hns.add_right _
  have hval := omega_read_index_value s.val d (mem_Ioc.mp hj).2
  have hni : n + (omegaReadIndex Y s.val d j).val ≠ 0 := by
    rw [hval, hoff]
    exact Nat.ne_of_gt (Nat.mul_pos hd hm)
  rw [omega_actual_count_eq_window n _ hni]
  simp only [omegaRemainderVector, hval, omega_read_offsets_contains s.val d hj, if_true]
  rw [hoff]
  rw [← hsmall]
  exact structure_omega (primeWindowSet Y) hd hdD hm hP

/-- Range and one-based position sums agree exactly. -/
theorem sum_Ioc_zero_eq_sum_range_succ {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (L : ℕ) :
    (∑ j ∈ Ioc 0 L, f j) = ∑ j ∈ range L, f (j+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- The affine model sum at the true counts and true remainder equals the
literal truncated omega row, before taking any digits or entropies. -/
theorem omega_model_sum_at_arithmetic {Y : ℝ} {n : ℕ}
    (s : Fin (frameworkModulus (D Y)))
    (hns : Nat.ModEq (frameworkModulus (D Y)) n s.val)
    (hP : ∀ p ∈ primeWindowSet Y, D Y < p)
    (d : ↥(dilations (D Y))) :
    omegaTranslation Y s ((omegaModelCode Y).code (omegaRemainderVector Y s.val n)) d +
      (∑ i, Poisson.readMatrix Y s d i * (omegaActualCount Y n i : ℝ)) =
        omegaTruncated (Roughness.ceilIndex d.val n) (ell Y+H0 Y) := by
  have hmat := Poisson.read_coeff_sum (D := D Y) (L := ell Y+H0 Y)
    (C := offsetCount Y) (s := s.val) (Nat.zero_lt_succ _)
    (by unfold offsetCount; omega) d (omegaActualCount Y n)
  change omegaTranslation Y s ((omegaModelCode Y).code (omegaRemainderVector Y s.val n)) d +
      (∑ i, Poisson.readCoeff (D Y) (ell Y+H0 Y) (offsetCount Y) s.val d i *
        (omegaActualCount Y n i : ℝ)) = _
  rw [hmat]
  unfold omegaTranslation
  rw [(omegaModelCode Y).leftInverse]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Ioc 0 (ell Y+H0 Y),
        (ArithmeticFunction.cardDistinctFactors (Roughness.ceilIndex d.val n+j) : ℝ) /
          (2:ℝ)^j := by
      apply sum_congr rfl
      intro j hj
      have h := omega_structure s hns hP d hj
      have hr := congrArg (fun z : ℕ => (z:ℝ)) h
      push_cast at hr
      change binaryWeight j *
          ((omegaRemainderVector Y s.val n (omegaReadIndex Y s.val d j):ℝ) +
            omegaGamma Y s.val d j) +
        binaryWeight j * (omegaActualCount Y n (omegaReadIndex Y s.val d j):ℝ) = _
      rw [hr]
      unfold binaryWeight
      ring
    _ = _ := by
      rw [sum_Ioc_zero_eq_sum_range_succ]
      rfl

/-- All model rows are the same truncated arithmetic words. -/
theorem omega_model_name_at_arithmetic {Y : ℝ} {n : ℕ}
    (s : Fin (frameworkModulus (D Y)))
    (hns : Nat.ModEq (frameworkModulus (D Y)) n s.val)
    (hP : ∀ p ∈ primeWindowSet Y, D Y < p) (θ : PUnit.{1}) :
    omegaModelName Y θ s
      ((omegaModelCode Y).code (omegaRemainderVector Y s.val n))
      ((omegaModelCode Y).code (omegaActualCount Y n)) =
      fun d => modelDigitsName 2 (ell Y)
        (omegaTruncated (Roughness.ceilIndex d.val n) (ell Y+H0 Y)) := by
  funext d
  unfold omegaModelName
  rw [(omegaModelCode Y).leftInverse, omega_model_sum_at_arithmetic s hns hP d]

/-- On every actual source point the coded W and Z give these same words. -/
theorem omega_model_name_at_source {Y : ℝ} (s : Fin (frameworkModulus (D Y))) (q : ℕ)
    (hn : omegaSource Y s q ∈ residueClassesSample (N Y) (frameworkModulus (D Y)) s)
    (hP : ∀ p ∈ primeWindowSet Y, D Y < p) (θ : PUnit.{1}) :
    omegaModelName Y θ s (omegaW Y s q) (omegaZ Y s q) =
      fun d => modelDigitsName 2 (ell Y)
        (omegaTruncated (Roughness.ceilIndex d.val (omegaSource Y s q)) (ell Y+H0 Y)) := by
  have hns : Nat.ModEq (frameworkModulus (D Y)) (omegaSource Y s q) s.val := by
    have h := (mem_filter.mp hn).2
    change omegaSource Y s q % frameworkModulus (D Y) = s.val % frameworkModulus (D Y)
    rwa [Nat.mod_eq_of_lt s.isLt]
  unfold omegaW omegaRemainderSource omegaZ
  rw [if_pos hn]
  exact omega_model_name_at_arithmetic s hns hP θ

/-- The same identity holds everywhere with nonzero mass in the actual
common source, which is precisely what the entropy transport requires. -/
theorem omega_model_name_at_mass_eventually :
    ∀ᶠ Y : ℝ in atTop, ∀ s q, omegaMass Y s q ≠ 0 → ∀ θ,
      omegaModelName Y θ s (omegaW Y s q) (omegaZ Y s q) =
        fun d => modelDigitsName 2 (ell Y)
          (omegaTruncated (Roughness.ceilIndex d.val (omegaSource Y s q)) (ell Y+H0 Y)) := by
  filter_upwards [omega_coupling_eventually,prime_window_larger_d] with Y hC hP
  intro s q hq θ
  exact omega_model_name_at_source s q (omega_source_mem_of_mass (hC s) hq) hP θ

#print axioms omega_read_offsets_subset
#print axioms omegaW_mem
#print axioms omega_structure
#print axioms omega_model_sum_at_arithmetic
#print axioms omega_model_name_at_mass_eventually

end LambertDigits.Examples.Poisson
