import LambertDigits.Pisot.Transfer.ActiveRemainderBudget

/-!
# Integer bilateral read fields for the entropy frame

Only the labels are shifted by a multiple of Q. The source, arithmetic
arguments, and all divisibility conditions remain the same. The existing
thin remainder-entropy bound therefore applies.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

def readLabelShift (D : ℕ) (T : Finset ℤ) : ℕ :=
  LambertDigits.Foundations.Entropy.frameworkModulus D * T.sup Int.natAbs

def natReadLabel (D : ℕ) (T : Finset ℤ) (t : ℤ) : ℕ :=
  ((readLabelShift D T : ℤ) + t).toNat

def natReadField (D : ℕ) (T : Finset ℤ) : Finset ℕ := T.image (natReadLabel D T)

theorem nat_read_label_int_cast (D : ℕ) (T : Finset ℤ) {t : ℤ} (ht : t ∈ T) :
    (natReadLabel D T t : ℤ) = (readLabelShift D T : ℤ) + t := by
  have hbound : t.natAbs ≤ readLabelShift D T :=
    (le_sup ht).trans (Nat.le_mul_of_pos_left _ (LambertDigits.Foundations.Entropy.framework_modulus_pos D))
  have hbound' : (t.natAbs : ℤ) ≤ readLabelShift D T := by exact_mod_cast hbound
  have hneg : -(t.natAbs : ℤ) ≤ t := by
    simpa only [Int.natCast_natAbs] using neg_abs_le t
  exact Int.toNat_of_nonneg (by omega)

theorem nat_read_label_unshift (D : ℕ) (T : Finset ℤ) {t : ℤ} (ht : t ∈ T) :
    (natReadLabel D T t : ℤ) - readLabelShift D T = t := by
  rw [nat_read_label_int_cast D T ht]
  omega

theorem nat_read_label_inj_on (D : ℕ) (T : Finset ℤ) :
    Set.InjOn (natReadLabel D T) T := by
  intro t ht u hu heq
  have hh := congrArg (fun n : ℕ => (n : ℤ)) heq
  rw [nat_read_label_int_cast D T ht, nat_read_label_int_cast D T hu] at hh
  omega

theorem nat_read_field_card (D : ℕ) (T : Finset ℤ) : (natReadField D T).card = T.card := by
  exact Finset.card_image_iff.mpr (nat_read_label_inj_on D T)

theorem nat_read_label_divisibility (D : ℕ) (T : Finset ℤ) {t : ℤ} (ht : t ∈ T)
    {d : ℕ} (hd : d ∈ LambertDigits.Foundations.Entropy.dilations D) (s : ℕ) :
    d ∣ s + natReadLabel D T t ↔ (d : ℤ) ∣ (s : ℤ) + t := by
  have hdQ : d ∣ LambertDigits.Foundations.Entropy.frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus
      (mem_Icc.mpr ⟨LambertDigits.Foundations.Entropy.dilatation_pos hd, LambertDigits.Foundations.Entropy.dilatation_le hd⟩)) _
  have hdB : (d : ℤ) ∣ (readLabelShift D T : ℤ) := by
    exact_mod_cast dvd_mul_of_dvd_left hdQ (T.sup Int.natAbs)
  rw [← Int.natCast_dvd_natCast, Nat.cast_add, nat_read_label_int_cast D T ht]
  constructor
  · intro h
    have hh := dvd_sub h hdB
    have he : (s : ℤ) + ((readLabelShift D T : ℤ) + t) -
        (readLabelShift D T : ℤ) = (s : ℤ) + t := by ring
    rwa [he] at hh
  · intro h
    have hh := dvd_add h hdB
    have he : (s : ℤ) + t + (readLabelShift D T : ℤ) =
        (s : ℤ) + ((readLabelShift D T : ℤ) + t) := by ring
    rwa [he] at hh

def signedReadMask (D : ℕ) (T : Finset ℤ) (s : ℕ) : Finset ℤ :=
  T.filter fun t => ∃ d ∈ LambertDigits.Foundations.Entropy.dilations D, (d : ℤ) ∣ (s : ℤ) + t

theorem nat_read_label_mem_read_mask (D : ℕ) (T : Finset ℤ) {t : ℤ}
    (ht : t ∈ T) (s : ℕ) :
    natReadLabel D T t ∈ LambertDigits.Foundations.Entropy.readMask D (natReadField D T) s ↔
      t ∈ signedReadMask D T s := by
  simp only [LambertDigits.Foundations.Entropy.readMask, signedReadMask, mem_filter]
  constructor
  · rintro ⟨_, d, hd, hdiv⟩
    exact ⟨ht, d, hd, (nat_read_label_divisibility D T ht hd s).mp hdiv⟩
  · rintro ⟨_, d, hd, hdiv⟩
    exact ⟨mem_image.mpr ⟨t, ht, rfl⟩, d, hd,
      (nat_read_label_divisibility D T ht hd s).mpr hdiv⟩

/-- The signed thin read mask is exactly the already checked natural mask. -/
theorem nat_read_label_image_read_mask (D : ℕ) (T : Finset ℤ) (s : ℕ) :
    (signedReadMask D T s).image (natReadLabel D T) =
      LambertDigits.Foundations.Entropy.readMask D (natReadField D T) s := by
  ext u
  constructor
  · rintro hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    exact (nat_read_label_mem_read_mask D T (mem_filter.mp ht).1 s).mpr ht
  · intro hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    exact mem_image.mpr ⟨t, (nat_read_label_mem_read_mask D T ht s).mp hu, rfl⟩

def readSignedRemainder {ι : Type*} (D : ℕ) (T : Finset ℤ) (s : ℕ)
    (V : ℤ → ι → ℤ) :
    ι → Fin (LambertDigits.Foundations.Entropy.readMask D (natReadField D T) s).card → ℤ :=
  LambertDigits.Foundations.Entropy.readRemainder (LambertDigits.Foundations.Entropy.readMask D (natReadField D T) s)
    (fun u => V ((u : ℤ) - readLabelShift D T))

/-- Finite signed-label adapter of the already proved thin read-record bound. -/
theorem averaged_signed_remainder_record {ι : Type*} (D : ℕ) (T : Finset ℤ)
    (S : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D) → LambertDigits.Averages.Sample ι)
    (V : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D) → ℤ → ι → ℤ) {m : ℝ}
    (hm : ∀ s, ∀ t ∈ T, (S s).mean (fun i => |(V s t i : ℝ)|) ≤ m) :
    (∑ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D),
      (S s).H (readSignedRemainder D T s.val (V s))) / (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤
        (T.card : ℝ) * LambertDigits.Arithmetic.Model.divisorDensity D * (Real.logb 2 (1 + m) + 3) := by
  have hnat : ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D),
      ∀ u ∈ LambertDigits.Foundations.Entropy.readMask D (natReadField D T) s.val,
      (S s).mean (fun i => |(V s ((u : ℤ) - readLabelShift D T) i : ℝ)|) ≤ m := by
    intro s u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    rw [nat_read_label_unshift D T ht]
    exact hm s t ht
  have h := LambertDigits.Foundations.Entropy.averaged_remainder_record D (natReadField D T) S
    (fun s u => V s ((u : ℤ) - readLabelShift D T)) hnat
  simpa only [nat_read_field_card, readSignedRemainder] using h

/-- A common record alphabet for all residue classes: unread coordinates are zero. -/
def fullSignedRemainder {ι : Type*} (D : ℕ) (T : Finset ℤ) (s : ℕ)
    (V : ℤ → ι → ℤ) (i : ι) (t : ↥T) : ℤ :=
  if t.val ∈ signedReadMask D T s then V t.val i else 0

theorem full_signed_remainder_entropy_le {ι : Type*} (D : ℕ) (T : Finset ℤ) (s : ℕ)
    (S : LambertDigits.Averages.Sample ι) (V : ℤ → ι → ℤ) :
    S.H (fullSignedRemainder D T s V) ≤ S.H (readSignedRemainder D T s V) := by
  apply S.H_le_of_determined
  intro i _ j _ hij
  funext t
  by_cases ht : t.val ∈ signedReadMask D T s
  · have hu := (nat_read_label_mem_read_mask D T t.property s).mpr ht
    have hh := congrFun hij ((LambertDigits.Foundations.Entropy.readMask D (natReadField D T) s).equivFin
      ⟨natReadLabel D T t.val, hu⟩)
    simp only [readSignedRemainder, LambertDigits.Foundations.Entropy.readRemainder,
      Equiv.symm_apply_apply, nat_read_label_unshift D T t.property] at hh
    simpa only [fullSignedRemainder, if_pos ht] using hh
  · simp only [fullSignedRemainder, if_neg ht]

theorem averaged_full_signed_remainder_record {ι : Type*} (D : ℕ) (T : Finset ℤ)
    (S : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D) → LambertDigits.Averages.Sample ι)
    (V : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D) → ℤ → ι → ℤ) {m : ℝ}
    (hm : ∀ s, ∀ t ∈ T, (S s).mean (fun i => |(V s t i : ℝ)|) ≤ m) :
    (∑ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D),
      (S s).H (fullSignedRemainder D T s.val (V s))) / (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤
        (T.card : ℝ) * LambertDigits.Arithmetic.Model.divisorDensity D * (Real.logb 2 (1 + m) + 3) := by
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun s _ =>
    full_signed_remainder_entropy_le D T s.val (S s) (V s))) (Nat.cast_nonneg _)).trans ?_
  exact averaged_signed_remainder_record D T S V hm

/-- The actual once-read weighted remainder vector, with one fixed alphabet in s. -/
def activeRemainderRecord (f : ℕ → ℤ) (c Y : ℝ)
    (s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y))) :
    ℕ → ↥(activeShifts f c Y) → ℤ :=
  fullSignedRemainder (activeD f Y) (activeShifts f c Y) s.val
    (fun t n => activeRemainderSum f (activeD f Y) (activeFullWindow f Y) ((n : ℤ) + t))

theorem active_remainder_record_averaged_budget {f : ℕ → ℤ} {C c Y : ℝ}
    (hS : ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)),
      (LambertDigits.Arithmetic.Model.ModelImport.probe (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) s).Nonempty)
    (hmean : ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)), ∀ t ∈ activeShifts f c Y,
      LambertDigits.Arithmetic.Model.classesMean (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) s.val
        (fun n => |(activeRemainderSum f (activeD f Y) (activeFullWindow f Y)
          ((n : ℤ) + t) : ℝ)|) ≤ activeRemainderBudget f C Y) :
    (∑ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)),
      (activeAPSample (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) s (hS s)).H
        (activeRemainderRecord f c Y s)) / (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤
      ((activeShifts f c Y).card : ℝ) * LambertDigits.Arithmetic.Model.divisorDensity (activeD f Y) *
        (Real.logb 2 (1 + activeRemainderBudget f C Y) + 3) := by
  apply averaged_full_signed_remainder_record
  intro s t ht
  rw [active_ap_sample_mean]
  exact hmean s t ht

#print axioms averaged_signed_remainder_record
#print axioms active_remainder_record_averaged_budget

end LambertDigits.Pisot.Transfer
