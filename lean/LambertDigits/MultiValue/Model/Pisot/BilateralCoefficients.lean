import LambertDigits.MultiValue.Model.Pisot.ArithmeticData
import LambertDigits.MultiValue.Model.Pisot.CountIdentity
import LambertDigits.Pisot.Transfer.ActiveStructure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Arithmetic.Model.ModelImport LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Pisot (signedReadMask)
open scoped Classical BigOperators

namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

/-- Exact local factorization on both sides of the actual common cut.
-/
def multiplicativeReadWindow (Y : ℕ) : Finset ℤ :=
  Icc (-(multiplicativeH d Y : ℤ))
    ((multiplicativeEll d Y + multiplicativeH d Y : ℕ) : ℤ)

/-- Exact local factorization on both sides of the actual common cut.
-/
theorem multiplicative_rows_offset_mem {Y r s : ℕ}
    (hr : 0 < r) (hrD : r ≤ multiplicativeD d Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d Y) :
    activeRowsOffset r s j ∈ multiplicativeShifts d Y := by
  obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp hj
  have ht : (candidatesOffset r s 0 : ℤ) < r := by
    exact_mod_cast (by simpa using candidates_offset_lt hr s 0)
  have ht0 : (0 : ℤ) ≤ (candidatesOffset r s 0 : ℤ) := Int.natCast_nonneg _
  have hrR : (r : ℤ) ≤ multiplicativeD d Y := by exact_mod_cast hrD
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
  have hH0 : (0 : ℤ) ≤ multiplicativeH d Y := Int.natCast_nonneg _
  have hL0 : (0 : ℤ) ≤ (multiplicativeEll d Y : ℤ) + multiplicativeH d Y + 1 := by positivity
  have hlo := mul_le_mul_of_nonneg_left hjlo hr0
  have hhi := mul_le_mul_of_nonneg_left hjhi hr0
  have hHD := mul_le_mul_of_nonneg_right hrR hH0
  have hLD := mul_le_mul_of_nonneg_right hrR hL0
  simp only [multiplicativeShifts, LambertDigits.Normality.Divergence.Pisot.multiplicativeShifts, mem_Icc, activeRowsOffset, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at *
  constructor <;> nlinarith

/-- Exact local factorization on both sides of the actual common cut.
-/
def multiplicativeReadIndex (Y s : ℕ) (r : multiplicativeDilation d Y)
    (j : ℤ) : ↥(multiplicativeShifts d Y) :=
  if hj : j ∈ multiplicativeReadWindow d Y then
    ⟨activeRowsOffset r.val s j, multiplicative_rows_offset_mem d
      (by have := (mem_Ioc.mp r.property).1; omega) (mem_Ioc.mp r.property).2 hj⟩
  else ⟨0, LambertDigits.Normality.Divergence.Pisot.multiplicative_shifts_zero_mem d.majorantModel Y⟩

/-- Exact local factorization on both sides of the actual common cut.
-/
theorem multiplicative_read_index_value {Y s : ℕ}
    (r : multiplicativeDilation d Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d Y) :
    (multiplicativeReadIndex d Y s r j).val = activeRowsOffset r.val s j := by
  simp only [multiplicativeReadIndex, dif_pos hj]

/-- Exact local factorization on both sides of the actual common cut.
-/
theorem multiplicative_read_index_mem_mask {Y s : ℕ}
    (r : multiplicativeDilation d Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d Y) :
    (multiplicativeReadIndex d Y s r j).val ∈
      signedReadMask (multiplicativeD d Y) (multiplicativeShifts d Y) s := by
  refine mem_filter.mpr ⟨(multiplicativeReadIndex d Y s r j).property,
    r.val, r.property, ?_⟩
  rw [multiplicative_read_index_value d r hj]
  have hr : 0 < r.val := by have := (mem_Ioc.mp r.property).1; omega
  rw [active_rows_offset_source_identity hr (mem_Ioc.mp r.property).2 (Nat.ModEq.refl s)]
  exact dvd_mul_right _ _

/-- Exact local factorization on both sides of the actual common cut.
-/
def multiplicativeSignedCoefficient {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (r : multiplicativeDilation d Y) (j : ℤ) : ℝ :=
  let t := multiplicativeReadIndex d Y s r j
  (((multiplicativeProtocol d Y s).decode w t).expand
    (frameworkModulus (multiplicativeD d Y))
    (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD d Y)) t.val) 0).value d r.val

/-- Exact local factorization on both sides of the actual common cut.
-/
theorem multiplicative_signed_coefficient_at_source {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y s n : ℕ)
    (hn : n ∈ apClass (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s)
    (r : multiplicativeDilation d Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d Y)
    (hnt : 2 ≤ (n : ℤ) + activeRowsOffset r.val s j) :
    multiplicativeSignedCoefficient d Y s
      ((multiplicativeProtocol d Y s).encode n) r j =
      (paperRestRecord d (multiplicativeD d Y) (multiplicativeClassPrimes d Y)
        (signedArithmeticValue n (activeRowsOffset r.val s j))).value d r.val := by
  unfold multiplicativeSignedCoefficient
  rw [(multiplicativeProtocol d Y s).decode_encode hn]
  change ((signedPaperRemainderField d (multiplicativeD d Y) (multiplicativeClassPrimes d Y)
    (frameworkModulus (multiplicativeD d Y)) (multiplicativeShifts d Y) s n
      (multiplicativeReadIndex d Y s r j)).expand _ _ _).value d r.val = _
  rw [signedPaperRemainderField, if_pos (multiplicative_read_index_mem_mask d r hj)]
  simp only [multiplicative_read_index_value d r hj]
  rw [signed_paper_remainder_expand d (multiplicativeClassPrimes d Y)
    (framework_modulus_pos _) hn _ hnt]

/-- Exact local factorization on both sides of the actual common cut.
-/
theorem multiplicative_signed_coefficient_identity {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y s n : ℕ)
    (hn : n ∈ apClass (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s)
    (hS : ∀ p ∈ d.S₀, p ≤ multiplicativeD d Y)
    (hPD : ∀ b, ∀ p ∈ multiplicativeClassPrimes d Y b, multiplicativeD d Y < p)
    (r : multiplicativeDilation d Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d Y)
    (hnt : 2 ≤ (n : ℤ) + activeRowsOffset r.val s j) :
    (d.coeff (activeRowsValue r.val n j).toNat : ℝ) =
      (∏ b : Fin rank, (a b : ℝ) ^ multiplicativeActualCount d Y n
        (multiplicativeReadIndex d Y s r j, b)) *
        multiplicativeSignedCoefficient d Y s
          ((multiplicativeProtocol d Y s).encode n) r j := by
  have hr : 0 < r.val := by have := (mem_Ioc.mp r.property).1; omega
  have hrD := (mem_Ioc.mp r.property).2
  have hsource := active_rows_offset_source_identity hr hrD (mem_filter.mp hn).2 j
  have hrz : (0 : ℤ) < r.val := by exact_mod_cast hr
  have hmz : 0 < activeRowsValue r.val n j := by nlinarith
  have hm : 0 < (activeRowsValue r.val n j).toNat := by omega
  have hprod : signedArithmeticValue n (activeRowsOffset r.val s j) =
      r.val * (activeRowsValue r.val n j).toNat := by
    apply Int.natCast_inj.mp
    rw [signed_arithmetic_value_cast (by omega), Nat.cast_mul, Int.toNat_of_nonneg hmz.le]
    exact hsource
  have hcount (b : Fin rank) :
      multiplicativeActualCount d Y n (multiplicativeReadIndex d Y s r j, b) =
      primeCountIn (multiplicativeClassPrimes d Y b)
        (r.val * (activeRowsValue r.val n j).toNat) := by
    rw [multiplicative_actual_count_eq_filter, multiplicative_read_index_value d r hj]
    unfold primeCountIn
    congr 1
    apply filter_congr
    intro p hp
    rw [← hprod, ← Int.natCast_dvd_natCast,
      signed_arithmetic_value_cast (by omega)]
  rw [multiplicative_signed_coefficient_at_source d Y s n hn r hj hnt, hprod]
  simp_rw [hcount]
  exact coeff_eq_offsetCount_mul_paperRest d (multiplicativeD d Y)
    (multiplicativeClassPrimes d Y) r.val (activeRowsValue r.val n j).toNat hr hrD hm hS
      (fun b p hp => (mem_filter.mp hp).2) hPD

#print axioms multiplicative_signed_coefficient_identity

end LambertDigits.MultiValue.Model.Pisot
