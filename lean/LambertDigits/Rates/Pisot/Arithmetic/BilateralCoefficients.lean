import LambertDigits.Rates.Pisot.Arithmetic.ArithmeticData
import LambertDigits.Pisot.Transfer.ActiveStructure

noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators

namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)

/-- Exact local factorization on both sides of the actual common cut. -/
def multiplicativeReadWindow (Y : ℕ) : Finset ℤ :=
  Icc (-(multiplicativeH d padding Y : ℤ))
    ((multiplicativeEll d padding Y + multiplicativeH d padding Y : ℕ) : ℤ)

/-- Exact local factorization on both sides of the actual common cut. -/
theorem multiplicative_rows_offset_mem {Y r s : ℕ}
    (hr : 0 < r) (hrD : r ≤ multiplicativeD d padding Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d padding Y) :
    activeRowsOffset r s j ∈ multiplicativeShifts d padding Y := by
  obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp hj
  have ht : (candidatesOffset r s 0 : ℤ) < r := by
    exact_mod_cast (by simpa using candidates_offset_lt hr s 0)
  have ht0 : (0 : ℤ) ≤ (candidatesOffset r s 0 : ℤ) := Int.natCast_nonneg _
  have hrR : (r : ℤ) ≤ multiplicativeD d padding Y := by exact_mod_cast hrD
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
  have hH0 : (0 : ℤ) ≤ multiplicativeH d padding Y := Int.natCast_nonneg _
  have hL0 : (0 : ℤ) ≤ (multiplicativeEll d padding Y : ℤ) + multiplicativeH d padding Y + 1 := by positivity
  have hlo := mul_le_mul_of_nonneg_left hjlo hr0
  have hhi := mul_le_mul_of_nonneg_left hjhi hr0
  have hHD := mul_le_mul_of_nonneg_right hrR hH0
  have hLD := mul_le_mul_of_nonneg_right hrR hL0
  simp only [multiplicativeShifts, mem_Icc, activeRowsOffset, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at *
  constructor <;> nlinarith

/-- Exact local factorization on both sides of the actual common cut. -/
def multiplicativeReadIndex (Y s : ℕ) (r : multiplicativeDilation d padding Y)
    (j : ℤ) : ↥(multiplicativeShifts d padding Y) :=
  if hj : j ∈ multiplicativeReadWindow d padding Y then
    ⟨activeRowsOffset r.val s j, multiplicative_rows_offset_mem d padding
      (by have := (mem_Ioc.mp r.property).1; omega) (mem_Ioc.mp r.property).2 hj⟩
  else ⟨0, multiplicative_shifts_zero_mem d padding Y⟩

/-- Exact local factorization on both sides of the actual common cut. -/
theorem multiplicative_read_index_value {Y s : ℕ}
    (r : multiplicativeDilation d padding Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d padding Y) :
    (multiplicativeReadIndex d padding Y s r j).val = activeRowsOffset r.val s j := by
  simp only [multiplicativeReadIndex, dif_pos hj]

/-- Exact local factorization on both sides of the actual common cut. -/
theorem multiplicative_read_index_mem_mask {Y s : ℕ}
    (r : multiplicativeDilation d padding Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d padding Y) :
    (multiplicativeReadIndex d padding Y s r j).val ∈
      signedReadMask (multiplicativeD d padding Y) (multiplicativeShifts d padding Y) s := by
  refine mem_filter.mpr ⟨(multiplicativeReadIndex d padding Y s r j).property,
    r.val, r.property, ?_⟩
  rw [multiplicative_read_index_value d padding r hj]
  have hr : 0 < r.val := by have := (mem_Ioc.mp r.property).1; omega
  rw [active_rows_offset_source_identity hr (mem_Ioc.mp r.property).2 (Nat.ModEq.refl s)]
  exact dvd_mul_right _ _

/-- Exact local factorization on both sides of the actual common cut. -/
def multiplicativeSignedCoefficient {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) 
    (Y s : ℕ) (w : multiplicativeRemainderCode d padding Y s)
    (r : multiplicativeDilation d padding Y) (j : ℤ) : ℝ :=
  let t := multiplicativeReadIndex d padding Y s r j
  (((multiplicativeProtocol d padding Y s).decode w t).expand
    (frameworkModulus (multiplicativeD d padding Y))
    (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD d padding Y)) t.val) 0).value d r.val

/-- Exact local factorization on both sides of the actual common cut. -/
theorem multiplicative_signed_coefficient_at_source {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y s n : ℕ)
    (hn : n ∈ apClass (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s)
    (r : multiplicativeDilation d padding Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d padding Y)
    (hnt : 2 ≤ (n : ℤ) + activeRowsOffset r.val s j) :
    multiplicativeSignedCoefficient d padding Y s
      ((multiplicativeProtocol d padding Y s).encode n) r j =
      (paperRestRecord d (multiplicativeD d padding Y) (multiplicativePrimes d padding Y)
        (signedArithmeticValue n (activeRowsOffset r.val s j))).value d r.val := by
  unfold multiplicativeSignedCoefficient
  rw [(multiplicativeProtocol d padding Y s).decode_encode hn]
  change ((signedPaperRemainderField d (multiplicativeD d padding Y) (multiplicativePrimes d padding Y)
    (frameworkModulus (multiplicativeD d padding Y)) (multiplicativeShifts d padding Y) s n
      (multiplicativeReadIndex d padding Y s r j)).expand _ _ _).value d r.val = _
  rw [signedPaperRemainderField, if_pos (multiplicative_read_index_mem_mask d padding r hj)]
  simp only [multiplicative_read_index_value d padding r hj]
  rw [signed_paper_remainder_expand d (multiplicativePrimes d padding Y)
    (framework_modulus_pos _) hn _ hnt]

/-- Exact local factorization on both sides of the actual common cut. -/
theorem multiplicative_signed_coefficient_identity {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y s n : ℕ)
    (hn : n ∈ apClass (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s)
    (hS : ∀ p ∈ d.S₀, p ≤ multiplicativeD d padding Y)
    (hPD : ∀ p ∈ multiplicativePrimes d padding Y, multiplicativeD d padding Y < p)
    (r : multiplicativeDilation d padding Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow d padding Y)
    (hnt : 2 ≤ (n : ℤ) + activeRowsOffset r.val s j) :
    (d.coeff (activeRowsValue r.val n j).toNat : ℝ) =
      (a : ℝ) ^ multiplicativeActualCount d padding Y n (multiplicativeReadIndex d padding Y s r j) *
        multiplicativeSignedCoefficient d padding Y s
          ((multiplicativeProtocol d padding Y s).encode n) r j := by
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
  have hcount : multiplicativeActualCount d padding Y n (multiplicativeReadIndex d padding Y s r j) =
      primeCountIn (multiplicativePrimes d padding Y)
        (r.val * (activeRowsValue r.val n j).toNat) := by
    unfold multiplicativeActualCount fullCount primeCountIn
    rw [multiplicative_read_index_value d padding r hj]
    congr 1
    apply filter_congr
    intro p hp
    rw [← hprod, ← Int.natCast_dvd_natCast,
      signed_arithmetic_value_cast (by omega)]
  rw [multiplicative_signed_coefficient_at_source d padding Y s n hn r hj hnt, hprod, hcount]
  exact coeff_eq_offsetCount_mul_paperRest d (multiplicativeD d padding Y) (multiplicativePrimes d padding Y)
    r.val (activeRowsValue r.val n j).toNat hr hrD hm hS
      (fun p hp => by
        exact ((LambertDigits.Resonance.ZeroBlocks.mem_activePrimeWindow _ _ _ _).mp hp).2.1) hPD

#print axioms multiplicative_signed_coefficient_identity

end LambertDigits.Rates.Pisot.Arithmetic
