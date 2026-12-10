import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticData
import LambertDigits.Pisot.Transfer.ActiveStructure

/-! # The literal multiplicative coefficient identity on both sides of the cut -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

def multiplicativeReadWindow (eta c : ℝ) (Y : ℕ) : Finset ℤ :=
  Icc (-(multiplicativeH eta c Y : ℤ))
    ((multiplicativeEll Y + multiplicativeH eta c Y : ℕ) : ℤ)

theorem multiplicative_rows_offset_mem {eta c : ℝ} {Y r s : ℕ}
    (hr : 0 < r) (hrD : r ≤ multiplicativeD Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow eta c Y) :
    activeRowsOffset r s j ∈ multiplicativeShifts eta c Y := by
  obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp hj
  have ht : (candidatesOffset r s 0 : ℤ) < r := by
    exact_mod_cast (by simpa using candidates_offset_lt hr s 0)
  have ht0 : (0 : ℤ) ≤ (candidatesOffset r s 0 : ℤ) := Int.natCast_nonneg _
  have hrR : (r : ℤ) ≤ multiplicativeD Y := by exact_mod_cast hrD
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
  have hH0 : (0 : ℤ) ≤ multiplicativeH eta c Y := Int.natCast_nonneg _
  have hL0 : (0 : ℤ) ≤ (multiplicativeEll Y : ℤ) + multiplicativeH eta c Y + 1 := by positivity
  have hlo := mul_le_mul_of_nonneg_left hjlo hr0
  have hhi := mul_le_mul_of_nonneg_left hjhi hr0
  have hHD := mul_le_mul_of_nonneg_right hrR hH0
  have hLD := mul_le_mul_of_nonneg_right hrR hL0
  simp only [multiplicativeShifts, MultiplicativeReal.multiplicativeShifts,
    mem_Icc, activeRowsOffset, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at *
  constructor <;> nlinarith

def multiplicativeReadIndex (eta c : ℝ) (Y s : ℕ) (r : multiplicativeDilation Y)
    (j : ℤ) : ↥(multiplicativeShifts eta c Y) :=
  if hj : j ∈ multiplicativeReadWindow eta c Y then
    ⟨activeRowsOffset r.val s j, multiplicative_rows_offset_mem
      (by have := (mem_Ioc.mp r.property).1; omega) (mem_Ioc.mp r.property).2 hj⟩
  else ⟨0, multiplicative_shifts_zero_mem eta c Y⟩

theorem multiplicative_read_index_value {eta c : ℝ} {Y s : ℕ}
    (r : multiplicativeDilation Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow eta c Y) :
    (multiplicativeReadIndex eta c Y s r j).val = activeRowsOffset r.val s j := by
  simp only [multiplicativeReadIndex, dif_pos hj]

theorem multiplicative_read_index_mem_mask {eta c : ℝ} {Y s : ℕ}
    (r : multiplicativeDilation Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow eta c Y) :
    (multiplicativeReadIndex eta c Y s r j).val ∈
      signedReadMask (multiplicativeD Y) (multiplicativeShifts eta c Y) s := by
  refine mem_filter.mpr ⟨(multiplicativeReadIndex eta c Y s r j).property,
    r.val, r.property, ?_⟩
  rw [multiplicative_read_index_value r hj]
  have hr : 0 < r.val := by have := (mem_Ioc.mp r.property).1; omega
  rw [active_rows_offset_source_identity hr (mem_Ioc.mp r.property).2 (Nat.ModEq.refl s)]
  exact dvd_mul_right _ _

def multiplicativeSignedCoefficient {a : ℕ} (d : MStarData a) (eta c : ℝ)
    (Y s : ℕ) (w : multiplicativeRemainderCode d eta c Y s)
    (r : multiplicativeDilation Y) (j : ℤ) : ℝ :=
  let t := multiplicativeReadIndex eta c Y s r j
  (((multiplicativeProtocol d eta c Y s).decode w t).expand
    (frameworkModulus (multiplicativeD Y))
    (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD Y)) t.val) 0).value d r.val

theorem multiplicative_signed_coefficient_at_source {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y s n : ℕ)
    (hn : n ∈ apClass (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s)
    (r : multiplicativeDilation Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow eta c Y)
    (hnt : 2 ≤ (n : ℤ) + activeRowsOffset r.val s j) :
    multiplicativeSignedCoefficient d eta c Y s
      ((multiplicativeProtocol d eta c Y s).encode n) r j =
      (paperRestRecord d (multiplicativeD Y) (multiplicativePrimes d Y)
        (signedArithmeticValue n (activeRowsOffset r.val s j))).value d r.val := by
  unfold multiplicativeSignedCoefficient
  rw [(multiplicativeProtocol d eta c Y s).decode_encode hn]
  change ((signedPaperRemainderField d (multiplicativeD Y) (multiplicativePrimes d Y)
    (frameworkModulus (multiplicativeD Y)) (multiplicativeShifts eta c Y) s n
      (multiplicativeReadIndex eta c Y s r j)).expand _ _ _).value d r.val = _
  rw [signedPaperRemainderField, if_pos (multiplicative_read_index_mem_mask r hj)]
  simp only [multiplicative_read_index_value r hj]
  rw [signed_paper_remainder_expand d (multiplicativePrimes d Y)
    (framework_modulus_pos _) hn _ hnt]

theorem multiplicative_signed_coefficient_identity {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y s n : ℕ)
    (hn : n ∈ apClass (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s)
    (hS : ∀ p ∈ d.S₀, p ≤ multiplicativeD Y)
    (hPD : ∀ p ∈ multiplicativePrimes d Y, multiplicativeD Y < p)
    (r : multiplicativeDilation Y) {j : ℤ}
    (hj : j ∈ multiplicativeReadWindow eta c Y)
    (hnt : 2 ≤ (n : ℤ) + activeRowsOffset r.val s j) :
    (d.coeff (activeRowsValue r.val n j).toNat : ℝ) =
      (a : ℝ) ^ multiplicativeActualCount d eta c Y n (multiplicativeReadIndex eta c Y s r j) *
        multiplicativeSignedCoefficient d eta c Y s
          ((multiplicativeProtocol d eta c Y s).encode n) r j := by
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
  have hcount : multiplicativeActualCount d eta c Y n (multiplicativeReadIndex eta c Y s r j) =
      primeCountIn (multiplicativePrimes d Y)
        (r.val * (activeRowsValue r.val n j).toNat) := by
    unfold multiplicativeActualCount fullCount primeCountIn
    rw [multiplicative_read_index_value r hj]
    congr 1
    apply filter_congr
    intro p hp
    rw [← hprod, ← Int.natCast_dvd_natCast,
      signed_arithmetic_value_cast (by omega)]
  rw [multiplicative_signed_coefficient_at_source d eta c Y s n hn r hj hnt, hprod, hcount]
  exact coeff_eq_offsetCount_mul_paperRest d (multiplicativeD Y) (multiplicativePrimes d Y)
    r.val (activeRowsValue r.val n j).toNat hr hrD hm hS
      (fun p hp => ((mem_multiplicative_primes d Y p).mp hp).2.2.2) hPD

#print axioms multiplicative_signed_coefficient_identity

end LambertDigits.Pisot.Transfer
