import LambertDigits.Profiles.Adaptive.ArithmeticCoupling
import LambertDigits.Arithmetic.Model.Parameter

/-!
# The literal arithmetic window source

The source specialization with N = Y and Q = 1.
No adaptive profile parameters are used here.
-/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy

def length (B : ℕ) (Y : ℝ) : ℕ := ⌈5 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ)⌉₊
def offsets (B : ℕ) (Y : ℝ) : Finset ℕ := Icc 1 (length B Y)
def primeWindow (Y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊Y ^ ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹)⌋₊).filter
    (fun p => LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 12 < (p : ℝ))
def source (Y : ℝ) : Finset ℕ := Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊

/-- Paper: lem:window (Lemma F.31), the literal window source.
-/
theorem sourceModulusOne (Y : ℝ) :
    LambertDigits.Arithmetic.Model.ModelImport.probe Y 1 (0 : Fin 1) = source Y := by
  simp [LambertDigits.Arithmetic.Model.ModelImport.probe, LambertDigits.Arithmetic.Model.initialClass,
    LambertDigits.Arithmetic.Model.sample, source, Nat.ModEq, Nat.mod_one]

/-- Paper: lem:window (Lemma F.31), the literal window source.
-/
theorem offsetsCard (B : ℕ) (Y : ℝ) : (offsets B Y).card = length B Y := by
  simp [offsets, Nat.card_Icc]

/-- Paper: lem:window (Lemma F.31), the literal window source.
-/
theorem offsetsAdmissibleEventually {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      ((offsets B Y).card : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 3 ∧
      (∀ t ∈ offsets B Y, ∀ u ∈ offsets B Y,
        |(t : ℝ) - u| < LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 12) := by
  have hBreal : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hlogB : 0 < log (B : ℝ) := log_pos hBreal
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 2,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop (5 / log (B : ℝ) + 2)]
    with Y hlam hlarge
  have hlam0 : 0 < LambertDigits.Arithmetic.Model.PaperParameter.lambda Y := by linarith
  have hceil : (length B Y : ℝ) <
      5 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmult := mul_le_mul_of_nonneg_right hlarge hlam0.le
  have hksq : (length B Y : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 2 := by
    have heq : 5 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ) =
        (5 / log (B : ℝ)) * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y := by ring
    rw [heq] at hceil
    nlinarith
  have hcube : LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 2 < LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 3 := by
    have h := mul_pos (sq_pos_of_pos hlam0)
      (show 0 < LambertDigits.Arithmetic.Model.PaperParameter.lambda Y - 1 by linarith)
    nlinarith
  have hlargepow : LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 3 ≤ LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 12 :=
    pow_le_pow_right₀ (by linarith) (by norm_num : (3 : ℕ) ≤ 12)
  refine ⟨by rw [offsetsCard]; exact hksq.trans hcube.le, ?_⟩
  intro t ht u hu
  have htup : (t : ℝ) ≤ length B Y := by exact_mod_cast (mem_Icc.mp ht).2
  have huup : (u : ℝ) ≤ length B Y := by exact_mod_cast (mem_Icc.mp hu).2
  have hdiff : |(t : ℝ) - u| ≤ (length B Y : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t,
      show (0 : ℝ) ≤ u from Nat.cast_nonneg u]
  exact hdiff.trans_lt ((hksq.trans_lt hcube).trans_le hlargepow)

/-- Paper: lem:window (Lemma F.31), the literal window source.
-/
theorem memPrimeWindow {Y : ℝ} (hY : 0 < Y) (p : ℕ) :
    p ∈ primeWindow Y ↔ p.Prime ∧ LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ Y ^ ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹) := by
  constructor
  · intro hp
    obtain ⟨hple, hlow⟩ := mem_filter.mp hp
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hple
    exact ⟨hprime, hlow,
      (show (p : ℝ) ≤ (⌊Y ^ ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹)⌋₊ : ℝ) by
        exact_mod_cast hpn).trans
          (Nat.floor_le (Real.rpow_nonneg hY.le _))⟩
  · rintro ⟨hprime, hlow, hup⟩
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hup, hprime⟩, hlow⟩

/-- Paper: lem:window (Lemma F.31), the literal window source.
-/
theorem couplingEventually {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      Nonempty (ArithmeticCoupling Y (LambertDigits.Arithmetic.Model.PaperParameter.lambda Y) 1
        (offsets B Y) (primeWindow Y) (0 : Fin 1)) := by
  obtain ⟨N₀, ξ₀, _hN₀, _hξ₀, hmodel⟩ :=
    LambertDigits.Sieve.model_lemma26_uniform_of_small_atoms LambertDigits.Sieve.small_atoms_uniform
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (4 : ℝ),
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop ξ₀,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 0, offsetsAdmissibleEventually hB]
    with Y hN hY hlam hnonneg hT
  have hY0 : 0 < Y := by linarith
  have hQ : (1 : ℝ) ≤ Y ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hcontrol : LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ≤ 2 * log (log Y) := by
    change LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ≤ 2 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y
    linarith
  have hP : ∀ p ∈ primeWindow Y, p.Prime ∧
      LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ Y ^ ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹) ∧ p.Coprime 1 := by
    intro p hp
    have h := (memPrimeWindow hY0 p).mp hp
    exact ⟨h.1, h.2.1, h.2.2, Nat.coprime_one_right p⟩
  obtain ⟨C⟩ := hmodel Y (LambertDigits.Arithmetic.Model.PaperParameter.lambda Y) hN hlam hcontrol 1 (by decide)
    (by simpa only [Nat.cast_one] using hQ) (offsets B Y) (primeWindow Y)
      hT.1 hT.2 hP (0 : Fin 1)
  have hS : (LambertDigits.Arithmetic.Model.ModelImport.probe Y 1 (0 : Fin 1)).Nonempty :=
    LambertDigits.Arithmetic.Model.initial_class_nonempty (by decide) (by norm_num; linarith)
  exact ⟨arithmeticCouplingOfCounters _ _ _ _ _ _ hS C⟩

/-- Paper: lem:window (Lemma F.31), the literal window source.
-/
theorem couplingSource {B : ℕ} {Y : ℝ}
    (C : ArithmeticCoupling Y (LambertDigits.Arithmetic.Model.PaperParameter.lambda Y) 1
      (offsets B Y) (primeWindow Y) (0 : Fin 1)) (n : ℕ) :
    (C.law.image Prod.fst).mass n = uniformMass (source Y) n := by
  simpa only [sourceModulusOne] using C.source n

#print axioms offsetsAdmissibleEventually
#print axioms memPrimeWindow
#print axioms couplingEventually
#print axioms couplingSource

end LambertDigits.Profiles.Adaptive.Window
