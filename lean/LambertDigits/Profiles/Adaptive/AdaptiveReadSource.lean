import LambertDigits.Profiles.Adaptive.PositiveArithmeticRead
import LambertDigits.Profiles.Adaptive.AdaptiveCoupling
import LambertDigits.Profiles.Adaptive.WindowRemainder

/-! # The literal arithmetic ceiling read in the adaptive frame

The prime count is evaluated on d times the actual ceiling read. On the
adaptive prime window, d is coprime to every counted prime, so the count
is exactly the prime count of the read integer itself.
-/
noncomputable section
open Filter Finset Real
open scoped Classical BigOperators Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages PositiveSource LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual common residue-mixture source.
-/
abbrev ReadPoint (s : ℕ → ℝ) (Y : ℝ) := Σ _a : Fin (frameworkModulus (dilation s Y)), ℤ

/-- Paper: prop:positive (Proposition F.32), the actual common residue-mixture source.
-/
def readSample (s : ℕ → ℝ) (Y : ℝ)
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y) : Sample (ReadPoint s Y) :=
  progressionMixture (sampleScale s Y) (frameworkModulus (dilation s Y)) (framework_modulus_pos _) hN

/-- Paper: prop:positive (Proposition F.32), the natural number read from the original integer.
-/
def readNumber (d j : ℕ) (n : ℤ) : ℕ := (readCeilingPosition d j n).natAbs

/-- Paper: prop:positive (Proposition F.32), the actual model-window count at the dilated read.
-/
def readCounter (s : ℕ → ℝ) (Y : ℝ) (d j : ℕ) (n : ℤ) : ℕ :=
  primeDivisorCount (primeWindow s Y) (d * readNumber d j n)

/-- Paper: prop:positive (Proposition F.32), the genuine nonnegative arithmetic remainder.
-/
def readRemainder (f : ℕ → ℕ) (s : ℕ → ℝ) (Y : ℝ) (d j : ℕ) (n : ℤ) : ℕ :=
  f (readNumber d j n) - readCounter s Y d j n

/-- Paper: prop:positive (Proposition F.32), the adaptive window contains the previously controlled window at Y.
-/
theorem basePrimeWindowSubset (s : ℕ → ℝ) {Y : ℝ} (hY : 0 < Y) :
    Window.primeWindow Y ⊆ primeWindow s Y := by
  have hu : Y ^ ((lambda Y ^ 4)⁻¹) ≤ primeUpper s Y := by
    rw [primeUpperEqRpow s hY]
    exact rpow_le_rpow hY.le (scaleLeSample s hY.le) (by positivity)
  intro p hp
  obtain ⟨hp0, hp1⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨?_, hp1⟩
  obtain ⟨hpU, hpP⟩ := Nat.mem_primesLE.mp hp0
  exact Nat.mem_primesLE.mpr ⟨hpU.trans (Nat.floor_mono hu), hpP⟩

/-- Paper: prop:positive (Proposition F.32), every actual adaptive window prime is prime.
-/
theorem primeWindowPrime (s : ℕ → ℝ) (Y : ℝ) :
    ∀ p ∈ primeWindow s Y, p.Prime := by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

/-- Paper: prop:positive (Proposition F.32), multiplying by a small row index does not change the model-window count.
-/
theorem primeDivisorCountSmallFactor (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hPD : ∀ p ∈ P, D < p) (m : ℕ) :
    primeDivisorCount P (d * m) = primeDivisorCount P m := by
  unfold primeDivisorCount
  congr 1
  apply filter_congr
  intro p hp
  have hnot : ¬p ∣ d := by
    intro h
    have hh := Nat.le_of_dvd hd h
    have hh' := hPD p hp
    omega
  exact (hP p hp).dvd_mul.trans (or_iff_right hnot)

/-- Paper: prop:positive (Proposition F.32), the actual read satisfies the full finite point-mass input with A=10.
-/
theorem readPointMasses {s : ℕ → ℝ} {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {d j : ℕ} (hd : 0 < d) (hdD : d ≤ dilation s Y)
    (hhalf : (dilation s Y : ℝ) / 2 < (d : ℝ)) (hj : (j : ℝ) + 1 ≤ Y) :
    0 < ⌊5 * Y⌋₊ ∧
      (∀ an ∈ (readSample s Y hN).s,
        readCeilingPosition d j an.2 ∈ Ico (1 : ℤ) ((⌊5 * Y⌋₊ : ℤ) + 1)) ∧
      (∀ k : ℤ, (readSample s Y hN).law (fun an => readCeilingPosition d j an.2) k ≤
        10 / (⌊5 * Y⌋₊ : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hX : 0 < ⌊5 * Y⌋₊ := by
    have hh : 1 ≤ ⌊5 * Y⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hXr : (0 : ℝ) < ⌊5 * Y⌋₊ := by exact_mod_cast hX
  refine ⟨hX, ?_, ?_⟩
  · intro an han
    have hb := mixtureReadSupportBounds (framework_modulus_pos _) hN hY0 rfl hhalf j hj han
    have hcast : ((readCeilingPosition d j an.2).natAbs : ℤ) = readCeilingPosition d j an.2 :=
      Int.natAbs_of_nonneg hb.1.le
    have hnat : (readCeilingPosition d j an.2).natAbs ≤ ⌊5 * Y⌋₊ := by
      apply Nat.le_floor
      have he : ((readCeilingPosition d j an.2).natAbs : ℝ) =
          (readCeilingPosition d j an.2 : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hcast
      rw [he]
      exact hb.2
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro k
    have hm := mixtureReadPointMassScaleBound (framework_modulus_pos _) hN hd hdD hY0
      (rfl : sampleScale s Y = (dilation s Y : ℝ) * Y) j k
    apply hm.trans
    apply (div_le_div_iff₀ hY0 hXr).mpr
    have hf := Nat.floor_le (show 0 ≤ 5 * Y by positivity)
    nlinarith

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.basePrimeWindowSubset
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.primeDivisorCountSmallFactor
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readPointMasses
