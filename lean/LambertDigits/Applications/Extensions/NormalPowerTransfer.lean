import LambertDigits.Normality.Divergence.Converse.ScalarCriteria
import LambertDigits.Normality.Divergence.Converse.MatrixPeriodicTransport

/-! The paper's own positive-base-power transfer. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry
open scoped Classical Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: lem:normal-transfers (Lemma A.3), the already proved
progression theorem for the actual companion power orbit. -/
alias pisotPowerOrbitProgression := LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_progression

/-- Paper: lem:normal-transfers (Lemma A.3(b)), normality in B implies
normality in B^h by the actual Haar-generic progression. -/
theorem normalInPositivePower {B h : ℕ} (hB : 2 ≤ B) (hh : 1 ≤ h)
    {x : ℝ} (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (B ^ h) x := by
  have hh0 : 0 < h := by omega
  have hBh : 2 ≤ B ^ h := hB.trans (le_self_pow₀ (by omega : 1 ≤ B) hh0.ne')
  have hgo : HaarGeneric (torusPowerOrbit (B : ℝ) x (pisotDegree (B : ℝ))) :=
    (haarGeneric_torusPowerOrbit_natCast_iff B hB x).mpr
      ((isBetaNormal_natCast_iff B hB x).mpr hx)
  have hp := haarGeneric_torusPowerOrbit_progression (isPisot_natCast B hB) hgo hh0 0
  have hp1 : HaarGeneric (fun n => torusPowerOrbit (B : ℝ) x 1 (h * n)) := by
    change HaarGeneric (fun n => torusPowerOrbit (B : ℝ) x
      (pisotDegree (B : ℝ)) (h * n)) at hp
    rw [pisotDegree_natCast] at hp
    exact hp
  have heq : (fun n => torusPowerOrbit (B : ℝ) x 1 (h * n)) =
      torusPowerOrbit ((B ^ h : ℕ) : ℝ) x 1 := by
    funext n i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [torusPowerOrbit, Fin.val_zero, Nat.add_zero, Nat.cast_pow, pow_mul]
  rw [heq] at hp1
  exact (isBetaNormal_natCast_iff (B ^ h) hBh x).mp
    ((haarGeneric_torusPowerOrbit_natCast_one_iff (B ^ h) hBh x).mp hp1)

/-- Paper: lem:normal-transfers (Lemma A.3(b)), the reverse direction
combines every one of the h actual time classes. -/
theorem normalOfPositivePower {B h : ℕ} (hB : 2 ≤ B) (hh : 1 ≤ h)
    {x : ℝ} (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (B ^ h) x) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  have hh0 : 0 < h := by omega
  have hBh : 2 ≤ B ^ h := hB.trans (le_self_pow₀ (by omega : 1 ≤ B) hh0.ne')
  apply isNormal_of_integer_fourier (by omega : 0 < B) x
  intro k hk
  let f : ℕ → ℂ := fun n => LambertDigits.Digits.Laws.phaseChar ((k : ℝ) * ((B : ℝ) ^ n * x))
  have hf : ∀ n, ‖f n‖ ≤ 1 := fun n => (LambertDigits.Digits.Laws.norm_phaseChar _).le
  have hclass (r : ℕ) :
      Tendsto (fun N : ℕ => (∑ n ∈ range N, f (h * n + r)) / (N : ℂ))
        atTop (𝓝 0) := by
    have hk' : k * ((B : ℤ) ^ r) ≠ 0 :=
      mul_ne_zero hk (pow_ne_zero _ (by exact_mod_cast (by omega : B ≠ 0)))
    have ht := LambertDigits.Digits.Laws.normal_fourier_cesaro hBh hx hk'
    have heq (n : ℕ) : f (h * n + r) =
        LambertDigits.Digits.Laws.phaseChar
          (((k * (B : ℤ) ^ r : ℤ) : ℝ) * (((B ^ h : ℕ) : ℝ) ^ n * x)) := by
      dsimp [f]
      apply congrArg LambertDigits.Digits.Laws.phaseChar
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow,
        pow_add, pow_mul]
      ring
    simpa only [heq] using ht
  have hsum : Tendsto (fun N : ℕ =>
      ∑ r ∈ range h, (∑ n ∈ range N, f (h * n + r)) / (N : ℂ))
      atTop (𝓝 0) := by
    simpa only [sum_const_zero] using
      tendsto_finset_sum (range h) (fun r _ => hclass r)
  have hsum' := hsum.div_const (h : ℂ)
  simp only [zero_div] at hsum'
  apply LambertDigits.Averages.tendsto_cesaro_zero_of_block_prefixes f hf hh0
  apply hsum'.congr
  intro N
  calc
    (∑ r ∈ range h, (∑ n ∈ range N, f (h * n + r)) / (N : ℂ)) / (h : ℂ) =
        ((∑ r ∈ range h, ∑ n ∈ range N, f (h * n + r)) / (N : ℂ)) / (h : ℂ) := by
          simp only [Finset.sum_div]
    _ = (∑ r ∈ range h, ∑ n ∈ range N, f (h * n + r)) / (h * N : ℕ) := by
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (∑ n ∈ range (h * N), f n) / (h * N : ℕ) := by
      rw [LambertDigits.Averages.sum_range_blocks, sum_comm]

/-- Paper: lem:normal-transfers (Lemma A.3(b)), the full equivalence
for every real x and every positive integer base exponent. -/
theorem normalIffPositivePower {B h : ℕ} (hB : 2 ≤ B) (hh : 1 ≤ h) (x : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (B ^ h) x :=
  ⟨normalInPositivePower hB hh, normalOfPositivePower hB hh⟩

end LambertDigits.Applications.Extensions
#print axioms LambertDigits.Applications.Extensions.pisotPowerOrbitProgression
#print axioms LambertDigits.Applications.Extensions.normalInPositivePower
#print axioms LambertDigits.Applications.Extensions.normalOfPositivePower
#print axioms LambertDigits.Applications.Extensions.normalIffPositivePower
