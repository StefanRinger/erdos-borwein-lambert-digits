import LambertDigits.Rates.Positions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ResidueClassesPositions

/-!
# Actual residue-class reading positions

The boundary error is at most
`4 (L* + D) / N`. The source and its arbitrary coupling are preserved.
-/

noncomputable section
open Finset Real LambertDigits.Averages LambertDigits.Foundations.Entropy
open scoped Classical

namespace LambertDigits.Rates

/-- The exact ceiling pushforward has the stronger error `2d/N`. -/
theorem integer_dyadic_ceil_law {α : Type*} [DecidableEq α]
    {N : ℝ} {d : ℕ} (hd : 0 < d) (hN : 2 ≤ N) (hNd : 2 ≤ N / d)
    (X : ℤ → α) (v : α) :
    |(progressionSample N 1 0 (by decide) (by simpa using hN)).law
        (fun n => X ⌈(n : ℝ) / d⌉) v -
      (progressionSample (N / d) 1 0 (by decide) (by simpa using hNd)).law X v| ≤
      2 * (d : ℝ) / N := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hfloor := floor_mul_div_bounds hd N
  have hfloor2 := floor_mul_div_bounds hd (2 * N)
  have hab : ⌊N / d⌋ < ⌊2 * N / d⌋ := by
    have h := dyadicIntEndpoints_lt hNd
    rw [show 2 * (N / d) = 2 * N / d by ring] at h
    omega
  have hblock : N / 2 ≤
      (((d : ℤ) * ⌊2 * N / d⌋ + 1 : ℤ) : ℝ) -
        ((d : ℤ) * ⌊N / d⌋ + 1 : ℤ) := by
    have hh := mul_le_mul_of_nonneg_left (dyadicInt_length_lower hNd) hdR.le
    rw [show 2 * (N / d) = 2 * N / d by ring] at hh
    have heq : (d : ℝ) * (N / d / 2) = N / 2 := by field_simp
    rw [heq] at hh
    push_cast at hh ⊢
    nlinarith
  have hleft : (((⌊N⌋ + 1 : ℤ) : ℝ) -
      ((d : ℤ) * ⌊N / d⌋ + 1 : ℤ)) ≤ d := by
    have hh : ((⌊N⌋ - (d : ℤ) * ⌊N / d⌋ : ℤ) : ℝ) < d := by
      exact_mod_cast hfloor.2
    push_cast at hh ⊢
    linarith
  have hright : (((⌊2 * N⌋ + 1 : ℤ) : ℝ) -
      ((d : ℤ) * ⌊2 * N / d⌋ + 1 : ℤ)) ≤ d := by
    have hh : ((⌊2 * N⌋ - (d : ℤ) * ⌊2 * N / d⌋ : ℤ) : ℝ) < d := by
      exact_mod_cast hfloor2.2
    push_cast at hh ⊢
    linarith
  have hcomp := interval_law_comparison (⌊N⌋ + 1) (⌊2 * N⌋ + 1)
    ((d : ℤ) * ⌊N / d⌋ + 1) ((d : ℤ) * ⌊2 * N / d⌋ + 1)
    (dyadicIntEndpoints_lt hN) (ceilBlock_interval_lt hd hab)
    (by omega) (by omega) (fun n => X ⌈(n : ℝ) / d⌉) v
    (E := d) (L := N / 2) (by linarith)
    (dyadicInt_length_lower hN) hblock hleft hright
  rw [intervalSample_law_ceilBlocks hd _ _ hab,
    ← progressionSample_one_law_eq hN] at hcomp
  have heq : (intervalSample (⌊N / d⌋ + 1) (⌊2 * N / d⌋ + 1) (by omega)).law X v =
      (progressionSample (N / d) 1 0 (by decide) (by simpa using hNd)).law X v := by
    rw [progressionSample_one_law_eq hNd]
    simp only [intervalSample, Sample.law_uniformOn, show 2 * (N / d) = 2 * N / d by ring]
  rw [heq] at hcomp
  convert hcomp using 1 <;> ring

/-- Natural reading positions agree with the integer ceiling calculation. -/
theorem dyadic_ceil_law {α : Type*} [DecidableEq α]
    {N : ℝ} {d : ℕ} (hd : 0 < d) (hN : 2 ≤ N) (hNd : 2 ≤ N / d)
    (X : ℕ → α) (a : α) :
    |(dyadicSample N (by linarith)).law (fun n => X ⌈(n : ℝ) / d⌉₊) a -
      (dyadicSample (N / d) (by linarith)).law X a| ≤ 2 * (d : ℝ) / N := by
  have h := integer_dyadic_ceil_law hd hN hNd (fun n : ℤ => X n.toNat) a
  have heq : (progressionSample N 1 0 (by decide) (by simpa using hN)).law
      (fun n => X (⌈(n : ℝ) / d⌉ : ℤ).toNat) a =
      (dyadicSample N (by linarith)).law (fun n => X ⌈(n : ℝ) / d⌉₊) a := by
    rw [← progressionSample_one_law_nat hN (fun n => X ⌈(n : ℝ) / d⌉₊) a]
    apply Sample.law_congr
    intro n hn
    have hn' := (mem_progressionSet_iff (by decide : 0 < 1) (0 : ℤ) n).mp hn
    have hn0 : (0 : ℤ) ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith [hn'.1]
      exact_mod_cast this
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn0
    rw [Int.ceil_toNat, hcast]
  rwa [heq, progressionSample_one_law_nat hNd X a] at h

/-- The boundary quantity for the entropy frame. -/
def positionsError {Θ : Type*} (S : FrameworkScale Θ) (Y : ℝ) : ℝ :=
  4 * ((frameworkModulus S.D : ℝ) + S.D) / S.N Y

/-- The `η_N` estimate for every event of the actual coupled source. -/
theorem framework_positions_comparison {Θ α : Type*} [DecidableEq α]
    (S : FrameworkScale Θ) {Y : ℝ}
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ S.N Y) (hY : 2 ≤ Y)
    (hsource : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n)
    (d : ↥(dilations S.D)) (X : ℕ → α) (a : α) :
    |imageMass S.mixedMass (fun x => X (S.start x.1 x.2 d)) a -
      (dyadicSample (S.N Y / (d.val : ℝ))
        (by have hg := split_framework_scale_ge S (by linarith : 0 ≤ Y) d; linarith)).law X a| ≤
      positionsError S Y := by
  have hN2 := two_le_from_residue_classes_scale (framework_modulus_pos S.D) hN
  have hNd : 2 ≤ S.N Y / (d.val : ℝ) :=
    hY.trans (split_framework_scale_ge S (by linarith) d)
  have hmix := mixed_source_dyadic S hp hs hN hsource
    (fun n => X ⌈(n : ℝ) / (d.val : ℝ)⌉₊) a
  have hceil := dyadic_ceil_law (dilatation_pos d.property) hN2 hNd X a
  have htri := (abs_sub_le
    (imageMass S.mixedMass (fun x => X (S.start x.1 x.2 d)) a)
    ((dyadicSample (S.N Y) (by linarith)).law
      (fun n => X ⌈(n : ℝ) / (d.val : ℝ)⌉₊) a)
    ((dyadicSample (S.N Y / (d.val : ℝ)) (by linarith)).law X a)).trans
      (add_le_add hmix hceil)
  apply htri.trans
  have hQ : (1 : ℝ) ≤ frameworkModulus S.D := by exact_mod_cast framework_modulus_pos S.D
  have hdD : (d.val : ℝ) ≤ S.D := by exact_mod_cast dilatation_le d.property
  unfold positionsError
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ S.N Y)
  have hD : (0 : ℝ) ≤ S.D := Nat.cast_nonneg _
  nlinarith

#print axioms integer_dyadic_ceil_law
#print axioms framework_positions_comparison

end LambertDigits.Rates
