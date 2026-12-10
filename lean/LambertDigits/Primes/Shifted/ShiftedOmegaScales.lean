import LambertDigits.Primes.Shifted.SieveScales
import LambertDigits.Primes.Shifted.SieveScaleComparison

/-! # The uniform shifted-prime estimate from its finite sieve bound

The two integer cutoffs are fixed before the generating weight or the
prime-factor threshold. Thus the final constant and threshold are
uniform in both parameters, as required by the printed lemma.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Primes.Shifted

/-- `lem:shifted-omega`: the finite sieve bound implies
the full uniform estimate after the actual integer cutoff choices.
-/
theorem shiftedOmegaBound_of_finite_sieve (s : ℤ) {A : ℝ} (hA : 0 ≤ A)
    (hfinite : ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ T : ℕ, 64 ≤ T → (T : ℝ) ≤ (X : ℝ)^((1 : ℝ)/176) →
      ∀ B : ℕ, 1 ≤ B → B ≤ X →
      ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k : ℝ, 0 ≤ k →
      (shiftedOmegaCount s X k : ℝ) ≤
        (T : ℝ) + C*w^(-k)*(X : ℝ)*(Real.log (T : ℝ))^(w-2) +
        (B : ℝ)*(X : ℝ)^((1 : ℝ)/4)*(Real.log (X : ℝ))^3 +
        C*(X : ℝ)*(B : ℝ)^(-(Real.log (T : ℝ))⁻¹)*(Real.log (T : ℝ))^A) :
    HasShiftedOmegaBound s := by
  obtain ⟨C, hC, X₀, hfinite⟩ := hfinite
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_sieve_scale_conditions A)
  refine ⟨5*C+3, by positivity, max X₀ N, ?_⟩
  intro X hXlarge w hw hw1 k hk
  obtain ⟨hX, hL14, hLA, hLu, hpoly⟩ := hN X ((le_max_right _ _).trans hXlarge)
  obtain ⟨hT64, hTupper, hB1, hBX, hBlow, hBupper, hτlower, hτupper⟩ :=
    shifted_cutoffs_spec hX hL14 hLu
  let T := shiftedSieveCutoff X
  let B := shiftedSmoothCutoff X
  let x : ℝ := X
  let u := Real.log x
  let L := Real.log u
  let τ := Real.log (T : ℝ)
  let D := w^(-k)*x*u^(w-2)*L^4
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hu0 : 0 < u := Real.log_pos (by dsimp [x]; exact_mod_cast (by omega : 1 < X))
  have hL1 : 1 ≤ L := by dsimp [L, u, x]; linarith
  have hu1 : 1 ≤ u := by
    change 176*L^2 ≤ u at hLu
    nlinarith
  have hτ0 : 0 < τ :=
    lt_of_lt_of_le (show 0 < u / (2*L^2) by positivity) hτlower
  have hmain := sieve_main_scale_compare hu0 hL1 hτlower hw hw1
  have hrank := sieve_rankin_scale_compare hx0 hu0 rfl rfl hL1 hLA hA hτ0 hτupper hBlow
  have herr := sieve_absolute_scale_compare hx1 hu1 hTupper hBupper
    (Nat.cast_nonneg B) hpoly
  have hbase := sieve_target_dominates hx0.le hu1 hL1 hw hw1 hk
  change x*u^(-(2 : ℝ)) ≤ D at hbase
  have hsmall : (T : ℝ) ≤ D := herr.1.trans hbase
  have hmain' : C*w^(-k)*x*τ^(w-2) ≤ 4*C*D := by
    have h := mul_le_mul_of_nonneg_left hmain
      (show 0 ≤ C*w^(-k)*x by positivity)
    exact h.trans_eq (by dsimp [D]; ring)
  have herr' : (B : ℝ)*x^((1 : ℝ)/4)*u^3 ≤ 2*D := by
    calc
      _ ≤ 2*x*u^(-(2 : ℝ)) := herr.2
      _ = 2*(x*u^(-(2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by norm_num)
  have hrank' : C*x*(B : ℝ)^(-τ⁻¹)*τ^A ≤ C*D := by
    calc
      _ = (C*x)*((B : ℝ)^(-τ⁻¹)*τ^A) := by ring
      _ ≤ (C*x)*u^(-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrank (mul_nonneg hC.le hx0.le)
      _ = C*(x*u^(-(2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase hC.le
  have hcount := hfinite X ((le_max_left _ _).trans hXlarge)
    T hT64 hTupper B hB1 hBX w hw hw1 k hk
  calc
    (shiftedOmegaCount s X k : ℝ) ≤
        (T : ℝ) + C*w^(-k)*x*τ^(w-2) +
        (B : ℝ)*x^((1 : ℝ)/4)*u^3 + C*x*(B : ℝ)^(-τ⁻¹)*τ^A := hcount
    _ ≤ D + 4*C*D + 2*D + C*D :=
      add_le_add (add_le_add (add_le_add hsmall hmain') herr') hrank'
    _ = _ := by dsimp [D, x, u, L]; ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.shiftedOmegaBound_of_finite_sieve
