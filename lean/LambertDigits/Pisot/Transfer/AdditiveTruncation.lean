import LambertDigits.Pisot.Transfer.ActiveMoments
import LambertDigits.Pisot.Transfer.ActiveModelParameter
import LambertDigits.Pisot.Transfer.ActiveModelRates
import LambertDigits.Pisot.Transfer.CubeMismatch
import LambertDigits.Arithmetic.Model.Positions

/-!
# The genuine arithmetic first moment for common bilateral truncation

The source is the original two-stage residue-class sample. Signed offsets
use the zero extension at nonpositive arguments; no distributional
independence is introduced.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

def zeroExtendedCoefficient (u : ℕ → ℝ) (z : ℤ) : ℝ :=
  if 0 < z then u z.toNat else 0

theorem zeroExtendedCoefficient_nat (u : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    zeroExtendedCoefficient u (n : ℤ) = u n := by
  unfold zeroExtendedCoefficient
  rw [if_pos (show (0 : ℤ) < n by exact_mod_cast hn), Int.toNat_natCast]

theorem zeroExtendedCoefficient_sub (u : ℕ → ℝ) {m j : ℕ} (hj : j < m) :
    zeroExtendedCoefficient u ((m : ℤ) - j) = u (m - j) := by
  have hpos : (0 : ℤ) < (m : ℤ) - j := by omega
  unfold zeroExtendedCoefficient
  rw [if_pos hpos]
  congr 1
  omega

theorem stronglyAdditiveCompanion_linear_bound {f : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (n : ℕ) (hn : 1 ≤ n) :
    |(LambertDigits.Averages.stronglyAdditiveCompanion f n : ℝ)| ≤ C * n := by
  apply LambertDigits.Averages.IsArithmeticAdditive.abs_le_mul_self
    (LambertDigits.Averages.stronglyAdditiveCompanion_isArithmeticAdditive f) hC
    (fun p k hp hk => ?_) (by omega)
  rw [LambertDigits.Averages.stronglyAdditiveCompanion_prime_pow f hp hk]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact (hbound p hp).trans (by nlinarith)

/-- Restricting to positive signed arguments preserves the original ceiling
fiber bound. The extension by zero is essential at negative arguments. -/
theorem card_positive_shiftedCeilingFibre_le (T : Finset ℕ) {d : ℕ}
    (hd : 0 < d) (j : ℤ) (m : ℕ) :
    ((T.filter (fun n => 0 < (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)).filter
      (fun n => ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j).toNat = m)).card ≤ d := by
  let U := (T.filter (fun n => 0 < (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)).filter
    (fun n => ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j).toNat = m)
  by_cases hU : U.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hU
    have hsub : U ⊆ T.filter (fun n => LambertDigits.Arithmetic.Model.coverIndex d n = LambertDigits.Arithmetic.Model.coverIndex d n₀) := by
      intro n hn
      obtain ⟨⟨hnT, hnpos⟩, hnm⟩ := mem_filter.mp hn |>.imp_left mem_filter.mp
      obtain ⟨⟨_, hn₀pos⟩, hn₀m⟩ := mem_filter.mp hn₀ |>.imp_left mem_filter.mp
      refine mem_filter.mpr ⟨hnT, ?_⟩
      have hncast := Int.toNat_of_nonneg hnpos.le
      have hn₀cast := Int.toNat_of_nonneg hn₀pos.le
      omega
    exact (card_le_card hsub).trans (LambertDigits.Arithmetic.Model.card_cover_fiber_le T hd _)
  · have : U = ∅ := not_nonempty_iff_eq_empty.mp hU
    change U.card ≤ d
    rw [this]
    simp

/-- A general weighted prefix bound, with the precise source fibers. -/
theorem sum_zeroExtended_shift_le (T : Finset ℕ) {d X : ℕ} (hd : 0 < d)
    (j : ℤ) (u w : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ n ∈ T, w n ≤ a)
    (hupper : ∀ n ∈ T, 0 < (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j →
      ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j).toNat ≤ X) :
    ∑ n ∈ T, w n * |zeroExtendedCoefficient u ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)| ≤
      (d : ℝ) * a * ∑ m ∈ Icc 1 X, |u m| := by
  let U := T.filter (fun n => 0 < (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)
  let g : ℕ → ℕ := fun n => ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j).toNat
  have hmap : ∀ n ∈ U, g n ∈ Icc 1 X := by
    intro n hn
    obtain ⟨hnT, hnpos⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨by dsimp [g]; omega, hupper n hnT hnpos⟩
  have heq : (∑ n ∈ T, w n * |zeroExtendedCoefficient u ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)|) =
      ∑ n ∈ U, w n * |u (g n)| := by
    rw [show U = T.filter (fun n => 0 < (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j) from rfl,
      sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : 0 < (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j <;>
      simp [zeroExtendedCoefficient, hn, g]
  rw [heq, ← sum_fiberwise_of_maps_to hmap (fun n => w n * |u (g n)|), mul_sum]
  apply sum_le_sum
  intro m hm
  calc
    _ = (∑ n ∈ U.filter (fun n => g n = m), w n) * |u m| := by
      rw [sum_mul]
      apply sum_congr rfl
      intro n hn
      rw [(mem_filter.mp hn).2]
    _ ≤ ((U.filter (fun n => g n = m)).card : ℝ) * a * |u m| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        _ ≤ ∑ _n ∈ U.filter (fun n => g n = m), a :=
          sum_le_sum (fun n hn => hw n (mem_filter.mp (mem_filter.mp hn).1).1)
        _ = _ := by simp
    _ ≤ (d : ℝ) * a * |u m| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ ha
      exact_mod_cast card_positive_shiftedCeilingFibre_le T hd j m

theorem point_mass_le_two_div {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 4 * (Q : ℝ) ≤ N) (n : ℕ) : LambertDigits.Arithmetic.Model.pointMass N Q n ≤ 2 / N := by
  have hN0 : 0 < N := by
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hratio : 4 * (Q : ℝ) / N ≤ 1 := (div_le_one hN0).mpr hN
  exact (LambertDigits.Arithmetic.Model.point_mass_le hQ hN).trans
    (div_le_div_of_nonneg_right (by linarith) hN0.le)

theorem shiftedCeiling_le_four_N {N : ℝ} {d n : ℕ} {j : ℤ}
    (hN : 1 ≤ N) (hd : 0 < d) (hn : n ∈ LambertDigits.Arithmetic.Model.sample N)
    (hj : (j : ℝ) ≤ N) (hpos : 0 < (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j) :
    ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j).toNat ≤ ⌊4 * N⌋₊ := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (n : ℝ) ≤ 2 * N :=
    (show (n : ℝ) ≤ ⌊2 * N⌋₊ from by exact_mod_cast (mem_Ioc.mp hn).2).trans
      (Nat.floor_le (by linarith))
  have hdiv : (n : ℝ) / d ≤ n :=
    div_le_self (Nat.cast_nonneg n) hdR
  have hceil := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) (by positivity : (0 : ℝ) ≤ d))
  change (LambertDigits.Arithmetic.Model.coverIndex d n : ℝ) < (n : ℝ) / d + 1 at hceil
  apply Nat.le_floor
  have hcast : ((((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j).toNat : ℕ) : ℝ) =
      (LambertDigits.Arithmetic.Model.coverIndex d n : ℝ) + j := by
    exact_mod_cast Int.toNat_of_nonneg hpos.le
  rw [hcast]
  linarith

/-- The real two-stage arithmetic source is a finite probability sample. -/
def arithmeticSourceSample (N : ℝ) (Q : ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) : LambertDigits.Averages.Sample ℕ where
  s := LambertDigits.Arithmetic.Model.sample N
  w := LambertDigits.Arithmetic.Model.pointMass N Q
  w_nonneg n _ := LambertDigits.Arithmetic.Model.point_mass_nonneg N Q n
  sum_w := LambertDigits.Arithmetic.Model.sum_point_mass hQ hN

/-- The exact O(C D A) moment claimed in the additive Pisot argument,
with its full pointwise scale and source hypotheses exposed. -/
theorem active_source_shift_moment_le {f : ℕ → ℤ} {C Y : ℝ} {d : ℕ} {j : ℤ}
    (hC : 0 ≤ C) (hY : 1 ≤ Y) (hd : 0 < d) (hdD : d ≤ activeD f Y)
    (hQ : 4 * (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤ activeN f Y)
    (hj : |(j : ℝ)| ≤ activeN f Y)
    (hprefix : ∑ m ∈ Icc 1 ⌊4 * activeN f Y⌋₊,
      |(LambertDigits.Averages.stronglyAdditiveCompanion f m : ℝ)| ≤
        8 * C * activeN f Y * activeMass f Y) :
    ∑ n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y),
      LambertDigits.Arithmetic.Model.pointMass (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) n *
        |zeroExtendedCoefficient (fun m => (LambertDigits.Averages.stronglyAdditiveCompanion f m : ℝ))
          ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)| ≤
      16 * C * (activeD f Y : ℝ) * activeMass f Y := by
  have hN1 : 1 ≤ activeN f Y := hY.trans (y_le_active_n f (by linarith))
  have hN0 : 0 < activeN f Y := by linarith
  have hp := sum_zeroExtended_shift_le (LambertDigits.Arithmetic.Model.sample (activeN f Y)) hd j
    (fun m => (LambertDigits.Averages.stronglyAdditiveCompanion f m : ℝ))
    (LambertDigits.Arithmetic.Model.pointMass (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)))
    (a := 2 / activeN f Y) (by positivity)
    (fun n _ => point_mass_le_two_div (LambertDigits.Foundations.Entropy.framework_modulus_pos _) hQ n)
    (fun n hn hpos => shiftedCeiling_le_four_N hN1 hd hn (abs_le.mp hj).2 hpos)
  calc
    _ ≤ (d : ℝ) * (2 / activeN f Y) *
        ∑ m ∈ Icc 1 ⌊4 * activeN f Y⌋₊,
          |(LambertDigits.Averages.stronglyAdditiveCompanion f m : ℝ)| := hp
    _ ≤ (d : ℝ) * (2 / activeN f Y) *
        (8 * C * activeN f Y * activeMass f Y) :=
      mul_le_mul_of_nonneg_left hprefix (by positivity)
    _ = 16 * C * (d : ℝ) * activeMass f Y := by field_simp; ring
    _ ≤ _ := by
      have hdR : (d : ℝ) ≤ activeD f Y := by exact_mod_cast hdD
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdR (by positivity))
        (le_trans (by norm_num) (active_mass_ge_two f Y))

#print axioms active_source_shift_moment_le

/-- Uniformity in the actual dilation and in every allowed signed offset. -/
theorem eventually_active_source_shift_moment_le {f : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ d : ℕ, 0 < d → d ≤ activeD f Y →
      ∀ j : ℤ, |(j : ℝ)| ≤ activeN f Y →
      ∑ n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y),
        LambertDigits.Arithmetic.Model.pointMass (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) n *
          |zeroExtendedCoefficient (fun m => (LambertDigits.Averages.stronglyAdditiveCompanion f m : ℝ))
            ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)| ≤
        16 * C * (activeD f Y : ℝ) * activeMass f Y := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_four_active_modulus_le hdiv,
    eventually_sum_abs_companion_four_N_le hC hbound hdiv] with Y hY hQ hp
  intro d hd hdD j hj
  exact active_source_shift_moment_le hC hY hd hdD hQ hj hp

#print axioms eventually_active_source_shift_moment_le

theorem actual_ceiling_lt_four_Y_add_one {f : ℕ → ℤ} {Y : ℝ} {d n : ℕ}
    (hY : 0 ≤ Y) (hd : d ∈ LambertDigits.Foundations.Entropy.dilations (activeD f Y))
    (hn : n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y)) :
    (LambertDigits.Arithmetic.Model.coverIndex d n : ℝ) < 4 * Y + 1 := by
  have hd0 := LambertDigits.Foundations.Entropy.dilatation_pos hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hD2 : activeD f Y ≤ 2 * d := by
    have hmem := (mem_Ioc.mp hd).1
    omega
  have hD2R : (activeD f Y : ℝ) ≤ 2 * d := by exact_mod_cast hD2
  have hnR : (n : ℝ) ≤ 2 * activeN f Y :=
    (show (n : ℝ) ≤ ⌊2 * activeN f Y⌋₊ from by exact_mod_cast (mem_Ioc.mp hn).2).trans
      (Nat.floor_le (by unfold activeN; positivity))
  have hdiv : (n : ℝ) / d ≤ 4 * Y := by
    apply (div_le_iff₀ hdR).mpr
    have hm := mul_le_mul_of_nonneg_right hD2R hY
    dsimp [activeN] at hnR
    nlinarith
  have hceil := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hdR.le)
  change (LambertDigits.Arithmetic.Model.coverIndex d n : ℝ) < (n : ℝ) / d + 1 at hceil
  linarith

theorem eventually_commonCut_source_bounds {f : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      2 * activeEll f Y ≤ ⌊activeN f Y⌋₊ ∧
      ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (activeD f Y),
        ∀ n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y),
          LambertDigits.Arithmetic.Model.coverIndex d n ≤ ⌊activeN f Y⌋₊ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (active_d_tendsto hdiv).eventually_ge_atTop 5,
    eventually_active_length_le_mass hc hdiv,
    eventually_active_mass_le_y f] with Y hY hD hlen hA
  have hD5 : (5 : ℝ) ≤ activeD f Y := by exact_mod_cast hD
  have hell : (activeEll f Y : ℝ) ≤ Y := by
    have hlen' : (activeEll f Y : ℝ) ≤ activeMass f Y := by
      push_cast at hlen
      linarith [Nat.cast_nonneg (α := ℝ) (activeH f c Y)]
    exact hlen'.trans hA
  constructor
  · apply Nat.le_floor
    push_cast
    dsimp [activeN]
    nlinarith
  · intro d hd n hn
    apply Nat.le_floor
    have hm := actual_ceiling_lt_four_Y_add_one (by linarith : 0 ≤ Y) hd hn
    dsimp [activeN]
    nlinarith

theorem actual_ceiling_gt_Y {f : ℕ → ℤ} {Y : ℝ} {d n : ℕ}
    (hY : 0 ≤ Y) (hd : d ∈ LambertDigits.Foundations.Entropy.dilations (activeD f Y))
    (hn : n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y)) :
    Y < (LambertDigits.Arithmetic.Model.coverIndex d n : ℝ) := by
  have hd0 := LambertDigits.Foundations.Entropy.dilatation_pos hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdD : (d : ℝ) ≤ activeD f Y := by exact_mod_cast LambertDigits.Foundations.Entropy.dilatation_le hd
  have hnR : activeN f Y < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hn).1
  have hlo : Y < (n : ℝ) / d := by
    apply (lt_div_iff₀ hdR).mpr
    have hm := mul_le_mul_of_nonneg_left hdD hY
    dsimp [activeN] at hnR
    nlinarith
  exact hlo.trans_le (Nat.le_ceil _)

theorem eventually_commonCut_rectangular {f : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (activeD f Y),
      ∀ n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y),
        activeH f c Y < LambertDigits.Arithmetic.Model.coverIndex d n := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_active_length_le_mass hc hdiv, eventually_active_mass_le_y f]
    with Y hY hlen hA
  intro d hd n hn
  have hH : (activeH f c Y : ℝ) ≤ Y := by
    push_cast at hlen
    linarith [Nat.cast_nonneg (α := ℝ) (activeEll f Y),
      Nat.cast_nonneg (α := ℝ) (activeH f c Y)]
  have hm := hH.trans_lt (actual_ceiling_gt_Y hY hd hn)
  exact_mod_cast hm

end LambertDigits.Pisot.Transfer
