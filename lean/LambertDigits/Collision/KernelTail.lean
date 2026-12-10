import LambertDigits.Collision.KernelDecay
import LambertDigits.Collision.KernelGrid

/-!
# The absolute kernel tail outside the gaps `1,...,H`

If the center lies in `[-H/2,H/2]`,
the entire two sided tail series costs at most `C*L/H`.
The probability bound for the complementary event is separate
and uses the second Poisson moment.
-/

noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology BigOperators

namespace LambertDigits.Collision

theorem inverseSquareProfile_tail_summable {L : ℝ} (hL : 0 < L) (H : ℕ) :
    Summable (fun n : ℕ => inverseSquareProfile L (H + n + 1 : ℕ)) := by
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (summable_nat_add_iff (H + 1)).mpr (inverseSquareProfile_nat_summable hL)

theorem inverseSquareProfile_tsum_tail_le {L : ℝ} (hL : 0 < L) (H : ℕ) :
    (∑' n : ℕ, inverseSquareProfile L (H + n + 1 : ℕ)) ≤
      L ^ 2 / ((H : ℝ) + L) := by
  have hanti : AntitoneOn (inverseSquareProfile L) (Ici (H : ℝ)) :=
    (inverseSquareProfile_antitone hL).mono (Ici_subset_Ici.mpr (Nat.cast_nonneg H))
  have h := AntitoneOn.tsum_comp_add_le_integral H hanti
    (inverseSquareProfile_integrable hL (Nat.cast_nonneg H))
    (fun x hx => inverseSquareProfile_nonneg L x)
  rw [inverseSquareProfile_integral hL (Nat.cast_nonneg H)] at h
  simpa only [Nat.add_comm H] using h

theorem gridProfile_large_gap_le {L H J b : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (hJ : |J| ≤ H / 2) (hb : H ≤ b) :
    gridProfile L (J - b) ≤ inverseSquareProfile (2 * L) b := by
  have hb0 : 0 ≤ b := hH.trans hb
  have htri : b ≤ |J - b| + |J| := by
    calc
      b = |b| := (abs_of_nonneg hb0).symm
      _ = |(b - J) + J| := by rw [sub_add_cancel]
      _ ≤ |b - J| + |J| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm]
  have hhalf : b / 2 ≤ |J - b| := by linarith
  have hdiv : b / (2 * L) ≤ |J - b| / L := by
    simpa only [div_div] using div_le_div_of_nonneg_right hhalf hL.le
  have hbase : 1 + b / (2 * L) ≤ 1 + |J - b| / L := by linarith
  unfold gridProfile inverseSquareProfile
  exact one_div_le_one_div_of_le (pow_pos (by positivity : 0 < 1 + b / (2 * L)) 2)
    (pow_le_pow_left₀ (by positivity) hbase 2)

def kernelTailTerm (L J : ℝ) (H n : ℕ) : ℝ :=
  ‖kernel L (J - (H + n + 1 : ℕ))‖ + ‖kernel L (J + (H + n + 1 : ℕ))‖

theorem kernelTailTerm_nonneg (L J : ℝ) (H n : ℕ) : 0 ≤ kernelTailTerm L J H n := by
  unfold kernelTailTerm
  positivity

theorem kernel_absolute_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ H : ℕ, 1 ≤ H → ∀ J : ℝ,
      |J| ≤ (H : ℝ) / 2 →
      Summable (kernelTailTerm L J H) ∧
        (∑' n : ℕ, kernelTailTerm L J H n) ≤ C * L / (H : ℝ) := by
  obtain ⟨C, hC, hdecay⟩ := kernel_polynomial_decay 2
  refine ⟨8 * C, by positivity, ?_⟩
  intro L hL H hH J hJ
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH)
  have hLp : 0 < 2 * L := by positivity
  have hpoint (n : ℕ) : kernelTailTerm L J H n ≤
      (2 * C / L) * inverseSquareProfile (2 * L) (H + n + 1 : ℕ) := by
    let b : ℝ := (H + n + 1 : ℕ)
    have hb : (H : ℝ) ≤ b := by
      dsimp [b]
      exact_mod_cast (show H ≤ H + n + 1 by omega)
    have hk (T : ℝ) (hT : |T| ≤ (H : ℝ) / 2) :
        ‖kernel L (T - b)‖ ≤ (C / L) * inverseSquareProfile (2 * L) b := by
      calc
        _ ≤ (C / L) * gridProfile L (T - b) := by
          simpa only [gridProfile, inverseSquareProfile, div_eq_mul_inv, one_mul] using
            hdecay L hL (T - b)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (gridProfile_large_gap_le hL (Nat.cast_nonneg H) hT hb) (by positivity)
    have hm := hk J hJ
    have hp := hk (-J) (by simpa only [abs_neg] using hJ)
    have he : kernel L (J + b) = kernel L (-J - b) := by
      rw [show J + b = -(-J - b) by ring, kernel_even]
    unfold kernelTailTerm
    change ‖kernel L (J - b)‖ + ‖kernel L (J + b)‖ ≤ _
    rw [he]
    calc
      _ ≤ (C / L) * inverseSquareProfile (2 * L) b +
          (C / L) * inverseSquareProfile (2 * L) b := add_le_add hm hp
      _ = _ := by ring
  have hdom : Summable (fun n : ℕ =>
      (2 * C / L) * inverseSquareProfile (2 * L) (H + n + 1 : ℕ)) :=
    (inverseSquareProfile_tail_summable hLp H).mul_left _
  have hs : Summable (kernelTailTerm L J H) :=
    Summable.of_nonneg_of_le (kernelTailTerm_nonneg L J H) hpoint hdom
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, (2 * C / L) * inverseSquareProfile (2 * L) (H + n + 1 : ℕ) :=
      hs.tsum_le_tsum hpoint hdom
    _ = (2 * C / L) * ∑' n : ℕ, inverseSquareProfile (2 * L) (H + n + 1 : ℕ) :=
      tsum_mul_left
    _ ≤ (2 * C / L) * ((2 * L) ^ 2 / ((H : ℝ) + 2 * L)) :=
      mul_le_mul_of_nonneg_left (inverseSquareProfile_tsum_tail_le hLp H) (by positivity)
    _ = (8 * C) * L / ((H : ℝ) + 2 * L) := by field_simp; ring
    _ ≤ (8 * C) * L / (H : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hHpos (by linarith)

#print axioms kernel_absolute_tail_bound

end LambertDigits.Collision
