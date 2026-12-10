import LambertDigits.Applications.Classical.PeriodicMean

/-! # Periodic means along positive prefixes and moving intervals

These adapters retain the actual period average and permit any fixed
nonnegative upper bound, as needed for finite divisor tails on a progression.
-/
noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Divisors

/-- The periodic prefix error with a general nonnegative upper bound. -/
theorem periodic_prefix_error_bound {L : ℕ} (hL : 0 < L)
    (f : ℕ → ℝ) (hp : Function.Periodic f L)
    {C : ℝ} (hC : 0 ≤ C) (hf0 : ∀ n, 0 ≤ f n) (hfC : ∀ n, f n ≤ C)
    (N : ℕ) :
    |(∑ n ∈ Icc 1 N, f n) - (N : ℝ) *
      ((∑ t ∈ range L, f t) / (L : ℝ))| ≤ (L : ℝ) * C := by
  by_cases hC0 : C = 0
  · have hf : ∀ n, f n = 0 := fun n => le_antisymm (hC0 ▸ hfC n) (hf0 n)
    simp [hf, hC0]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have he := LambertDigits.Arithmetic.Model.periodic_prefix_error hL (fun n => f n / C)
      (fun n => by change f (n + L) / C = f n / C; rw [hp n])
      (fun n => div_nonneg (hf0 n) hC)
      (fun n => (div_le_one hCpos).mpr (hfC n)) N
    have heq :
        (∑ n ∈ Icc 1 N, f n / C) - (N : ℝ) *
          LambertDigits.Arithmetic.Model.residueAverage L (fun n => f n / C) =
        ((∑ n ∈ Icc 1 N, f n) - (N : ℝ) *
          ((∑ t ∈ range L, f t) / (L : ℝ))) / C := by
      simp only [← sum_div, LambertDigits.Arithmetic.Model.residueAverage]
      ring
    rw [heq, abs_div, abs_of_pos hCpos] at he
    exact (div_le_iff₀ hCpos).mp he

/-- The actual positive Cesàro means converge to the complete period mean. -/
theorem periodic_cesaro_succ_tendsto {L : ℕ} (hL : 0 < L)
    (f : ℕ → ℝ) (hp : Function.Periodic f L)
    {C : ℝ} (hC : 0 ≤ C) (hf0 : ∀ n, 0 ≤ f n) (hfC : ∀ n, f n ≤ C) :
    Tendsto (fun T : ℕ => (∑ t ∈ range T, f (t + 1)) / (T : ℝ))
      atTop (𝓝 ((∑ t ∈ range L, f t) / (L : ℝ))) := by
  by_cases hC0 : C = 0
  · have hf : ∀ n, f n = 0 := fun n => le_antisymm (hC0 ▸ hfC n) (hf0 n)
    simpa only [hf, sum_const_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hlim := (LambertDigits.Applications.Classical.periodic_cesaro_succ_tendsto hL
      (fun n => f n / C) (fun n => by change f (n + L) / C = f n / C; rw [hp n])
      (fun n => div_nonneg (hf0 n) hC)
      (fun n => (div_le_one hCpos).mpr (hfC n))).mul_const C
    have heq (S : Finset ℕ) (u : ℕ → ℝ) (T : ℝ) :
        ((∑ t ∈ S, u t / C) / T) * C = (∑ t ∈ S, u t) / T := by
      rw [← sum_div]
      field_simp
    simpa only [heq] using hlim

/-- A moving positive interval is the shifted positive prefix. -/
theorem sum_moving_Icc_eq (f : ℕ → ℝ) (start T : ℕ) :
    (∑ n ∈ Icc (start + 1) (start + T), f n) =
      ∑ n ∈ Icc 1 T, f (n + start) := by
  have hs : Icc (start + 1) (start + T) = Ico (start + 1) (start + T + 1) := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hs, sum_Ico_eq_sum_range, LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one]
  have he : start + T + 1 - (start + 1) = T := by omega
  rw [he]
  apply sum_congr rfl
  intro n _
  congr 1
  omega

/-- The same period error is uniform over every moving interval. -/
theorem periodic_moving_interval_error {L : ℕ} (hL : 0 < L)
    (f : ℕ → ℝ) (hp : Function.Periodic f L)
    {C : ℝ} (hC : 0 ≤ C) (hf0 : ∀ n, 0 ≤ f n) (hfC : ∀ n, f n ≤ C)
    (start T : ℕ) :
    |(∑ n ∈ Icc (start + 1) (start + T), f n) - (T : ℝ) *
      ((∑ t ∈ range L, f t) / (L : ℝ))| ≤ (L : ℝ) * C := by
  have hps : Function.Periodic (fun n => f (n + start)) L := by
    intro n
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using hp (n + start)
  have he := periodic_prefix_error_bound hL (fun n => f (n + start))
    hps hC (fun n => hf0 _) (fun n => hfC _) T
  have hmean := LambertDigits.Arithmetic.Model.sum_periodic_block L f hp start
  rw [hmean] at he
  simpa only [sum_moving_Icc_eq] using he

/-- The normalized error is at most one period mass divided by length. -/
theorem periodic_moving_mean_error {L : ℕ} (hL : 0 < L)
    (f : ℕ → ℝ) (hp : Function.Periodic f L)
    {C : ℝ} (hC : 0 ≤ C) (hf0 : ∀ n, 0 ≤ f n) (hfC : ∀ n, f n ≤ C)
    (start : ℕ) {T : ℕ} (hT : 0 < T) :
    |(∑ n ∈ Icc (start + 1) (start + T), f n) / (T : ℝ) -
      ((∑ t ∈ range L, f t) / (L : ℝ))| ≤ (L : ℝ) * C / T := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have he := periodic_moving_interval_error hL f hp hC hf0 hfC start T
  have hid :
      (∑ n ∈ Icc (start + 1) (start + T), f n) / (T : ℝ) -
        ((∑ t ∈ range L, f t) / (L : ℝ)) =
      ((∑ n ∈ Icc (start + 1) (start + T), f n) - (T : ℝ) *
        ((∑ t ∈ range L, f t) / (L : ℝ))) / T := by
    field_simp
  rw [hid, abs_div, abs_of_pos hTr]
  exact div_le_div_of_nonneg_right he hTr.le

/-- Even an arbitrary moving start has the same periodic limiting mean. -/
theorem periodic_moving_cesaro_tendsto {L : ℕ} (hL : 0 < L)
    (f : ℕ → ℝ) (hp : Function.Periodic f L)
    {C : ℝ} (hC : 0 ≤ C) (hf0 : ∀ n, 0 ≤ f n) (hfC : ∀ n, f n ≤ C)
    (start : ℕ → ℕ) :
    Tendsto (fun T : ℕ =>
      (∑ n ∈ Icc (start T + 1) (start T + T), f n) / (T : ℝ))
      atTop (𝓝 ((∑ t ∈ range L, f t) / (L : ℝ))) := by
  have hbound : Tendsto (fun T : ℕ => (L : ℝ) * C / T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        ((L : ℝ) * C)
  have hdom : ∀ᶠ T : ℕ in atTop,
      |(∑ n ∈ Icc (start T + 1) (start T + T), f n) / (T : ℝ) -
        ((∑ t ∈ range L, f t) / (L : ℝ))| ≤ (L : ℝ) * C / T := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
    exact periodic_moving_mean_error hL f hp hC hf0 hfC (start T) hT
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using
    squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hdom hbound

#print axioms sum_moving_Icc_eq
#print axioms periodic_moving_interval_error
#print axioms periodic_moving_mean_error
#print axioms periodic_moving_cesaro_tendsto
#print axioms periodic_prefix_error_bound
#print axioms periodic_cesaro_succ_tendsto
end LambertDigits.Divisors
