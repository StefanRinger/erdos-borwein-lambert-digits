import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.GeometricTails

/-!
# Far-field bounds from the uniform remainder variance

The variance estimate handles shifts up to `sqrt N / 10`. Beyond that range,
linear growth suffices: the geometric weights make the remaining tail vanish.
This avoids a separate logarithmic bound for the additive function.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The absolute contribution of a finite prime set is at most `M |n|` for
every nonzero integer (Proposition, remote tail).
-/
theorem abs_primeDivisorSum_le_mul_natAbs (P : Finset ℕ) (c : ℕ → ℝ) (n : ℤ)
    {M : ℝ} (hM : 0 ≤ M) (hn : n ≠ 0) (hP : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ P, |c p| ≤ M) : |primeDivisorSum P c n| ≤ M * n.natAbs := by
  let Q : Finset ℕ := P.filter fun p => (p : ℤ) ∣ n
  have hsub : Q ⊆ Icc 1 n.natAbs := by
    intro p hp
    obtain ⟨hp, hdvd⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(hP p hp).one_lt.le,
      Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hdvd)⟩
  have hcard : Q.card ≤ n.natAbs := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  have heq : primeDivisorSum P c n = ∑ p ∈ Q, c p := by
    simp only [primeDivisorSum, Q, mul_ite, mul_one, mul_zero, sum_filter]
  rw [heq]
  calc |∑ p ∈ Q, c p| ≤ ∑ p ∈ Q, |c p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ Q, M := sum_le_sum fun p hp => hc p (mem_filter.mp hp).1
    _ = M * Q.card := by simp [mul_comm]
    _ ≤ M * n.natAbs :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hM

/-- A coarse bound sufficient for the remote remainder tail: `|R(n)|≤2M|n|`.
The constant is independent of the cutoff and the progression.
-/
theorem abs_arithmeticRemainder_le {f : ℕ → ℤ} (hf : IsCompletelyAdditive f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : PrimeBound f M) (L : ℕ) (y : ℝ) (n : ℤ)
    (hn : n ≠ 0) : |arithmeticRemainder f L y n| ≤ 2 * M * n.natAbs := by
  have ha := IsArithmeticAdditive.abs_le_mul_self hf.isArithmeticAdditive hM
    (hf.primePowerBound hfM)
    (Int.natAbs_ne_zero.mpr hn)
  have hp := abs_primeDivisorSum_le_mul_natAbs
    ((⌊y⌋₊).primesLE.filter fun p => ¬ p ∣ L) (fun p => (f p : ℝ)) n hM hn
    (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    (fun p hp => hfM p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
  exact (abs_sub _ _).trans (by linarith)

/-- Corner shifts are bounded above by the window length plus their dilated
tail index (the relevant section).
-/
theorem cornerShift_le_window_add {D W ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (j : ℕ) :
    cornerShift c s j ≤ (W : ℤ) + D * (j + 1 : ℕ) := by
  have hb := cornerBase_lt_window hℓ c s
  have hd : (c.divisor : ℤ) ≤ D := by exact_mod_cast c.divisor_le
  have hj : (0 : ℤ) ≤ (j + 1 : ℕ) := by positivity
  dsimp only [cornerShift]
  nlinarith

/-- The remote centered remainder cost is bounded by a linear function of
`N` and the geometric tail index.
-/
theorem mean_abs_centered_cornerRemainder_le {D W ℓ : ℕ} (S : Sample ℤ)
    {f : ℕ → ℤ} (hf : IsCompletelyAdditive f) {M N : ℝ} (hM : 0 ≤ M)
    (hfM : PrimeBound f M) (L : ℕ) (y : ℝ) (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (j : ℕ)
    (hn : ∀ n ∈ S.s, 0 ≤ n) (hsize : ∀ n ∈ S.s, (n : ℝ) ≤ 2 * N) :
    S.mean (fun n => |arithmeticRemainder f L y (n + cornerShift c s j) -
      S.mean (fun n => arithmeticRemainder f L y (n + cornerShift c s j))|) ≤
      4 * M * (2 * N + W + D * (j + 1 : ℕ)) := by
  have hpoint : ∀ n ∈ S.s, |arithmeticRemainder f L y (n + cornerShift c s j)| ≤
      2 * M * (2 * N + W + D * (j + 1 : ℕ)) := by
    intro n hn'
    have hpos : 0 < n + cornerShift c s j := by
      have := cornerShift_pos c s j
      linarith [hn n hn']
    have hnat : ((n + cornerShift c s j).natAbs : ℤ) = n + cornerShift c s j := by
      rw [Int.natCast_natAbs, abs_of_nonneg hpos.le]
    have hbound : ((n + cornerShift c s j).natAbs : ℝ) ≤
        2 * N + W + D * (j + 1 : ℕ) := by
      have hnat' : ((n + cornerShift c s j).natAbs : ℝ) =
          (n : ℝ) + cornerShift c s j := by
        simpa only [Int.cast_natCast, Int.cast_add] using
          congrArg (fun z : ℤ => (z : ℝ)) hnat
      have hs' : (cornerShift c s j : ℝ) ≤ (W : ℝ) + D * (j + 1 : ℕ) := by
        exact_mod_cast cornerShift_le_window_add hℓ c s j
      rw [hnat']
      linarith [hsize n hn']
    exact (abs_arithmeticRemainder_le hf hM hfM L y _ hpos.ne').trans
      (mul_le_mul_of_nonneg_left hbound (by positivity))
  have hmean := S.mean_mono hpoint
  rw [S.mean_const] at hmean
  have hcenter := S.mean_abs_centered_le_two_mul
    (fun n => arithmeticRemainder f L y (n + cornerShift c s j))
  linarith

/-- A corner beyond `W+Dk` has tail index at least `k`, uniformly over the
corner dilation `d≤D`.
-/
theorem cornerShift_gt_horizon_index {D W ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (j k : ℕ)
    (hfar : (W + D * k : ℕ) < cornerShift c s j) : k ≤ j := by
  have h := cornerShift_far_of_gt hℓ c s j (D * k) hfar
  have hD : 0 < D := c.divisor_pos.trans_le c.divisor_le
  have hmul : c.divisor * (j + 1) ≤ D * (j + 1) :=
    Nat.mul_le_mul_right (j + 1) c.divisor_le
  have hk : D * k < D * (j + 1) := h.trans_le hmul
  exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hD).mp hk)

/-- A shift outside the variance range forces the fixed quadratic majorant
to dominate `N` (Proposition, remote field).
-/
theorem le_remote_square_of_shift {D W ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (j : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (hremote : sqrt N / 10 < (cornerShift c s j : ℝ)) :
    N ≤ 100 * ((W : ℝ) + D * (j + 1 : ℕ)) ^ 2 := by
  have hshift : (cornerShift c s j : ℝ) ≤ (W : ℝ) + D * (j + 1 : ℕ) := by
    exact_mod_cast cornerShift_le_window_add hℓ c s j
  have hs : 0 ≤ sqrt N := sqrt_nonneg N
  have hA : 0 ≤ (W : ℝ) + D * (j + 1 : ℕ) := by positivity
  have hsq := sq_sqrt hN
  have hmul : sqrt N ≤ 10 * ((W : ℝ) + D * (j + 1 : ℕ)) := by linarith
  nlinarith [sq_nonneg (10 * ((W : ℝ) + D * (j + 1 : ℕ)) - sqrt N)]

/-- Pointwise geometric majorant splitting moderate and remote far shifts.
-/
theorem cornerFarCost_le {B D W ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (j k : ℕ) {M N V X : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hlocal : (cornerShift c s j : ℝ) ≤ sqrt N / 10 → X ≤ sqrt V)
    (hglobal : X ≤ 4 * M * (2 * N + W + D * (j + 1 : ℕ))) :
    (if (W + D * k : ℕ) < cornerShift c s j then X / (B : ℝ) ^ (j + 1) else 0) ≤
      (if k ≤ j then sqrt V / (B : ℝ) ^ (j + 1) else 0) +
        (if sqrt N / 10 < (W : ℝ) + D * (j + 1 : ℕ) then
          remoteMajorant B W D M j else 0) := by
  have hm : 0 ≤ (if k ≤ j then sqrt V / (B : ℝ) ^ (j + 1) else 0) := by
    split_ifs <;> positivity
  have hr : 0 ≤ (if sqrt N / 10 < (W : ℝ) + D * (j + 1 : ℕ) then
      remoteMajorant B W D M j else 0) := by
    split_ifs
    · exact remoteMajorant_nonneg B W D hM j
    · exact le_rfl
  by_cases hfar : (W + D * k : ℕ) < cornerShift c s j
  · rw [if_pos hfar]
    by_cases hnear : (cornerShift c s j : ℝ) ≤ sqrt N / 10
    · rw [if_pos (cornerShift_gt_horizon_index hℓ c s j k hfar)]
      exact (div_le_div_of_nonneg_right (hlocal hnear) (by positivity)).trans
        (le_add_of_nonneg_right hr)
    · have hremote := lt_of_not_ge hnear
      have hshift : (cornerShift c s j : ℝ) ≤ (W : ℝ) + D * (j + 1 : ℕ) := by
        exact_mod_cast cornerShift_le_window_add hℓ c s j
      rw [if_pos (hremote.trans_le hshift)]
      have hquad := le_remote_square_of_shift hℓ c s j hN hremote
      have hX : X ≤ 4 * M * (200 * ((W : ℝ) + D * (j + 1 : ℕ)) ^ 2 +
          ((W : ℝ) + D * (j + 1 : ℕ))) := by
        refine hglobal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith
      exact (div_le_div_of_nonneg_right hX (by positivity)).trans
        (le_add_of_nonneg_left hm)
  · rw [if_neg hfar]
    exact add_nonneg hm hr

/-- Summing the far-field cost gives `sqrt V/B^k + o_N(1)`, with an explicit
uniform remote budget. The later choice `k=D` uses the horizon `W+D²`.
-/
theorem tsum_cornerFarCost_le {B D W ℓ : ℕ} (hB : 2 ≤ B) (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (k : ℕ) (X : ℕ → ℝ) {M N V : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hX : ∀ j, 0 ≤ X j)
    (hlocal : ∀ j, (cornerShift c s j : ℝ) ≤ sqrt N / 10 → X j ≤ sqrt V)
    (hglobal : ∀ j, X j ≤ 4 * M * (2 * N + W + D * (j + 1 : ℕ))) :
    (∑' j : ℕ, if (W + D * k : ℕ) < cornerShift c s j then
      X j / (B : ℝ) ^ (j + 1) else 0) ≤
        sqrt V / (B : ℝ) ^ k + remoteTailBudget B W D M N := by
  have hm := (summable_select (fun j : ℕ => 1 / (B : ℝ) ^ (j + 1))
    (summable_one_div_base_pow hB) (fun j => k ≤ j)).mul_left (sqrt V)
  have hm' : Summable (fun j : ℕ => if k ≤ j then sqrt V / (B : ℝ) ^ (j + 1) else 0) :=
    hm.congr fun j => by split_ifs <;> simp [div_eq_mul_inv]
  have hr := summable_select _ (summable_remoteMajorant hB W D M)
    (fun j => sqrt N / 10 < (W : ℝ) + D * (j + 1 : ℕ))
  have hterm := fun j => cornerFarCost_le (B := B) hℓ c s j k hM hN (hlocal j) (hglobal j)
  have hs : Summable (fun j : ℕ => if (W + D * k : ℕ) < cornerShift c s j then
      X j / (B : ℝ) ^ (j + 1) else 0) := by
    apply Summable.of_nonneg_of_le _ hterm (hm'.add hr)
    intro j
    split_ifs
    · exact div_nonneg (hX j) (by positivity)
    · exact le_rfl
  refine (hs.tsum_le_tsum hterm (hm'.add hr)).trans ?_
  rw [hm'.tsum_add hr]
  have heq : (∑' j : ℕ, if k ≤ j then sqrt V / (B : ℝ) ^ (j + 1) else 0) =
      sqrt V * (∑' j : ℕ, if k ≤ j then 1 / (B : ℝ) ^ (j + 1) else 0) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    split_ifs <;> simp [div_eq_mul_inv]
  rw [heq]
  exact add_le_add (by simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (tsum_ge_baseWeight_le hB k) (sqrt_nonneg V)) le_rfl

/-- The centered arithmetic far remainder has the uniform bound
`sqrt V/B^k + remoteTailBudget(N)`. Only the single-shift variance bound up to
`sqrt N/10` is required. Taking `k=D` gives the admissible horizon `W+D²`
used in the simplified proof of Proposition.
-/
theorem mean_abs_cornerFarError_le_of_variance {B D W ℓ : ℕ} (hB : 2 ≤ B)
    (hℓ : 1 ≤ ℓ) (S : Sample ℤ) {f : ℕ → ℤ} (hf : IsCompletelyAdditive f)
    {M N V : ℝ} (hM : 0 ≤ M) (hfM : PrimeBound f M) (hN : 0 ≤ N)
    (L : ℕ) (y : ℝ) (c : SubwindowCorner D W ℓ) (s : ℤ) (k : ℕ)
    (hn : ∀ n ∈ S.s, 0 ≤ n) (hsize : ∀ n ∈ S.s, (n : ℝ) ≤ 2 * N)
    (hdiv : ∀ n ∈ S.s, (c.divisor : ℤ) ∣ n + residueLift c.divisor s)
    (hvar : ∀ r : ℤ, 1 ≤ r → (r : ℝ) ≤ sqrt N / 10 →
      S.variance (fun n => arithmeticRemainder f L y (n + r)) ≤ V) :
    S.mean (fun n => |cornerFarError S B f L y (W + D * k) c s n|) ≤
      sqrt V / (B : ℝ) ^ k + remoteTailBudget B W D M N := by
  have hs := IsArithmeticAdditive.summable_series hf.isArithmeticAdditive hM
    (hf.primePowerBound hfM) hB
  refine (mean_abs_cornerFarError_le S f L y (W + D * k) c s
    (fun n hn' => summable_cornerRemainderTail hB hf hs L y c s n
      (hn n hn') (hdiv n hn'))).trans ?_
  apply tsum_cornerFarCost_le hB hℓ c s k _ hM hN
  · intro j
    exact S.mean_nonneg _ (fun _ _ => abs_nonneg _)
  · intro j hj
    exact (S.mean_abs_centered_le_sqrt_variance _).trans
      (sqrt_le_sqrt (hvar _ (cornerShift_pos c s j) hj))
  · intro j
    exact mean_abs_centered_cornerRemainder_le S hf hM hfM L y hℓ c s j hn hsize

end LambertDigits.Averages
