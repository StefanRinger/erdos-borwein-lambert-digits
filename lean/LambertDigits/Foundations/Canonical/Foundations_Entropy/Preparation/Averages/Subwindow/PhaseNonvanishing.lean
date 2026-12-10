import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.DivisorPolynomial
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.PhaseMass

/-! # Small nonzero subwindow coefficients

Lemma needs a nonzero coefficient small enough to avoid an integer phase.
Choose any nonzero positional polynomial `C̃_d₀`. Along `r+s=d₀k` with
`k≡1 mod L`, the remaining terms are precisely the divisors of `d₀`. The
resulting polynomial has a nonzero linear coefficient. This avoids choosing
an auxiliary large prime and proves arbitrarily small nonzero coefficients.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- The integers `1+Ln` are coprime to `L`.
-/
theorem coprime_one_add_mul (L n : ℕ) : Nat.Coprime (1 + L * n) L := by
  simpa only [Nat.mul_comm] using
    (Nat.coprime_add_mul_right_left 1 L n).mpr (Nat.coprime_one_left L)

/-- Every allowed dilation cancels from a coprime multiplier, so a selected
far shift sees exactly the divisors of `d₀`.
-/
theorem subwindow_divisor_selected_iff {D L : ℕ} (d d₀ : Fin D) (k : ℕ)
    (hdL : d.val + 1 ∣ L) (hkL : Nat.Coprime k L) (r s : ℤ)
    (hrs : r + s = (((d₀.val + 1) * k : ℕ) : ℤ)) :
    (d.val + 1 : ℤ) ∣ r + s ↔ d.val + 1 ∣ d₀.val + 1 := by
  rw [hrs]
  have hcop : Nat.Coprime (d.val + 1) k := hkL.symm.of_dvd_left hdL
  simpa only [Nat.cast_add, Nat.cast_one] using
    (Int.natCast_dvd_natCast (m := d.val + 1) (n := (d₀.val + 1) * k)).trans
      hcop.dvd_mul_right

/-- The selected exponential weight is an ordinary integer power of `B^-k`.
-/
theorem selected_rpow_eq_pow {B : ℝ} (hB : 0 < B) {d n : ℕ}
    (hd : 0 < d) (hdiv : d ∣ n) (k : ℕ) :
    B ^ (-((n * k : ℕ) : ℝ) / d) = (B ^ (-(k : ℝ))) ^ (n / d) := by
  rw [← Real.rpow_mul_natCast hB.le]
  congr 1
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Nat.cast_div hdiv hd0, Nat.cast_mul]
  ring

/-- The actual far coefficient on a selected shift is exactly the divisor
polynomial with nonzero linear coefficient.
-/
theorem subwindowPhaseCoefficient_selected {D W ℓ B L : ℕ} (hB : 0 < B)
    (hℓ : 1 ≤ ℓ) (s : ℤ) (a : SubwindowCorner D W ℓ → ℤ)
    (hdL : ∀ d : Fin D, d.val + 1 ∣ L) (d₀ : Fin D) (k r : ℕ)
    (hkL : Nat.Coprime k L) (hr : W ≤ r)
    (hrs : (r : ℤ) + s = (((d₀.val + 1) * k : ℕ) : ℤ)) :
    subwindowPhaseCoefficient (B : ℝ) s a r =
      divisorPhaseValue (subwindowPhaseLeading B s a) d₀ ((B : ℝ) ^ (-(k : ℝ))) := by
  rw [subwindowPhaseCoefficient_tail hB hℓ s a r hr]
  unfold divisorPhaseValue
  apply sum_congr rfl
  intro d _
  simp only [subwindow_divisor_selected_iff d d₀ k (hdL d) hkL r s hrs]
  by_cases hd : d.val + 1 ∣ d₀.val + 1
  · simp only [hd, if_true, hrs, Int.cast_natCast]
    rw [selected_rpow_eq_pow (by exact_mod_cast hB) (Nat.succ_pos _) hd k]
    ring
  · simp [hd]

/-- Scaling by the positive lift factor preserves nonvanishing of the
positional polynomial.
-/
theorem subwindowPhaseLeading_ne_zero {D W ℓ B : ℕ} (hB : 0 < B) (s : ℤ)
    (a : SubwindowCorner D W ℓ → ℤ) (d : Fin D)
    (ha : subwindowPhasePolynomial B a d ≠ 0) : subwindowPhaseLeading B s a d ≠ 0 := by
  apply mul_ne_zero
  · exact (Real.rpow_pos_of_pos (by exact_mod_cast hB) _).ne'
  · exact_mod_cast ha

/-- The selected natural shift is beyond the horizon once its multiplier
index exceeds `|s|+W`.
-/
theorem selectedPhaseShift_bounds {D L : ℕ} (hL : 0 < L) (d₀ : Fin D)
    (s : ℤ) (W n : ℕ) (hn : s.natAbs + W ≤ n) :
    let r := ((((d₀.val + 1) * (1 + L * n) : ℕ) : ℤ) - s).toNat
    W ≤ r ∧ (r : ℤ) + s = (((d₀.val + 1) * (1 + L * n) : ℕ) : ℤ) := by
  dsimp only
  have hk : n ≤ 1 + L * n := (Nat.le_mul_of_pos_left n hL).trans (Nat.le_add_left _ _)
  have hd : 1 + L * n ≤ (d₀.val + 1) * (1 + L * n) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hbig : (s.natAbs : ℤ) + W ≤ ((d₀.val + 1) * (1 + L * n) : ℕ) := by
    exact_mod_cast hn.trans (hk.trans hd)
  have hW : (W : ℤ) ≤ (((d₀.val + 1) * (1 + L * n) : ℕ) : ℤ) - s := by
    linarith [Int.le_natAbs (a := s)]
  have hr0 : 0 ≤ (((d₀.val + 1) * (1 + L * n) : ℕ) : ℤ) - s :=
    (Nat.cast_nonneg W).trans hW
  constructor
  · have h := hW.trans_eq (Int.toNat_of_nonneg hr0).symm
    exact_mod_cast h
  · rw [Int.toNat_of_nonneg hr0]
    ring

/-- Every nonzero resonance polynomial produces arbitrarily small nonzero
actual subwindow coefficients. All assumptions on `L` are arithmetic divisibility;
no analytic constant depends on `L`.
-/
theorem exists_small_nonzero_subwindowPhaseCoefficient {D W ℓ B L : ℕ}
    (hB : 2 ≤ B) (hℓ : 1 ≤ ℓ) (hL : 0 < L) (hdL : ∀ d : Fin D, d.val + 1 ∣ L)
    (s : ℤ) (a : SubwindowCorner D W ℓ → ℤ) (d₀ : Fin D)
    (ha : subwindowPhasePolynomial B a d₀ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, W ≤ r ∧ subwindowPhaseCoefficient (B : ℝ) s a r ≠ 0 ∧
      |subwindowPhaseCoefficient (B : ℝ) s a r| < ε := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0 : ℝ) < B := by linarith
  let k : ℕ → ℕ := fun n => 1 + L * n
  let x : ℕ → ℝ := fun n => (B : ℝ)⁻¹ ^ k n
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono
    (fun n => (Nat.le_mul_of_pos_left n hL).trans (Nat.le_add_left _ _)) tendsto_id
  have hx : Tendsto x atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (B : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hB1)).comp hk
  have hxne (n : ℕ) : x n ≠ 0 := pow_ne_zero _ (inv_ne_zero hB0.ne')
  have hlead := subwindowPhaseLeading_ne_zero (by omega : 0 < B) s a d₀ ha
  obtain ⟨hne, ht⟩ := divisorPhaseValue_eventually_ne_zero_and_tendsto
    (subwindowPhaseLeading B s a) d₀ hlead x hx hxne
  have hsmall := ht.abs.eventually_lt_const (by simpa only [abs_zero] using hε)
  obtain ⟨n, hn, hne, hsmall⟩ :=
    ((eventually_ge_atTop (s.natAbs + W)).and (hne.and hsmall)).exists
  let r := ((((d₀.val + 1) * k n : ℕ) : ℤ) - s).toNat
  obtain ⟨hr, hrs⟩ := selectedPhaseShift_bounds hL d₀ s W n hn
  have heq : subwindowPhaseCoefficient (B : ℝ) s a r =
      divisorPhaseValue (subwindowPhaseLeading B s a) d₀ (x n) := by
    rw [subwindowPhaseCoefficient_selected (by omega : 0 < B) hℓ s a hdL d₀ (k n) r
      (coprime_one_add_mul L n) hr hrs]
    simp only [Real.rpow_neg hB0.le, Real.rpow_natCast, ← inv_pow, x]
  exact ⟨r, hr, heq ▸ hne, heq ▸ hsmall⟩

end LambertDigits.Averages
