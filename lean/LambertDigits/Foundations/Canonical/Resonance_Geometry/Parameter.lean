import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupplementEndpoints

/-! # Literal fixed parameters of Section

All definitions are total at the finitely many irrelevant initial scales.
The useful properties carry the paper's positive-parameter hypotheses.
The parameters are fixed in L before any N-limit is taken.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Resonance.Geometry
namespace Parameter

def delta (ε : ℝ) : ℝ := ε / 8

def padding (B : ℕ) (ε : ℝ) : ℕ :=
  ⌈Real.log (40 / delta ε) / Real.log (B : ℝ)⌉₊

def extendedLength (B : ℕ) (ε : ℝ) (L : ℕ) : ℕ := L + padding B ε

def threshold (B : ℕ) (ε : ℝ) : ℝ := (B : ℝ) ^ padding B ε / 4

def slope (ε : ℝ) (t r : ℕ) : ℝ := ε * (t : ℝ) / (8 * (r : ℝ))

def buffer (ε : ℝ) (t r L : ℕ) : ℕ := ⌊slope ε t r * (L : ℝ)⌋₊

def order (L : ℕ) : ℕ := L ^ 2

def level (L : ℕ) : ℕ := (order L) ^ 2

def theta (L : ℕ) : ℝ := 1 / (4 * (order L : ℝ))

def rho1 (ε : ℝ) (t r L : ℕ) : ℝ :=
  (Real.exp 1 * (1 + Real.log (level L : ℝ)) / (buffer ε t r L + 1)) ^
    (buffer ε t r L + 1)

def rho2 (L : ℕ) : ℝ := Real.exp (14 - (order L : ℝ) / 2)

def epsilon1 (L : ℕ) : ℝ :=
  4 * Real.exp (4 * (order L : ℝ)) * (Real.exp 1 / 30) ^ (60 * order L)

def eta (L : ℕ) : ℝ :=
  3 * Real.exp (-(2 * (order L : ℝ) - 2)) +
    3 * epsilon1 L * Real.exp ((order L : ℝ) / 10)

def beta (B : ℕ) (ε H : ℝ) (t r L : ℕ) : ℝ :=
  3 * ((extendedLength B ε L : ℝ) + (r : ℝ) / t * buffer ε t r L + 6) *
    (1 + H) * (rho1 ε t r L + rho2 L)

def error (B : ℕ) (ε H : ℝ) (t r L : ℕ) : ℝ := eta L + beta B ε H t r L

/-- The displayed site-window scale, with its fixed valid tail exponent. -/
def window (B : ℕ) (η : ℝ) (N : ℕ) : ℕ :=
  ⌈4 * LambertDigits.Resonance.ZeroBlocks.paperLogScale N / (η * Real.log (B : ℝ))⌉₊

def upperCutoff (L N : ℕ) : ℝ := (N : ℝ) ^ (1 / (level L : ℝ))

def primeCutoff (L N : ℕ) : ℕ := ⌊upperCutoff L N⌋₊

def rankinTilt (L N : ℕ) : ℝ := 2 / Real.log (upperCutoff L N)

theorem slope_pos {ε : ℝ} {t r : ℕ} (hε : 0 < ε) (ht : 0 < t) (hr : 0 < r) :
    0 < slope ε t r := by
  unfold slope
  positivity

theorem buffer_le {ε : ℝ} {t r : ℕ} (hε : 0 ≤ ε) (L : ℕ) :
    (buffer ε t r L : ℝ) ≤ slope ε t r * L := by
  unfold buffer
  apply Nat.floor_le
  unfold slope
  positivity

theorem slope_mul_lt_buffer_succ (ε : ℝ) (t r L : ℕ) :
    slope ε t r * (L : ℝ) < (buffer ε t r L : ℝ) + 1 := by
  exact Nat.lt_floor_add_one _

theorem buffer_identity (ε : ℝ) (t r L : ℕ) :
    buffer ε t r L = ⌊ε * (t : ℝ) * L / (8 * (r : ℝ))⌋₊ := by
  unfold buffer slope
  congr 1
  ring

theorem level_eq_fourth_power (L : ℕ) : level L = L ^ 4 := by
  unfold level order
  ring

theorem squared_sieve_level {L : ℕ} (hL : 22 ≤ L) :
    480 * order L + 16 ≤ level L := LambertDigits.Resonance.ZeroBlocks.squared_sieve_level hL

theorem epsilon1_nonneg (L : ℕ) : 0 ≤ epsilon1 L := by
  unfold epsilon1
  positivity

theorem epsilon1_le {L : ℕ} (hL : 1 ≤ L) :
    epsilon1 L ≤ Real.exp (-100 * (order L : ℝ)) := by
  have hk : 1 ≤ order L := by unfold order; nlinarith
  have hk0 : (order L : ℝ) ≠ 0 := by exact_mod_cast (by omega : order L ≠ 0)
  have he := LambertDigits.Resonance.ZeroBlocks.resonance_sieve_epsilon (k := order L)
    (m := 2 * order L) hk le_rfl
  have hid : LambertDigits.Sieve.RelativeSieve.sieveEpsilon (2 * order L) (60 * order L) =
      epsilon1 L := by
    unfold LambertDigits.Sieve.RelativeSieve.sieveEpsilon epsilon1
    push_cast
    have hr : Real.exp 1 * (2 * (order L : ℝ)) / (60 * (order L : ℝ)) =
        Real.exp 1 / 30 := by field_simp; ring
    rw [hr]
    congr 2
    ring
  rwa [hid] at he

theorem rho1_nonneg {ε : ℝ} {t r : ℕ} (L : ℕ) : 0 ≤ rho1 ε t r L := by
  unfold rho1
  have hlog : 0 ≤ Real.log (level L : ℝ) := Real.log_natCast_nonneg _
  positivity

theorem eta_nonneg (L : ℕ) : 0 ≤ eta L := by
  unfold eta
  exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num)
    (epsilon1_nonneg L)) (Real.exp_nonneg _))

theorem beta_nonneg {B t r L : ℕ} {ε H : ℝ} (hH : 0 ≤ H) :
    0 ≤ beta B ε H t r L := by
  unfold beta rho2
  exact mul_nonneg (by positivity) (add_nonneg (rho1_nonneg L) (Real.exp_nonneg _))

theorem error_nonneg {B t r L : ℕ} {ε H : ℝ} (hH : 0 ≤ H) :
    0 ≤ error B ε H t r L := add_nonneg (eta_nonneg L) (beta_nonneg hH)

theorem padding_budget {B : ℕ} {ε : ℝ} (hB : 2 ≤ B) (hε : 0 < ε) :
    40 / delta ε ≤ (B : ℝ) ^ padding B ε := by
  have hd : 0 < delta ε := by unfold delta; linarith
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hlB : 0 < Real.log (B : ℝ) := Real.log_pos hBr
  have hp := Nat.le_ceil (Real.log (40 / delta ε) / Real.log (B : ℝ))
  have hlog : Real.log (40 / delta ε) ≤
      (padding B ε : ℝ) * Real.log (B : ℝ) := by
    exact (div_le_iff₀ hlB).mp hp
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity : (0 : ℝ) < 40 / delta ε),
    Real.exp_nat_mul, Real.exp_log (by linarith : (0 : ℝ) < B)] at he
  exact he

theorem threshold_pos {B : ℕ} {ε : ℝ} (hB : 0 < B) : 0 < threshold B ε := by
  unfold threshold
  positivity

theorem threshold_budget {B : ℕ} {ε : ℝ} (hB : 2 ≤ B) (hε : 0 < ε) :
    (5 / delta ε) / threshold B ε ≤ 1 / 2 := by
  have hd : 0 < delta ε := by unfold delta; linarith
  have hBp : (0 : ℝ) < (B : ℝ) ^ padding B ε := by positivity
  have hh := (div_le_iff₀ hd).mp (padding_budget hB hε)
  unfold threshold
  apply (div_le_iff₀ (div_pos hBp (by norm_num))).mpr
  apply (div_le_iff₀ hd).mpr
  nlinarith

/-- The buffer consumes at most epsilon L / 8 in the averaged hit window. -/
theorem scaled_buffer_le {ε : ℝ} {t r : ℕ} (hε : 0 ≤ ε)
    (ht : 0 < t) (hr : 0 < r) (L : ℕ) :
    (r : ℝ) / t * buffer ε t r L ≤ delta ε * L := by
  have h := mul_le_mul_of_nonneg_left (buffer_le (t := t) (r := r) hε L)
    (show (0 : ℝ) ≤ (r : ℝ) / t by positivity)
  calc
    _ ≤ (r : ℝ) / t * (slope ε t r * L) := h
    _ = delta ε * L := by
      unfold slope delta
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      field_simp
      <;> ring

/-- The constant in the final exponential comparison does not depend on L. -/
def mainConstant (B : ℕ) (ε D H : ℝ) (t : ℕ) : ℝ :=
  (1 + delta ε) * (D * padding B ε + (1 + H) / t + 1)

def averagedHits (B : ℕ) (ε D H : ℝ) (t r L : ℕ) : ℝ :=
  D * ((extendedLength B ε L : ℝ) + (r : ℝ) / t * buffer ε t r L) +
    (1 + H) / t + 1

theorem main_exponent_bound {B t r L : ℕ} {ε D H : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 < t) (hr : 0 < r)
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    (1 + delta ε) * averagedHits B ε D H t r L ≤
      (D + ε / 3) * L + mainConstant B ε D H t := by
  have hδ : 0 ≤ delta ε := by unfold delta; positivity
  have hb := scaled_buffer_le hε.le ht hr L
  have hepssq : ε ^ 2 ≤ ε := by nlinarith
  have heps : (1 + delta ε) ^ 2 ≤ 1 + ε / 3 := by
    unfold delta
    nlinarith
  have hcoef : D * (1 + delta ε) ^ 2 ≤ D + ε / 3 := by
    have hp := mul_le_mul_of_nonneg_left heps hD0
    have hDε := mul_le_mul_of_nonneg_right hD1 (show 0 ≤ ε / 3 by positivity)
    nlinarith
  have hcoefL := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  unfold averagedHits mainConstant extendedLength
  push_cast
  calc
    _ ≤ (1 + delta ε) * (D * ((L : ℝ) + padding B ε + delta ε * L) +
          (1 + H) / t + 1) := by gcongr
    _ = D * (1 + delta ε) ^ 2 * L +
        (1 + delta ε) * (D * padding B ε + (1 + H) / t + 1) := by ring
    _ ≤ _ := by linarith

#print axioms epsilon1_le
#print axioms padding_budget
#print axioms main_exponent_bound

end Parameter
end LambertDigits.Resonance.Geometry
