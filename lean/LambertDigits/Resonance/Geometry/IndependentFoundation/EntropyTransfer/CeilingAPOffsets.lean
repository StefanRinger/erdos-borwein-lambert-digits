import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CeilingDyadicCount
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APAverage

/-!
# Actual ceiling read sites on a fixed arithmetic class

The shift `t_d` is computed from the residue class and lies in `[0,d)`.
For every original sample point the exact identity
`d*(ceil(n/d)+j)=n+t_d+d*j` holds. Thus the full read source really is
one fixed finite array of offsets of the original arithmetic point.
Large prime divisibility is unchanged by the small dilation factor.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

def ceilingResidueOffset (d residue : ℕ) : ℕ :=
  if residue % d = 0 then 0 else d-residue%d

def ceilingSourceOffset (d residue j : ℕ) : ℕ := ceilingResidueOffset d residue+d*j

theorem ceilingResidueOffset_lt {d : ℕ} (hd : 0 < d) (residue : ℕ) :
    ceilingResidueOffset d residue < d := by
  have hr := Nat.mod_lt residue hd
  unfold ceilingResidueOffset
  split_ifs <;> omega

theorem dvd_add_ceilingResidueOffset {d n residue : ℕ} (hd : 0 < d)
    (hn : Nat.ModEq d n residue) : d ∣ n+ceilingResidueOffset d residue := by
  apply Nat.dvd_of_mod_eq_zero
  have hr := Nat.mod_lt residue hd
  change n%d = residue%d at hn
  rw [Nat.add_mod,hn]
  by_cases hz : residue%d = 0
  · simp [ceilingResidueOffset,hz]
  · have ho : d-residue%d < d := by omega
    have he : residue%d+(d-residue%d) = d := by omega
    rw [ceilingResidueOffset,if_neg hz,Nat.mod_eq_of_lt ho,he,Nat.mod_self]

/-- The real ceiling agrees with the uniquely shifted multiple in the
half-open interval [n,n+d). The zero case is included explicitly. -/
theorem mul_ceilIndex_of_offset {d n offset : ℕ} (hd : 0 < d)
    (ho : offset < d) (hdiv : d ∣ n+offset) :
    d*ceilIndex d n = n+offset := by
  let q := (n+offset)/d
  have hmul : d*q = n+offset := Nat.mul_div_cancel' hdiv
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hq : q = 0
  · have hn : n = 0 := by rw [hq,Nat.mul_zero] at hmul; omega
    have hoff : offset = 0 := by rw [hq,Nat.mul_zero] at hmul; omega
    simp [hn,hoff,ceilIndex]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hmulR : (d : ℝ)*q = n+offset := by exact_mod_cast hmul
    have hoffR : (offset : ℝ) < d := by exact_mod_cast ho
    have hceil : ceilIndex d n = q := by
      unfold ceilIndex
      apply (Nat.ceil_eq_iff hq).mpr
      rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
      constructor
      · rw [lt_div_iff₀ hdR]
        nlinarith
      · rw [div_le_iff₀ hdR]
        nlinarith [show (0 : ℝ) ≤ offset from Nat.cast_nonneg offset]
    rw [hceil,hmul]

theorem mul_ceilIndex_eq_residueOffset {d n residue : ℕ} (hd : 0 < d)
    (hn : Nat.ModEq d n residue) :
    d*ceilIndex d n = n+ceilingResidueOffset d residue :=
  mul_ceilIndex_of_offset hd (ceilingResidueOffset_lt hd residue)
    (dvd_add_ceilingResidueOffset hd hn)

/-- The actual AP class, without replacing n by a uniform residue model. -/
theorem ap_ceil_read_numerator {d N Q residue n : ℕ} (hd : 0 < d)
    (hdQ : d ∣ Q) (hn : n ∈ Resonant.apClass N Q residue) (j : ℕ) :
    d*(ceilIndex d n+j) = n+ceilingSourceOffset d residue j := by
  have hm : Nat.ModEq Q n residue := (mem_filter.mp hn).2
  have h := mul_ceilIndex_eq_residueOffset hd (Nat.ModEq.of_dvd hdQ hm)
  unfold ceilingSourceOffset
  rw [Nat.mul_add,h]
  omega

/-- All read offsets lie in the advertised fixed complete source array. -/
theorem ceilingSourceOffset_lt {d D J j : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hj : j ≤ J) (residue : ℕ) :
    ceilingSourceOffset d residue j < D*(J+1) := by
  have ho := ceilingResidueOffset_lt hd residue
  have hm : d*j ≤ D*J := Nat.mul_le_mul hdD hj
  unfold ceilingSourceOffset
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- A large selected prime cannot be absorbed by the dilation divisor. -/
theorem large_prime_dvd_ceil_read_iff {p d D N Q residue n : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hdD : d ≤ D) (hDp : D < p)
    (hdQ : d ∣ Q) (hn : n ∈ Resonant.apClass N Q residue) (j : ℕ) :
    p ∣ ceilIndex d n+j ↔ p ∣ n+ceilingSourceOffset d residue j := by
  have hpd : ¬p ∣ d := by
    intro h
    have hle := Nat.le_of_dvd hd h
    omega
  rw [← ap_ceil_read_numerator hd hdQ hn j,hp.dvd_mul]
  simp only [hpd,false_or]

end
end LambertDigits.Digits.Foundation.EntropyTransfer
