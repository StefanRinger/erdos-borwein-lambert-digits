import LambertDigits.Thin.Parameter
import LambertDigits.Thin.SparseConstruction

/-! # The minimal window lengths in Lemma

The lengths are the actual minima from the paper. In particular, the
threshold depending on L₂ itself is not replaced by assumed existence.
The explicit witness Λ is exactly the one in the last paragraph of the
paper's proof.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

def sparseFirstLength (B q : ℕ) (eta : ℝ) (b : ℕ) : ℕ :=
  sliceFirstIndex B q eta b - 1

def sparseSecondLength (B q : ℕ) (eta : ℝ) (X : ℕ) : ℕ :=
  sInf {L : ℕ | 1 ≤ L ∧ 2 * (q : ℝ) * eta * ((X : ℝ) + L + 2) < (B : ℝ) ^ L}

def sparseSecondWitness (B q : ℕ) (eta : ℝ) (X : ℕ) : ℕ :=
  ⌈2 * Real.logb B (6 * ((q : ℝ) * eta + 1) * X)⌉₊ + 1

def sparseWindowLength (B q : ℕ) (eta : ℝ) (b X : ℕ) : ℕ :=
  sparseFirstLength B q eta b + sparseSecondLength B q eta X

theorem sparseFirstLength_spec {B : ℕ} (hB : 2 ≤ B) (q : ℕ) (eta : ℝ) (b : ℕ) :
    2 * (q : ℝ) * eta * b < (B : ℝ) ^ (sparseFirstLength B q eta b + 1) := by
  have h := sliceFirstIndex_spec hB q eta b
  simpa only [sparseFirstLength, Nat.sub_add_cancel h.1] using h.2

theorem sparseFirstLength_min {B q b L : ℕ} {eta : ℝ}
    (hL : L < sparseFirstLength B q eta b) :
    (B : ℝ) ^ (L + 1) ≤ 2 * (q : ℝ) * eta * b := by
  apply sliceFirstIndex_min (by omega)
  dsimp [sparseFirstLength] at hL
  omega

/-- The elementary inequality behind the paper's abbreviated Λ calculation. -/
theorem linear_le_half_power {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    (n : ℝ) + 2 ≤ 3 * (B : ℝ) ^ ((n : ℝ) / 2) := by
  let k : ℕ := n / 2
  have hn : n ≤ 2 * k + 1 := by dsimp [k]; omega
  have hk : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hnR : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hn
  have hkR : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hk
  have hkn : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have hn' : 2 * k ≤ n := by dsimp [k]; omega
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast (by simpa only [mul_comm] using hn'))
  have hp : (2 : ℝ) ^ k ≤ (B : ℝ) ^ ((n : ℝ) / 2) := by
    calc
      _ ≤ (B : ℝ) ^ k := by gcongr; exact_mod_cast hB
      _ = (B : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ B by omega)) hkn
  nlinarith

theorem sparseSecondWitness_spec {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {eta : ℝ} (heta : 0 ≤ eta) {X : ℕ} (hX : 2 ≤ X) :
    1 ≤ sparseSecondWitness B q eta X ∧
      2 * (q : ℝ) * eta * ((X : ℝ) + sparseSecondWitness B q eta X + 2) <
        (B : ℝ) ^ sparseSecondWitness B q eta X := by
  let L := sparseSecondWitness B q eta X
  let A : ℝ := 6 * ((q : ℝ) * eta + 1) * X
  let V : ℝ := (B : ℝ) ^ ((L : ℝ) / 2)
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hqe : (0 : ℝ) ≤ (q : ℝ) * eta := mul_nonneg (Nat.cast_nonneg _) heta
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 1 ≤ L := by dsimp [L, sparseSecondWitness]; omega
  have hlog : Real.logb B A < (L : ℝ) / 2 := by
    have hceil := Nat.le_ceil (2 * Real.logb B A)
    dsimp [L, sparseSecondWitness]
    push_cast
    dsimp [A] at hceil
    linarith
  have hAV : A < V := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hb hlog
    rwa [Real.rpow_logb (zero_lt_one.trans hb) hb.ne' hA] at h
  have hV : 0 < V := hA.trans hAV
  have hlin : (X : ℝ) + L + 2 ≤ 3 * (X : ℝ) * V := by
    have h := linear_le_half_power hB L
    change (L : ℝ) + 2 ≤ 3 * V at h
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
    have hprod := mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ (L : ℝ) + 1 by positivity)
    nlinarith [hprod]
  have hV2 : V ^ 2 = (B : ℝ) ^ L := by
    calc
      V ^ 2 = (B : ℝ) ^ (((L : ℝ) / 2) * (2 : ℕ)) :=
        (Real.rpow_mul_natCast (Nat.cast_nonneg B) _ 2).symm
      _ = (B : ℝ) ^ (L : ℝ) := by congr 1; push_cast; ring
      _ = _ := Real.rpow_natCast _ _
  refine ⟨hL, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ 2 * (q : ℝ) * eta by positivity)
  have hstrict := mul_lt_mul_of_pos_right hAV hV
  dsimp [A] at hstrict
  change _ < (B : ℝ) ^ L
  rw [← hV2]
  nlinarith

theorem sparseSecondLength_spec {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {eta : ℝ} (heta : 0 ≤ eta) {X : ℕ} (hX : 2 ≤ X) :
    1 ≤ sparseSecondLength B q eta X ∧
      2 * (q : ℝ) * eta * ((X : ℝ) + sparseSecondLength B q eta X + 2) <
        (B : ℝ) ^ sparseSecondLength B q eta X := by
  have hex : {L : ℕ | 1 ≤ L ∧
      2 * (q : ℝ) * eta * ((X : ℝ) + L + 2) < (B : ℝ) ^ L}.Nonempty :=
    ⟨sparseSecondWitness B q eta X, sparseSecondWitness_spec hB q heta hX⟩
  exact Nat.sInf_mem hex

theorem sparseSecondLength_min {B q X L : ℕ} {eta : ℝ}
    (hL1 : 1 ≤ L) (hL : L < sparseSecondLength B q eta X) :
    (B : ℝ) ^ L ≤ 2 * (q : ℝ) * eta * ((X : ℝ) + L + 2) := by
  apply le_of_not_gt
  intro h
  exact Nat.notMem_of_lt_sInf hL ⟨hL1, h⟩

theorem sparseSecondLength_le_witness {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {eta : ℝ} (heta : 0 ≤ eta) {X : ℕ} (hX : 2 ≤ X) :
    sparseSecondLength B q eta X ≤ sparseSecondWitness B q eta X :=
  Nat.sInf_le (sparseSecondWitness_spec hB q heta hX)

theorem sparseSecondLength_le_log {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {eta : ℝ} (heta : 0 ≤ eta) {X : ℕ} (hX : 2 ≤ X) :
    (sparseSecondLength B q eta X : ℝ) ≤
      2 * Real.logb B X + 2 * Real.logb B (6 * ((q : ℝ) * eta + 1)) + 2 := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hA : 1 ≤ 6 * ((q : ℝ) * eta + 1) * X := by
    have hqe : (0 : ℝ) ≤ (q : ℝ) * eta := by positivity
    nlinarith
  have hlog : 0 ≤ 2 * Real.logb B (6 * ((q : ℝ) * eta + 1) * X) :=
    mul_nonneg (by norm_num) (Real.logb_nonneg hb hA)
  have hceil := Nat.ceil_lt_add_one hlog
  have hle : (sparseSecondLength B q eta X : ℝ) ≤ sparseSecondWitness B q eta X :=
    Nat.cast_le.mpr (sparseSecondLength_le_witness hB q heta hX)
  dsimp [sparseSecondWitness] at hle
  push_cast at hle
  have hc : 6 * ((q : ℝ) * eta + 1) ≠ 0 := by positivity
  have hx0 : (X : ℝ) ≠ 0 := by positivity
  rw [Real.logb_mul hc hx0] at hceil hle
  linarith

end LambertDigits.Thin
