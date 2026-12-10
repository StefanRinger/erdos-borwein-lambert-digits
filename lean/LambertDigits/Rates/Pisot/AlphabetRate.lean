import LambertDigits.Pisot.Transfer.GeneralM2
import LambertDigits.Rates.ErdosNumerics

/-! Finite polynomial growth and a quantitative M2 alphabet. -/
noncomputable section
open Finset Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- An explicitly sized transverse grid for a fixed stable spectral decomposition. -/
def alphabetGrid (D : StableEigenlinesDecomposition A β) (J : ℕ) : ℕ :=
  ⌈(J:ℝ)*(‖D.eigenvector‖+D.bound)+1⌉₊+1

/-- The literal finite strip-cover constant. -/
def alphabetGrowthConstant (D : StableEigenlinesDecomposition A β) (J : ℕ) : ℝ :=
  (alphabetGrid D J:ℝ)^q*(2*(alphabetGrid D J:ℝ)*‖D.coordinate.toContinuousLinearMap‖+1)*
    ((q:ℝ)+1)*2^q

theorem alphabetGrid_pos (D : StableEigenlinesDecomposition A β) (J : ℕ) :
    0<alphabetGrid D J := Nat.succ_pos _

theorem alphabetGrowthConstant_pos (D : StableEigenlinesDecomposition A β) (J : ℕ) :
    0<alphabetGrowthConstant D J := by
  have hK : (0:ℝ)<alphabetGrid D J := Nat.cast_pos.mpr (alphabetGrid_pos D J)
  unfold alphabetGrowthConstant
  positivity

/-- Actual translated half-open torus words, with no asymptotic cardinality assumption. -/
theorem cubeTorusWords_explicit_growth (hβ : 1<β)
    (D : StableEigenlinesDecomposition A β) (J : ℕ) (hJ : 0<J) (r : ℕ) (theta : Fin q→ℝ) :
    ((cubeTorusWords A J hJ theta r).card:ℝ)≤
      alphabetGrowthConstant D J*((q:ℝ)*r+1)^q*β^r := by
  let K := alphabetGrid D J
  have hK : 0<K := alphabetGrid_pos D J
  have hKr : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have hJr : (0:ℝ)<J := Nat.cast_pos.mpr hJ
  have hnorm : 0≤‖D.eigenvector‖+D.bound := add_nonneg (norm_nonneg _) D.bound_nonneg
  have hbig : (J:ℝ)*(‖D.eigenvector‖+D.bound)+1<(K:ℝ) := by
    have hh := Nat.le_ceil ((J:ℝ)*(‖D.eigenvector‖+D.bound)+1)
    dsimp only [K,alphabetGrid]
    push_cast
    linarith
  have hsmall : (‖D.eigenvector‖+D.bound)/(K:ℝ)<1/(J:ℝ) := by
    apply (div_lt_div_iff₀ hKr hJr).mpr
    nlinarith
  have hraw := cubeWordsOn_unitLiftCube_quantized_bound A β hβ.le D J hJ K hK hsmall
    ‖D.coordinate.toContinuousLinearMap‖ (norm_nonneg _)
    (linear_coordinate_bound_on_unitCube D.coordinate) r theta
  rw [cubeTorusWords_eq_unitLiftCube]
  have hpoly : (2*(r:ℝ)*q+1)^q≤2^q*((q:ℝ)*r+1)^q := by
    calc
      _ ≤ (2*((q:ℝ)*r+1))^q := by gcongr; nlinarith
      _ = _ := mul_pow _ _ _
  apply hraw.trans
  have hh := mul_le_mul_of_nonneg_left hpoly
    (show 0≤(K:ℝ)^q*(2*(K:ℝ)*‖D.coordinate.toContinuousLinearMap‖+1)*β^r*((q:ℝ)+1) by positivity)
  convert hh using 1 <;> dsimp only [alphabetGrowthConstant,K] <;> ring

/-- The precise finite logarithmic error of the natural alphabet majorant. -/
theorem cubeAlphabetBound_logb_excess_le {C : ℝ} (hC : 0<C) (hβ : 1<β) (r : ℕ) :
    logb 2 (cubeAlphabetBound C q β r:ℝ)-(r:ℝ)*logb 2 β≤
      logb 2 (⌈C⌉₊:ℝ)+(q:ℝ)*logb 2 ((q:ℝ)*r+1)+1 := by
  have hc : (0:ℝ)<(⌈C⌉₊:ℝ) := hC.trans_le (Nat.le_ceil C)
  have hp : (0:ℝ)<((q:ℝ)*r+1)^q := by positivity
  have hb : 0<β^r := pow_pos (by linarith) r
  have hceil : (⌈β^r⌉₊:ℝ)≤2*β^r :=
    (Nat.ceil_lt_add_one hb.le).le.trans (by linarith [one_le_pow₀ hβ.le (n:=r)])
  have hbceil : (0:ℝ)<(⌈β^r⌉₊:ℝ) := hb.trans_le (Nat.le_ceil _)
  have hlog := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hbceil hceil
  rw [logb_mul (by norm_num : (2:ℝ)≠0) hb.ne',logb_pow] at hlog
  rw [logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hlog
  simp only [cubeAlphabetBound,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [logb_mul (mul_pos hc hp).ne' hbceil.ne',logb_mul hc.ne' hp.ne',logb_pow]
  linarith

/-- A fixed explicit coefficient for the `log(r+1)/r` M2 error. -/
def alphabetRateConstant (C : ℝ) (q : ℕ) : ℝ :=
  (logb 2 (⌈C⌉₊:ℝ)+(q:ℝ)*logb 2 ((q:ℝ)+1)+1)/log 2+(q:ℝ)/log 2

theorem alphabetRateConstant_pos {C : ℝ} (hC : 0<C) (q : ℕ) :
    0<alphabetRateConstant C q := by
  have hc : (1:ℝ)≤(⌈C⌉₊:ℝ) := by exact_mod_cast (show 1≤⌈C⌉₊ from Nat.ceil_pos.mpr hC)
  have hcl := logb_nonneg (by norm_num : (1:ℝ)<2) hc
  have hql := logb_nonneg (by norm_num : (1:ℝ)<2) (by nlinarith [Nat.cast_nonneg (α:=ℝ) q] : 1≤(q:ℝ)+1)
  have hl : 0<log (2:ℝ) := log_pos (by norm_num)
  unfold alphabetRateConstant
  positivity

/-- A finite quantitative replacement for the purely qualitative M2 rate. -/
theorem cubeAlphabetBound_rate_at {C : ℝ} (hC : 0<C) (hβ : 1<β) {r : ℕ} (hr : 1≤r) :
    0≤logb 2 (cubeAlphabetBound C q β r:ℝ)/(r:ℝ)-logb 2 β ∧
    logb 2 (cubeAlphabetBound C q β r:ℝ)/(r:ℝ)-logb 2 β≤
      alphabetRateConstant C q*log ((r:ℝ)+1)/(r:ℝ) := by
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hcr : (1:ℝ)≤(⌈C⌉₊:ℝ) := by exact_mod_cast (show 1≤⌈C⌉₊ from Nat.ceil_pos.mpr hC)
  have hq1 : (1:ℝ)≤((q:ℝ)*r+1)^q := one_le_pow₀ (by nlinarith [mul_nonneg (Nat.cast_nonneg q : (0:ℝ)≤q) (Nat.cast_nonneg r : (0:ℝ)≤r)])
  have hβr : 0<β^r := pow_pos (by linarith) r
  have hK : β^r≤(cubeAlphabetBound C q β r:ℝ) := by
    have hh := mul_le_mul hcr hq1 (by norm_num : (0:ℝ)≤1) (by positivity : (0:ℝ)≤(⌈C⌉₊:ℝ))
    simp only [one_mul] at hh
    have hcβ := Nat.le_ceil (β^r)
    calc
      _ ≤ (⌈β^r⌉₊:ℝ) := hcβ
      _ ≤ (⌈C⌉₊:ℝ)*((q:ℝ)*r+1)^q*(⌈β^r⌉₊:ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (show (0:ℝ)≤(⌈β^r⌉₊:ℝ) by positivity)
      _ = _ := by simp only [cubeAlphabetBound,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have hlo := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hβr hK
  rw [logb_pow] at hlo
  have hlog2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hlin : (q:ℝ)*r+1≤((q:ℝ)+1)*((r:ℝ)+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) q]
  have hpoly := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<(q:ℝ)*r+1) hlin
  rw [logb_mul (by positivity : (q:ℝ)+1≠0) (by positivity : (r:ℝ)+1≠0)] at hpoly
  have hlarge : log (2:ℝ)≤log ((r:ℝ)+1) := log_le_log (by norm_num) (by exact_mod_cast (show 2≤r+1 by omega))
  have hconst0 : 0≤logb 2 (⌈C⌉₊:ℝ)+(q:ℝ)*logb 2 ((q:ℝ)+1)+1 := by
    have hc := logb_nonneg (by norm_num : (1:ℝ)<2) hcr
    have hq := logb_nonneg (by norm_num : (1:ℝ)<2) (by nlinarith [Nat.cast_nonneg (α:=ℝ) q] : 1≤(q:ℝ)+1)
    positivity
  have hratio : (1:ℝ)≤log ((r:ℝ)+1)/log 2 := (le_div_iff₀ hlog2).mpr (by simpa only [one_mul] using hlarge)
  have hconst := mul_le_mul_of_nonneg_left hratio hconst0
  have hu := cubeAlphabetBound_logb_excess_le (q:=q) hC hβ r
  have hp := mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg q : (0:ℝ)≤q)
  constructor
  · have hh : logb 2 β≤logb 2 (cubeAlphabetBound C q β r:ℝ)/(r:ℝ) :=
      (le_div_iff₀ hr0).mpr (by simpa only [mul_comm] using hlo)
    linarith
  · apply (le_div_iff₀ hr0).mpr
    have heq : (logb 2 (cubeAlphabetBound C q β r:ℝ)/(r:ℝ)-logb 2 β)*(r:ℝ)=
        logb 2 (cubeAlphabetBound C q β r:ℝ)-(r:ℝ)*logb 2 β := by field_simp <;> ring
    rw [heq]
    simp only [logb] at hp hconst hu ⊢
    unfold alphabetRateConstant
    simp only [logb]
    ring_nf at hu hp hconst ⊢
    linarith only [hu,hp,hconst]

/-- A concrete quantitative majorant for the original translated matrix alphabet. -/
def quantitativeMatrixAlphabetK (hA : IsPisotMatrix A β) (J : ℕ) : ℕ→ℕ :=
  cubeAlphabetBound (alphabetGrowthConstant (Classical.choice hA.exists_spectralData).toStableEigenlinesDecomposition J) q β

/-- The actual alphabet is bounded at every finite length, with an explicit rate coefficient. -/
theorem quantitativeMatrixAlphabetK_spec (hA : IsPisotMatrix A β) (J : ℕ) (hJ : 0<J) :
    (∀ r,1≤quantitativeMatrixAlphabetK hA J r) ∧
    (∀ r theta,(cubeFrameAlphabet A J hJ r theta).card≤quantitativeMatrixAlphabetK hA J r) ∧
    ∃ C : ℝ,0<C ∧ ∀ r≥1,
      0≤logb 2 (quantitativeMatrixAlphabetK hA J r:ℝ)/(r:ℝ)-logb 2 β ∧
      logb 2 (quantitativeMatrixAlphabetK hA J r:ℝ)/(r:ℝ)-logb 2 β≤C*log ((r:ℝ)+1)/(r:ℝ) := by
  let D := (Classical.choice hA.exists_spectralData).toStableEigenlinesDecomposition
  have hC := alphabetGrowthConstant_pos D J
  refine ⟨fun r=>cubeAlphabetBound_pos hC hA.1 q r,?_,alphabetRateConstant (alphabetGrowthConstant D J) q,alphabetRateConstant_pos hC q,?_⟩
  · exact cubeFrameAlphabet_card_le_bound A J hJ hC.le (by linarith [hA.1])
      (cubeTorusWords_explicit_growth hA.1 D J hJ)
  · exact fun r hr=>cubeAlphabetBound_rate_at hC hA.1 hr

end LambertDigits.Rates.Pisot
