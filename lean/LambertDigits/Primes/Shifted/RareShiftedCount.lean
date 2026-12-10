import LambertDigits.Primes.Shifted.ShiftedCounting

/-! # From the shifted-prime Rankin estimate to a sparse reciprocal tail

The fixed parameter one quarter leaves enough exponent to absorb the
four iterated logarithms with the elementary logarithm-power inequality.
All small cutoffs are included in the eventual counting constant.
-/

noncomputable section
open Filter Finset Real
open scoped Classical
namespace LambertDigits.Primes.Shifted

/-- The actual rare-prime-factor subset of a translated prime set. -/
def rareShiftedIndices (s : ℤ) (ε : ℝ) : Set ℕ :=
  {a | a∈positiveShiftedPrimes s ∧
    (ArithmeticFunction.cardFactors a : ℝ)≤ε*Real.log (Real.log a)}

/-- Monotonicity of the iterated logarithm at positive natural indices,
including the exceptional lower index one. -/
theorem nat_log_log_le {a X : ℕ} (ha : 1≤a) (hX : 3≤X) (haX : a≤X) :
    Real.log (Real.log (a : ℝ))≤Real.log (Real.log (X : ℝ)) := by
  have hlX : 1≤Real.log (X : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ)<3) (show (3 : ℝ)≤X by exact_mod_cast hX)
    linarith [LambertDigits.Rates.erdos_log_three_lower]
  by_cases ha1 : a=1
  · subst a
    simpa using Real.log_nonneg hlX
  · exact Real.log_le_log
      (Real.log_pos (by exact_mod_cast (show 1<a by omega)))
      (Real.log_le_log (by exact_mod_cast (show 0<a by omega)) (by exact_mod_cast haX))

/-- The actual rare shifted-index count injects into the sieve event
at the translated prime cutoff. -/
theorem rare_shifted_count_le (s : ℤ) {X : ℕ} (hX : 3≤X) :
    ((Icc 1 X).filter (fun a=>a∈rareShiftedIndices s (1/4))).card ≤
      shiftedOmegaCount s (X+s.natAbs) ((1/4)*Real.log (Real.log (X+s.natAbs : ℕ))) := by
  let f : ℕ → ℕ := fun a=>Int.toNat ((a : ℤ)-s)
  have heq (a : ℕ) (ha : a∈positiveShiftedPrimes s) : (f a : ℤ)=(a : ℤ)-s := by
    obtain ⟨ha0,p,hp,hap⟩ := ha
    have hh : (a : ℤ)-s=(p : ℤ) := by omega
    simp [f,hh]
  unfold shiftedOmegaCount
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨haI,haS,haω⟩ := mem_filter.mp ha
    obtain ⟨ha1,haX⟩ := mem_Icc.mp haI
    obtain ⟨ha0,p,hp,hap⟩ := haS
    have hfp : f a=p := by
      have hh : (a : ℤ)-s=(p : ℤ) := by omega
      simp [f,hh]
    rw [hfp]
    have hpupper : p≤X+s.natAbs := by
      have hs : -s≤(s.natAbs : ℤ) := by
        have hh : -s≤((-s).natAbs : ℤ) := Int.le_natAbs
        simpa using hh
      omega
    have hp0 : 0<(p : ℤ)+s := by omega
    have hpa : Int.toNat ((p : ℤ)+s)=a := by rw [← hap]; simp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpupper⟩,hp,hp0,?_⟩
    rw [hpa]
    exact haω.trans (mul_le_mul_of_nonneg_left
      (nat_log_log_le ha1 (by omega) (by omega : a≤X+s.natAbs)) (by norm_num))
  · intro a ha b hb hab
    have hfa := heq a (mem_filter.mp ha).2.1
    have hfb := heq b (mem_filter.mp hb).2.1
    omega

/-- Four iterated logarithms cost at most an eighth power of the logarithm. -/
theorem log_fourth_le_eighth {L : ℝ} (hL : 1≤L) :
    (Real.log L)^4 ≤ (32 : ℝ)^4*L^(1/8 : ℝ) := by
  have h := Real.log_le_rpow_div (by linarith : 0≤L) (by norm_num : (0 : ℝ)<1/32)
  have hh := pow_le_pow_left₀ (Real.log_nonneg hL) h 4
  have he : (L^(1/32 : ℝ)/(1/32 : ℝ))^4 = (32 : ℝ)^4*L^(1/8 : ℝ) := by
    rw [div_pow, ← Real.rpow_mul_natCast (by linarith : 0≤L)]
    norm_num
    ring
  exact hh.trans_eq he

/-- The fixed quarter Rankin parameter supplies a full quarter-power
saving after all four iterated logarithms have been absorbed. -/
theorem quarter_rankin_log_bound {x : ℝ} (hx : 3≤x) :
    (1/4 : ℝ)^(-(1/4*Real.log (Real.log x))) *
      (Real.log x)^((1/4 : ℝ)-2)*(Real.log (Real.log x))^4 ≤
        (32 : ℝ)^4*(Real.log x)^(-(5/4 : ℝ)) := by
  have hL : 1≤Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ)<3) hx
    linarith [LambertDigits.Rates.erdos_log_three_lower]
  have hL0 : 0<Real.log x := by linarith
  have he : (1/4 : ℝ)^(-(1/4*Real.log (Real.log x))) =
      (Real.log x)^((1/2 : ℝ)*Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<1/4),
      Real.rpow_def_of_pos hL0, Real.log_div (by norm_num : (1 : ℝ)≠0) (by norm_num : (4 : ℝ)≠0), Real.log_one, zero_sub,
      LambertDigits.Rates.log_four_eq_two_log_two]
    congr 1
    ring
  rw [he, ← Real.rpow_add hL0]
  have hexp : (1/2 : ℝ)*Real.log 2+((1/4 : ℝ)-2) ≤ -(11/8 : ℝ) := by
    linarith [LambertDigits.Rates.erdos_log_two_upper]
  have hp := Real.rpow_le_rpow_of_exponent_le hL hexp
  have hlog := log_fourth_le_eighth hL
  calc
    _ ≤ (Real.log x)^(-(11/8 : ℝ))*((32 : ℝ)^4*(Real.log x)^(1/8 : ℝ)) :=
      mul_le_mul hp hlog (by positivity) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hL0]
      norm_num

/-- The quarter-deviation count has a uniform logarithmic saving
beyond the cutoff supplied by the actual sieve estimate. -/
theorem rare_shifted_count_eventually (s : ℤ) (hOmega : HasShiftedOmegaBound s) :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ X : ℕ, N≤X → 3≤X →
      (((Icc 1 X).filter (fun a=>a∈rareShiftedIndices s (1/4))).card : ℝ) ≤
        C*X*(Real.log X)^(-(5/4 : ℝ)) := by
  obtain ⟨C,hC,N,hN⟩ := hOmega
  refine ⟨C*(32 : ℝ)^4*(1+(s.natAbs : ℝ)), by positivity,N,?_⟩
  intro X hNX hX
  let Z := X+s.natAbs
  have hZ : 3≤Z := by dsimp [Z]; omega
  have hZr : (3 : ℝ)≤Z := by exact_mod_cast hZ
  have hlZ : 1≤Real.log (Z : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ)<3) hZr
    linarith [LambertDigits.Rates.erdos_log_three_lower]
  have hNZ : N≤Z := by dsimp [Z]; omega
  have hh := hN Z hNZ (1/4) (by norm_num) (by norm_num)
    ((1/4)*Real.log (Real.log (Z : ℝ)))
    (mul_nonneg (by norm_num) (Real.log_nonneg hlZ))
  have hc : (((Icc 1 X).filter (fun a=>a∈rareShiftedIndices s (1/4))).card : ℝ) ≤
      shiftedOmegaCount s Z ((1/4)*Real.log (Real.log (Z : ℝ))) :=
    by exact_mod_cast rare_shifted_count_le s hX
  have hb := mul_le_mul_of_nonneg_left (quarter_rankin_log_bound hZr)
    (show 0≤C*(Z : ℝ) by positivity)
  have hcombined : (((Icc 1 X).filter (fun a=>a∈rareShiftedIndices s (1/4))).card : ℝ) ≤
      (C*(32 : ℝ)^4)*(Z : ℝ)*(Real.log Z)^(-(5/4 : ℝ)) := by
    apply (hc.trans hh).trans
    convert hb using 1 <;> ring
  have hZX : (Z : ℝ)≤(1+(s.natAbs : ℝ))*X := by
    dsimp [Z]
    push_cast
    have hXr : (3 : ℝ)≤X := by exact_mod_cast hX
    nlinarith [Nat.cast_nonneg (α:=ℝ) s.natAbs]
  have hlog : Real.log (X : ℝ)≤Real.log (Z : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0<X by omega))
      (by exact_mod_cast (show X≤Z by dsimp [Z]; omega))
  have hpower : (Real.log (Z : ℝ))^(-(5/4 : ℝ))≤(Real.log (X : ℝ))^(-(5/4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos (by exact_mod_cast (show 1<X by omega)))
      hlog (by norm_num)
  apply hcombined.trans
  have hb := mul_le_mul hZX hpower (by positivity) (by positivity)
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤C*(32 : ℝ)^4 by positivity)
  convert hm using 1 <;> ring

#print axioms nat_log_log_le
#print axioms rare_shifted_count_le
#print axioms log_fourth_le_eighth
#print axioms quarter_rankin_log_bound
#print axioms rare_shifted_count_eventually
end LambertDigits.Primes.Shifted
