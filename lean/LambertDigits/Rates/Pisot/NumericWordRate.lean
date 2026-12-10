import LambertDigits.Rates.Pisot.ArithmeticBalance

/-! # Closed scalar optimization of the genuine Pisot finite word bound -/
noncomputable section
open Filter Real LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {a : ℕ}

/-- Final parameter choice: every short word
has the printed endpoint majorant. All scale remainders are absorbed here. -/
theorem numeric_pisot_word_rate (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {C θ K C₀ A B : ℝ} (hC : 1≤C) (hθ0 : 0<θ) (hθ1 : θ<1)
    (hK : 0<K) (hC₀ : 2≤C₀) (hA : 0≤A) (hB : 0≤B) :
    ∃ Cbound : ℝ, 0<Cbound ∧ ∀ᶠ Y in atTop,
      let ν:=nu d Y
      let s:=pisotWordCutoff K ν
      let g:=pisotMixingGap C θ ν
      let V:=C₀*budgetWeight ν
      let τ:=pisotBalance ((s+g:ℕ):ℝ) V
      ∀ r : ℕ, r≤s → ∀ E : ℝ, 0≤E → E≤V →
        3*τ+2*(ell d Y:ℝ)/Y+
          sqrt (log 2/2*((2*(r+g:ℕ)/(ell d Y:ℝ))*
            (3*(ell d Y:ℝ)*E/τ+A*log ((ell d Y:ℝ)+1)+B)+logb 2 (1+C*θ^g))) ≤
        Cbound*pisotWordRate ν := by
  let Cs:=pisotStepConstant C θ K
  have hCs : 0<Cs := pisotStepConstant_pos hC hθ0 hθ1 hK
  have hC₀p : 0<C₀ := by linarith
  refine ⟨5*(Cs*C₀)^(1/3:ℝ)+4,by positivity,?_⟩
  filter_upwards [pisot_balance_scales_eventually d hC hθ0 hθ1 hK hC₀,
    retained_name_residual_le_inverse d hCs.le hA hB,
    retained_boundary_le_pisotWordRate d,
    (nu_tendsto d).eventually_ge_atTop (exp 1),d.wordLengthNat_tendsto.eventually_gt_atTop 0]
    with Y hscales hname hboundary hn hell
  dsimp only
  let s:=pisotWordCutoff K (nu d Y)
  let g:=pisotMixingGap C θ (nu d Y)
  let L : ℝ := ((s+g:ℕ):ℝ)
  let V:=C₀*budgetWeight (nu d Y)
  let τ:=pisotBalance L V
  let cost:=A*log ((ell d Y:ℝ)+1)+B
  let R:=log 2*L/(ell d Y:ℝ)*cost+1/(2*nu d Y)
  have hn1 : 1≤nu d Y := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hn
  have hnp:=activeNu_pos d (Y:ℝ)
  have hLp : 0<L := by
    dsimp only [L]
    exact_mod_cast (show 0<s+g by have hs:=hscales.1; omega)
  have hVp : 0<V := hscales.2.1
  have hstep : L≤Cs*log (nu d Y) := pisot_cutoff_gap_le_log hC hθ0 hθ1 hK hn
  have hτrate : τ≤(Cs*C₀)^(1/3:ℝ)*pisotWordRate (nu d Y) :=
    pisotBalance_le_rate hn hC₀p.le hCs.le hLp.le hVp.le hstep le_rfl
  have hname' : log 2*L/(ell d Y:ℝ)*cost≤1/(2*nu d Y) := hname L hLp.le hstep
  have hR : R≤2*(1/(2*nu d Y)) := by dsimp only [R]; linarith
  have hsqrt : sqrt R≤2*pisotWordRate (nu d Y) := by
    have hs : sqrt R≤2*sqrt (1/(2*nu d Y)) := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      have hx : 0≤1/(2*nu d Y) := by positivity
      nlinarith [sq_sqrt hx]
    exact hs.trans (mul_le_mul_of_nonneg_left (inverse_sqrt_le_pisotWordRate hn) (by norm_num))
  have hcost : 0≤cost := by
    have hl : 0≤log ((ell d Y:ℝ)+1) := log_nonneg (by linarith [(Nat.cast_nonneg (ell d Y) : (0:ℝ)≤ell d Y)])
    exact add_nonneg (mul_nonneg hA hl) hB
  intro r hr E hE hEV
  have hqL : ((r+g:ℕ):ℝ)≤L := by
    dsimp only [L,s]
    exact_mod_cast Nat.add_le_add_right hr g
  have hh := pisot_finite_balance (q:=(r+g:ℕ)) (L:=L) (ell:=(ell d Y:ℝ))
    (cost:=cost) (mix:=logb 2 (1+C*θ^g)) (boundary:=2*(ell d Y:ℝ)/Y)
    (Nat.cast_nonneg _) hqL hLp (Nat.cast_pos.mpr hell) hE hEV hVp hcost hnp
    (pisotMixingGap_log_bound hC hθ0 hθ1 hn1)
  change 3*τ+2*(ell d Y:ℝ)/Y+_≤_ at hh
  have hgoal : 5*τ+2*(ell d Y:ℝ)/Y+sqrt R≤
      (5*(Cs*C₀)^(1/3:ℝ)+4)*pisotWordRate (nu d Y) := by
    have hb := mul_le_mul_of_nonneg_left hboundary (by norm_num : (0:ℝ)≤2)
    have hb' : 2*(ell d Y:ℝ)/Y≤2*pisotWordRate (nu d Y) := by convert hb using 1 <;> ring
    calc
      _ ≤ 5*((Cs*C₀)^(1/3:ℝ)*pisotWordRate (nu d Y))+
          2*pisotWordRate (nu d Y)+2*pisotWordRate (nu d Y) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hτrate (by norm_num)) hb') hsqrt
      _ = _ := by ring
  convert hh.trans hgoal using 1 <;> congr 2 <;> ring

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.numeric_pisot_word_rate
