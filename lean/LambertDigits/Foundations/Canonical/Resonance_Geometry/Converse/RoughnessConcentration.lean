import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughnessVariance

/-! Exact Chebyshev consequences of the proved short-interval variance. -/
namespace LambertDigits.Resonance.Geometry.Converse.RoughnessVariance

open Finset Real LambertDigits.Averages
open scoped Classical
noncomputable section

theorem primeDensity_pos (P:Finset ℕ) (hP:∀p∈P,p.Prime) : 0<primeDensity P := by
  apply prod_pos
  intro p hp
  have hp0 : (0:ℝ)<p := by exact_mod_cast (hP p hp).pos
  have hp1 : (1:ℝ)<p := by exact_mod_cast (hP p hp).one_lt
  have hi : (p:ℝ)⁻¹<1 := by simpa only [one_div] using (div_lt_one hp0).mpr hp1
  linarith

theorem primeDensity_primesLE (D:ℕ) : primeDensity D.primesLE = roughDensity D :=
  (roughDensity_eq D).symm

theorem uniform_centered_event_le {Ω:Type*} [Fintype Ω]
    (X:Ω→ℝ) (m:ℝ) {r:ℝ} (hr:0<r) (E:Ω→Prop)
    (hgap : ∀ x, E x → r ≤ |X x - m|) :
    uniformMean (fun x=>if E x then (1:ℝ) else 0) ≤
      uniformMean (fun x=>(X x-m)^2)/r^2 := by
  have hpoint (x:Ω) : r^2*(if E x then (1:ℝ) else 0)≤(X x-m)^2 := by
    split_ifs with hx
    · rw [mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ hr.le (hgap x hx) 2
    · simp only [mul_zero]
      positivity
  have hs := sum_le_sum (fun x (_:x∈univ)=>hpoint x)
  have hh := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Fintype.card Ω): (0:ℝ)≤Fintype.card Ω)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  unfold uniformMean
  simpa only [← mul_sum,mul_div_assoc,mul_comm] using hh

theorem count_zero_probability_le {Ω:Type*} [Fintype Ω] [Nonempty Ω]
    (P:Finset ℕ) (hP:∀p∈P,p.Prime) {K:ℕ} (hK:0<K) (R:ℕ→Ω→ℝ)
    (hmean:∀j∈range K,uniformMean (R j)=primeDensity P)
    (hpair:∀i∈range K,∀j∈range K,
      uniformMean (fun x=>R i x*R j x)=pairKernel P i j) :
    uniformMean (fun x=>if (∑j∈range K,R j x)=0 then (1:ℝ) else 0) ≤
      1/((K:ℝ)*primeDensity P) := by
  let m:ℝ := (K:ℝ)*primeDensity P
  have hm:0<m := mul_pos (by exact_mod_cast hK) (primeDensity_pos P hP)
  have hv := count_centered_secondMoment_le P hP K R hmean hpair
  have he := uniform_centered_event_le (fun x=>∑j∈range K,R j x) m hm
    (fun x=>(∑j∈range K,R j x)=0) (fun x hx=>by simp only [hx,zero_sub,abs_neg,abs_of_pos hm]; rfl)
  apply he.trans
  apply (div_le_div_of_nonneg_right hv (sq_nonneg m)).trans_eq
  change m/m^2=1/m
  field_simp

theorem count_three_fifths_probability_le {Ω:Type*} [Fintype Ω] [Nonempty Ω]
    (P:Finset ℕ) (hP:∀p∈P,p.Prime) {K:ℕ} (hK:0<K) (R:ℕ→Ω→ℝ)
    (hmean:∀j∈range K,uniformMean (R j)=primeDensity P)
    (hpair:∀i∈range K,∀j∈range K,
      uniformMean (fun x=>R i x*R j x)=pairKernel P i j) :
    uniformMean (fun x=>if (∑j∈range K,R j x)<(3/5:ℝ)*(K:ℝ)*primeDensity P
      then (1:ℝ) else 0) ≤ 7/((K:ℝ)*primeDensity P) := by
  let m:ℝ := (K:ℝ)*primeDensity P
  have hm:0<m := mul_pos (by exact_mod_cast hK) (primeDensity_pos P hP)
  have hr:0<(2/5:ℝ)*m := by positivity
  have hv := count_centered_secondMoment_le P hP K R hmean hpair
  have he := uniform_centered_event_le (fun x=>∑j∈range K,R j x) m hr
    (fun x=>(∑j∈range K,R j x)<(3/5:ℝ)*(K:ℝ)*primeDensity P) (fun x hx=>by
      change (∑j∈range K,R j x)<(3/5:ℝ)*(K:ℝ)*primeDensity P at hx
      have hneg := neg_le_abs ((∑j∈range K,R j x)-m)
      dsimp [m] at ⊢ hneg
      nlinarith only [hx,hneg])
  apply he.trans
  apply (div_le_div_of_nonneg_right hv (sq_nonneg ((2/5:ℝ)*m))).trans
  change m/((2/5:ℝ)*m)^2≤7/m
  have hid : m/((2/5:ℝ)*m)^2=(25/4:ℝ)/m := by field_simp; ring
  rw [hid]
  exact div_le_div_of_nonneg_right (by norm_num : (25/4:ℝ)≤7) hm.le

#print axioms count_zero_probability_le
#print axioms count_three_fifths_probability_le
end
end LambertDigits.Resonance.Geometry.Converse.RoughnessVariance
