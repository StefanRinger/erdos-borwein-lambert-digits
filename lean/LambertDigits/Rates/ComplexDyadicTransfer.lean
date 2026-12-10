import LambertDigits.Rates.DyadicTransfer
import LambertDigits.Rates.Parry.ComplexTests

/-! Quantitative prefix transfer for actual bounded complex observations. -/
noncomputable section
open Finset Real LambertDigits.Averages
open scoped Classical
namespace LambertDigits.Rates

theorem finite_complex_prefix_of_dyadic (a : ℕ→ℂ) (ha : ∀ n,‖a n‖≤1)
    {N : ℕ} {c : ℂ} {T ε : ℝ} (hc : ‖c‖≤1) (hT : 0<T) (hε : 0≤ε)
    (hlocal : ∀ n:ℕ,n≤N→T≤(n:ℝ)/2→
      ‖(∑ m∈dyadicSet ((n:ℝ)/2),a m)/((dyadicSet ((n:ℝ)/2)).card:ℂ)-c‖≤ε) :
    ‖(∑ m∈Icc 1 N,a m)-c*(N:ℂ)‖≤ε*(N:ℝ)+4*T := by
  let S : ℕ→ℂ:=fun n=>∑ m∈Icc 1 n,a m
  have hS (n:ℕ) : ‖S n‖≤(n:ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _m∈Icc 1 n,(1:ℝ) := sum_le_sum (fun m _=>ha m)
      _ = _ := by simp
  have hmain : ∀ n:ℕ,n≤N→‖S n-c*(n:ℂ)‖≤ε*(n:ℝ)+4*T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hnN
      by_cases hlarge : T≤(n:ℝ)/2
      · have hnpos : 0<n := by
          by_contra hn
          have hz:n=0:=by omega
          simp only [hz,Nat.cast_zero,zero_div] at hlarge
          linarith
        have hm : n/2<n:=Nat.div_lt_self hnpos (by decide)
        have hk : 0<n-n/2:=Nat.sub_pos_of_lt hm
        have hkR : (0:ℝ)<((n-n/2:ℕ):ℝ):=by exact_mod_cast hk
        have hkC : ((n-n/2:ℕ):ℂ)≠0:=by exact_mod_cast hk.ne'
        have hmean:=hlocal n hnN hlarge
        rw [dyadicSet_half_nat,Nat.card_Ioc] at hmean
        have he : (∑ m∈Ioc (n/2) n,a m)/((n-n/2:ℕ):ℂ)-c=
            ((∑ m∈Ioc (n/2) n,a m)-c*((n-n/2:ℕ):ℂ))/((n-n/2:ℕ):ℂ) := by
          field_simp
        rw [he,norm_div,Complex.norm_natCast] at hmean
        have hblock: ‖(∑ m∈Ioc (n/2) n,a m)-c*((n:ℂ)-(n/2:ℕ))‖≤
            ε*((n:ℝ)-(n/2:ℕ)) := by
          have hb:=(div_le_iff₀ hkR).mp hmean
          simpa only [Nat.cast_sub hm.le] using hb
        have hu : Icc 1 (n/2)∪Ioc (n/2) n=Icc 1 n := by
          ext m
          simp only [mem_union,mem_Icc,mem_Ioc]
          omega
        have hd : Disjoint (Icc 1 (n/2)) (Ioc (n/2) n) := by
          apply disjoint_left.mpr
          intro m hm1 hm2
          simp only [mem_Icc,mem_Ioc] at hm1 hm2
          omega
        have hs : S n=S (n/2)+∑ m∈Ioc (n/2) n,a m := by
          dsimp only [S]
          rw [←hu,sum_union hd]
        calc
          _ = ‖(S (n/2)-c*(n/2:ℕ))+((∑ m∈Ioc (n/2) n,a m)-c*((n:ℂ)-(n/2:ℕ)))‖ := by
            rw [hs]
            congr 1
            ring
          _ ≤ ‖S (n/2)-c*(n/2:ℕ)‖+‖(∑ m∈Ioc (n/2) n,a m)-c*((n:ℂ)-(n/2:ℕ))‖ := norm_add_le _ _
          _ ≤ (ε*(n/2:ℕ)+4*T)+ε*((n:ℝ)-(n/2:ℕ)) :=
            add_le_add (ih (n/2) hm (hm.le.trans hnN)) hblock
          _ = _ := by ring
      · have hnT : (n:ℝ)<2*T:=by linarith
        have hnorm:‖c*(n:ℂ)‖≤(n:ℝ) := by
          rw [norm_mul,Complex.norm_natCast]
          exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)).trans_eq (one_mul _)
        have hh:=(norm_sub_le (S n) (c*(n:ℂ))).trans (add_le_add (hS n) hnorm)
        exact hh.trans (by nlinarith [mul_nonneg hε (Nat.cast_nonneg n)])
  exact hmain N le_rfl

/-- The literal ordinary-prefix convention, with the displayed `5/sqrt N`
remainder and no real/imaginary component loss. -/
theorem finite_complex_range_sqrt (a : ℕ→ℂ) (ha : ∀ n,‖a n‖≤1)
    {N : ℕ} (hN : 4≤N) {c : ℂ} {ε : ℝ} (hc : ‖c‖≤1) (hε : 0≤ε)
    (hlocal : ∀Y:ℝ,sqrt N≤Y→Y≤N→
      ‖(∑ m∈dyadicSet Y,a m)/((dyadicSet Y).card:ℂ)-c‖≤ε) :
    ‖(∑ m∈range N,a m)/(N:ℂ)-c‖≤ε+5/sqrt N := by
  have hN0 : (0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
  have hNC : (N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
  have hs : 0<sqrt (N:ℝ):=sqrt_pos.mpr hN0
  have hs2 : 2≤sqrt (N:ℝ):=(le_sqrt (by norm_num) (Nat.cast_nonneg N)).2 (by exact_mod_cast hN)
  have hp:=finite_complex_prefix_of_dyadic a ha hc hs hε
    (fun n hn hy=>hlocal ((n:ℝ)/2) hy
      (by have hnR : (n:ℝ)≤N:=by exact_mod_cast hn
          exact (half_le_self (Nat.cast_nonneg n)).trans hnR))
  have hSeq (n:ℕ) : (∑ m∈Icc 1 n,a m)=(∑ m∈range (n+1),a m)-a 0 := by
    induction n with
    | zero=>simp
    | succ n ih=>rw [sum_Icc_succ_top (by omega),ih,sum_range_succ (n:=n+1)];ring
  have hid : (∑ m∈range N,a m)-c*(N:ℂ)=
      ((∑ m∈Icc 1 N,a m)-c*(N:ℂ))+(a 0-a N) := by
    rw [hSeq N,sum_range_succ]
    ring
  have hb : ‖a 0-a N‖≤2 := (norm_sub_le _ _).trans (by linarith [ha 0,ha N])
  have hsum : ‖(∑ m∈range N,a m)-c*(N:ℂ)‖≤ε*(N:ℝ)+4*sqrt N+2 := by
    rw [hid]
    exact (norm_add_le _ _).trans (by linarith)
  have he : (∑ m∈range N,a m)/(N:ℂ)-c=((∑ m∈range N,a m)-c*(N:ℂ))/(N:ℂ) := by field_simp
  rw [he,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hN0).mpr
  have hsq:=sq_sqrt hN0.le
  have hdiv : (5/sqrt (N:ℝ))*(N:ℝ)=5*sqrt N := by
    field_simp [hs.ne']
    nlinarith [hsq]
  rw [add_mul,hdiv]
  linarith

#print axioms finite_complex_range_sqrt
end LambertDigits.Rates
