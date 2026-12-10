import LambertDigits.Additive.PowerPoissonMeans
import LambertDigits.Collision.KernelTruncation

/-! # The finite positive kernel interval -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual positive interval of exponents used in the two-frequency sum. -/
def positiveKernelSum (L : ℝ) (K z : ℕ) : ℂ :=
  ∑ k∈range (K+1), kernel L ((z : ℝ)-(k : ℝ))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
an interval around a nonnegative lattice point splits into the two
literal positive tails, without extending exponents to negative values. -/
theorem positiveKernelSumExpansion (L : ℝ) {K z : ℕ} (hz : z≤K) :
    positiveKernelSum L K z = kernel L 0+
      (∑j∈range z,kernel L ((j : ℝ)+1))+
      ∑j∈range (K-z),kernel L ((j : ℝ)+1) := by
  have hfirst : (∑k∈range (z+1),kernel L ((z : ℝ)-(k : ℝ))) =
      ∑k∈range (z+1),kernel L (k : ℝ) := by
    calc
      _ = ∑k∈range (z+1),kernel L ((z-k : ℕ) : ℝ) := by
        apply sum_congr rfl
        intro k hk
        rw [Nat.cast_sub (by have := mem_range.mp hk; omega)]
      _ = _ := by simpa only [Nat.add_sub_cancel] using
        sum_range_reflect (fun k : ℕ => kernel L (k : ℝ)) (z+1)
  have hsecond : (∑k∈range (K-z),kernel L ((z : ℝ)-(z+1+k : ℕ))) =
      ∑k∈range (K-z),kernel L ((k : ℝ)+1) := by
    apply sum_congr rfl
    intro k hk
    push_cast
    rw [show (z : ℝ)-(z+1+k) = -((k : ℝ)+1) by ring,kernel_even]
  unfold positiveKernelSum
  rw [show K+1=(z+1)+(K-z) by omega,sum_range_add,hfirst,hsecond]
  rw [sum_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  abel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the positive kernel tail is absolutely summable. -/
theorem positiveKernelTailSummable {L : ℝ} (hL : 1≤L) :
    Summable (fun n : ℕ => ‖kernel L ((n : ℝ)+1)‖) := by
  obtain ⟨C,hC,hgrid⟩ := kernel_nat_lattice_norm_bound
  have hs := (hgrid L hL 0).1
  have he (n : ℕ) : kernel L (((0 : ℤ)-n : ℤ) : ℝ)=kernel L (n : ℝ) := by
    simp only [zero_sub,Int.cast_neg,Int.cast_natCast,kernel_even]
  simp_rw [he] at hs
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hs

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the full lattice identity is expressed with its two positive halves. -/
theorem positiveKernelFullSum {L : ℝ} (hL : 2≤L) :
    kernel L 0+2*(∑'n : ℕ,kernel L ((n : ℝ)+1))=1 := by
  obtain ⟨C,hC,hgrid⟩ := kernel_lattice_norm_bound
  have hf : Summable (fun b : ℤ => kernel L (b : ℝ)) := by
    have hs := (hgrid L (by linarith) 0).1.of_norm
    simpa only [zero_sub,Int.cast_neg,kernel_even] using hs
  have h := tsum_int_symmetric hf 0
  have hs := (positiveKernelTailSummable (by linarith : 1≤L)).of_norm
  simp only [Int.cast_zero,Icc_eq_empty_of_lt (by omega : (0 : ℕ)<1),sum_empty,
    add_zero,Nat.zero_add,Int.cast_neg,Int.cast_natCast,Nat.cast_add,
    Nat.cast_one,Int.cast_add,Int.cast_one,Int.cast_natCast,kernel_even] at h
  rw [hs.tsum_add hs] at h
  have hp := kernel_poisson_step (q:=1) (by norm_num) (by simpa using hL) (0 : ℝ)
  simp only [zero_add,one_mul,Complex.ofReal_one,inv_one] at hp
  calc
    _ = ∑'b : ℤ,kernel L (b : ℝ) := by rw [h]; ring
    _ = 1 := hp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
each omitted positive tail is bounded by the existing absolute kernel tail. -/
theorem positiveKernelTailBound :
    ∃ C : ℝ, 0<C ∧ ∀L : ℝ, 1≤L → ∀H : ℕ, 1≤H →
      ‖∑'n : ℕ,kernel L ((H+n+1 : ℕ) : ℝ)‖≤C*L/(H : ℝ) := by
  obtain ⟨C,hC,htail⟩ := kernel_absolute_tail_bound
  refine ⟨C,hC,?_⟩
  intro L hL H hH
  obtain ⟨hs,hb⟩ := htail L (by linarith) H hH 0 (by rw [abs_zero]; positivity)
  have hp (n : ℕ) : ‖kernel L ((H+n+1 : ℕ) : ℝ)‖≤kernelTailTerm L 0 H n := by
    unfold kernelTailTerm
    simp only [zero_sub,zero_add,kernel_even]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hp hs
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hp hs).trans hb)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the positive finite exponent interval captures full kernel mass whenever
its actual Poisson center is at least H from both endpoints. -/
theorem positiveKernelTruncationBound :
    ∃ C : ℝ, 0<C ∧ ∀L : ℝ, 2≤L → ∀K z H : ℕ,
      1≤H → H≤z → z+H≤K →
      ‖positiveKernelSum L K z-1‖≤C*L/(H : ℝ) := by
  obtain ⟨C,hC,htail⟩ := positiveKernelTailBound
  refine ⟨2*C,by positivity,?_⟩
  intro L hL K z H hH hz hzK
  have hzle : z≤K := by omega
  have hleft := htail L (by linarith) z (by omega)
  have hright := htail L (by linarith) (K-z) (by omega)
  have hs := (positiveKernelTailSummable (by linarith : 1≤L)).of_norm
  have hl := hs.sum_add_tsum_nat_add z
  have hr := hs.sum_add_tsum_nat_add (K-z)
  have he : positiveKernelSum L K z-1 =
      -(∑'n : ℕ,kernel L ((z+n+1 : ℕ) : ℝ))-
      ∑'n : ℕ,kernel L ((K-z+n+1 : ℕ) : ℝ) := by
    rw [positiveKernelSumExpansion L hzle,← positiveKernelFullSum hL]
    have hzl : (∑'n : ℕ,kernel L ((z+n+1 : ℕ) : ℝ))=
        ∑'n : ℕ,kernel L (((n+z : ℕ) : ℝ)+1) := by
      apply tsum_congr; intro n; congr 1; push_cast; ring
    have hkr : (∑'n : ℕ,kernel L ((K-z+n+1 : ℕ) : ℝ))=
        ∑'n : ℕ,kernel L (((n+(K-z) : ℕ) : ℝ)+1) := by
      apply tsum_congr; intro n; congr 1; push_cast; ring
    rw [hzl,hkr]
    linear_combination hl+hr
  rw [he]
  have hHp : (0 : ℝ)<H := by exact_mod_cast (show 0<H by omega)
  calc
    _ ≤ ‖∑'n : ℕ,kernel L ((z+n+1 : ℕ) : ℝ)‖+
        ‖∑'n : ℕ,kernel L ((K-z+n+1 : ℕ) : ℝ)‖ := by
      simpa only [norm_neg] using norm_sub_le
        (-(∑'n : ℕ,kernel L ((z+n+1 : ℕ) : ℝ)))
        (∑'n : ℕ,kernel L ((K-z+n+1 : ℕ) : ℝ))
    _ ≤ C*L/(z : ℝ)+C*L/(K-z : ℕ) := add_le_add hleft hright
    _ ≤ C*L/(H : ℝ)+C*L/(H : ℝ) := add_le_add
      (div_le_div_of_nonneg_left (by positivity) hHp (by exact_mod_cast hz))
      (div_le_div_of_nonneg_left (by positivity) hHp (by exact_mod_cast (show H≤K-z by omega)))
    _ = (2*C)*L/(H : ℝ) := by ring

end LambertDigits.Additive
