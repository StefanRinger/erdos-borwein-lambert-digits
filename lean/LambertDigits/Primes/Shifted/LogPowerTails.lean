import LambertDigits.Primes.Shifted.ReciprocalCounting
import LambertDigits.Primes.Shifted.WeightedCover

/-! # Reciprocal tails from a power saving in the logarithmic count

The existing finite summation-by-parts estimate is applied after
removing the initial interval. Squaring shells then give a geometric
series, uniformly in both finite endpoints.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Real
open scoped Classical
namespace LambertDigits.Primes.Shifted

/-- A logarithmic power saving in a prefix count gives the same saving
in the reciprocal mass of one squaring shell. -/
theorem reciprocal_mass_power_shell (S : Set ℕ) {C δ : ℝ} (hC : 0<C) (hδ : 0≤δ)
    (hcount : ∀ X : ℕ, 3≤X →
      (((Icc 1 X).filter (fun a=>a∈S)).card : ℝ) ≤
        C*X*(Real.log X)^(-(1+δ)))
    {Y : ℕ} (hY : 3≤Y) :
    (∑ a ∈ (Ioc Y (Y^2)).filter (fun a=>a∈S), (1 : ℝ)/a) ≤
      4*C*(Real.log Y)^(-δ) := by
  let A : Set ℕ := S ∩ Set.Ioi Y
  let D : ℝ := C*(Real.log Y)^(-δ)
  have hlY : 0<Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hD : 0<D := mul_pos hC (Real.rpow_pos_of_pos hlY _)
  have hA (X : ℕ) (hX : 2≤X) :
      (((Icc 1 X).filter (fun a=>a∈A)).card : ℝ) ≤ D*X/Real.log X := by
    by_cases hYX : Y≤X
    · have hsub : ((Icc 1 X).filter (fun a=>a∈A)) ⊆ ((Icc 1 X).filter (fun a=>a∈S)) := by
        intro a ha
        exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩
      have hc : (((Icc 1 X).filter (fun a=>a∈A)).card : ℝ) ≤
          ((Icc 1 X).filter (fun a=>a∈S)).card := by exact_mod_cast card_le_card hsub
      have hlX : 0<Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
      have hl : Real.log (Y : ℝ)≤Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0<Y by omega)) (by exact_mod_cast hYX)
      have hr : (Real.log (X : ℝ))^(-δ)≤(Real.log (Y : ℝ))^(-δ) :=
        Real.rpow_le_rpow_of_nonpos hlY hl (neg_nonpos.mpr hδ)
      have heq : C*X*(Real.log (X : ℝ))^(-(1+δ)) =
          C*X*(Real.log (X : ℝ))^(-δ)/Real.log X := by
        rw [show -(1+δ)=(-δ)+(-1) by ring, Real.rpow_add hlX,
          Real.rpow_neg_one]
        ring
      exact (hc.trans (hcount X (hY.trans hYX))).trans (by
        rw [heq]
        dsimp [D]
        exact div_le_div_of_nonneg_right
          (by nlinarith [mul_le_mul_of_nonneg_left hr (show 0≤C*(X : ℝ) by positivity)]) hlX.le)
    · have he : ((Icc 1 X).filter (fun a=>a∈A))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have haX := (mem_Icc.mp (mem_filter.mp ha).1).2
        have haY := (mem_filter.mp ha).2.2
        change Y<a at haY
        omega
      rw [he]
      simp only [card_empty, Nat.cast_zero]
      apply div_nonneg (by positivity)
      exact Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hh := reciprocal_mass_squaring_shell A hD (fun X hX => by
    simpa only [A] using hA X hX) hY
  have he : (Ioc Y (Y^2)).filter (fun a=>a∈A) =
      (Ioc Y (Y^2)).filter (fun a=>a∈S) := by
    ext a
    simp only [mem_filter, mem_Ioc, A, Set.mem_inter_iff, Set.mem_Ioi]
    tauto
  have hsum : (∑a∈(Ioc Y (Y^2)).filter (fun a=>a∈A),(1 : ℝ)/a) =
      (∑a∈(Ioc Y (Y^2)).filter (fun a=>a∈S),(1 : ℝ)/a) := by
    exact sum_congr he (fun a ha=>rfl)
  calc
    _ = (∑a∈(Ioc Y (Y^2)).filter (fun a=>a∈A),(1 : ℝ)/a) := hsum.symm
    _ ≤ 4*D := by simpa only [A] using hh
    _ = _ := by dsimp [D]; ring

/-- Every finite reciprocal tail is controlled by one geometric sum
of the squaring-shell bounds. -/
theorem reciprocal_mass_log_power_tail (S : Set ℕ) {C δ : ℝ} (hC : 0<C) (hδ : 0<δ)
    (hcount : ∀ X : ℕ, 3≤X →
      (((Icc 1 X).filter (fun a=>a∈S)).card : ℝ) ≤
        C*X*(Real.log X)^(-(1+δ)))
    (X Y : ℕ) (hY : 3≤Y) :
    (∑ a ∈ (Ioc Y X).filter (fun a=>a∈S), (1 : ℝ)/a) ≤
      (4*C/(1-(2 : ℝ)^(-δ)))*(Real.log Y)^(-δ) := by
  let E : ℕ → Finset ℕ := fun i=>
    (Ioc (logShell Y i) (logShell Y (i+1))).filter (fun a=>a∈S)
  let B : ℝ := 4*C*(Real.log Y)^(-δ)
  let r : ℝ := (2 : ℝ)^(-δ)
  have hr0 : 0≤r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r<1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ)
  have hB : 0≤B := by dsimp [B]; positivity
  have hb (i : ℕ) : (∑a∈E i,(1 : ℝ)/a)≤B*r^i := by
    have hi : 3≤logShell Y i := hY.trans (logShell_ge (by omega) i)
    have hh := reciprocal_mass_power_shell S hC hδ.le hcount hi
    rw [logShell_rpow (by omega : 2≤Y) i δ] at hh
    simpa only [E, logShell_succ, B, r, mul_assoc] using hh
  have hg : Summable (fun i : ℕ=>B*r^i) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left B
  have hE : Summable (fun i=>∑a∈E i,(1 : ℝ)/a) :=
    hg.of_nonneg_of_le (fun i=>by positivity) hb
  have hcover (a : ℕ) (ha : a∈(Ioc Y X).filter (fun a=>a∈S)) : ∃i,a∈E i := by
    obtain ⟨haI, haS⟩ := mem_filter.mp ha
    obtain ⟨i, hi, hi'⟩ := exists_logShell_index (by omega : 2≤Y) (mem_Ioc.mp haI).1
    exact ⟨i, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi, hi'⟩, haS⟩⟩
  have hh := sum_le_tsum_of_cover ((Ioc Y X).filter (fun a=>a∈S)) E
    (fun a=>(1 : ℝ)/a) (fun a=>by positivity) hcover hE
  have hgval : (∑'i:ℕ,B*r^i) = B/(1-r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    ring
  have hsum := hE.tsum_le_tsum hb hg
  rw [hgval] at hsum
  exact hh.trans (hsum.trans_eq (by dsimp [B,r]; ring))

#print axioms reciprocal_mass_power_shell
#print axioms reciprocal_mass_log_power_tail
end LambertDigits.Primes.Shifted
