import LambertDigits.Additive.NonlinearWindowPositions

/-! # Absolute averaging on every original nonlinear word start -/
noncomputable section
open Finset Real LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
complex consecutive-word mean has its uniform absolute output-scale bound,
after exactly the original word and start averages. -/
theorem wordMeanCPositionBound (alpha : ℝ) {η Y : ℝ} (hY : 1 ≤ Y)
    (hN : 2*(Q Y : ℝ) ≤ N Y) (hη : 0 < η) (hhalf : η ≤ 1/2)
    (R : ℕ) (hwide : margin alpha Y < wordLength alpha Y-R)
    (f : ℕ → ℂ) (hf : ∀n,‖f n‖ ≤ 1) :
    ‖wordMeanC alpha η Y R f-LambertDigits.Digits.Laws.scaleMean f Y‖ ≤ 5*η+complexPositionError alpha Y := by
  let S := Ioc (margin alpha Y) (wordLength alpha Y-R)
  let E := 5*η+complexPositionError alpha Y
  let b := LambertDigits.Digits.Laws.scaleMean f Y
  have hdne : (words η Y).Nonempty := dilations_nonempty (D_pos Y) hη (by linarith)
  have hxne : S.Nonempty := ⟨wordLength alpha Y-R,mem_Ioc.mpr ⟨hwide,le_rfl⟩⟩
  have hxcard : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hxne
  have hdcard : (0 : ℝ) < (words η Y).card := by exact_mod_cast card_pos.mpr hdne
  have hxmean (d : ℕ) (hd : d∈words η Y) :
      ‖meanFinC S (fun x => classMeanC (N Y) (Q Y) (fun n => f (coverIndex d n+x)))-b‖ ≤ E := by
    have hsum : (∑x∈S,‖classMeanC (N Y) (Q Y) (fun n => f (coverIndex d n+x))-b‖) ≤
        E*(S.card : ℝ) := by
      calc
        _ ≤ ∑_x∈S,E := sum_le_sum (fun x hx =>
          classShiftOutputBound alpha hY hN hη hhalf hd
            ((mem_Ioc.mp hx).2.trans (Nat.sub_le _ _)) f hf)
        _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
    exact (norm_mean_fin_c_sub_le S hxne _ b).trans ((div_le_iff₀ hxcard).mpr hsum)
  have hsum : (∑d∈words η Y,
      ‖meanFinC S (fun x => classMeanC (N Y) (Q Y) (fun n => f (coverIndex d n+x)))-b‖) ≤
      E*((words η Y).card : ℝ) := by
    calc
      _ ≤ ∑_d∈words η Y,E := sum_le_sum (fun d hd => hxmean d hd)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  exact (norm_mean_fin_c_sub_le (words η Y) hdne
    (fun d => meanFinC S (fun x => classMeanC (N Y) (Q Y) (fun n => f (coverIndex d n+x)))) b).trans
      ((div_le_iff₀ hdcard).mpr hsum)

end LambertDigits.Additive.Nonlinear
