import LambertDigits.Pisot.Effective.GridIndex
import LambertDigits.Pisot.Effective.GridRound

/-! # Refinement around the same anchor and the dyadic error bound -/

noncomputable section
namespace LambertDigits.Pisot.Rates.Effective.Grid

variable {n i d : ℕ} {f : Fin d → ℂ}

theorem Cover.pick_bound (h : Cover n f) (p : ℕ) {j : Fin d}
    (hj : ‖image n 0 (anchor n i) - f j‖ ≤ radius n) :
    ‖image n p (pick n i p) - f j‖ ≤ error n p := by
  have hn : nearby (coarse n) (mesh n 0) (mesh n p) (anchor n i) (hits n p) ≠ [] := by
    obtain ⟨x,hx,hxj⟩ := h.complete p j
    rw [norm_sub_rev] at hxj
    have hm : near (coarse n) (mesh n 0) (mesh n p) (anchor n i) x := by
      rw [near_image]
      linarith [error_le n p,
        norm_sub_le_norm_sub_add_norm_sub (image n 0 (anchor n i)) (f j) (image n p x)]
    exact List.ne_nil_of_mem (mem_nearby.mpr ⟨hx,hm⟩)
  have hp : pick n i p ∈ hits n p ∧
      near (coarse n) (mesh n 0) (mesh n p) (anchor n i) (pick n i p) := first_nearby hn
  obtain ⟨k,hk⟩ := h.sound _ _ hp.1
  suffices j = k by rwa [this]
  by_contra hne
  rw [norm_sub_rev] at hj
  have h1 := norm_sub_le_norm_sub_add_norm_sub (f j) (image n 0 (anchor n i)) (f k)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (image n 0 (anchor n i))
    (image n p (pick n i p)) (f k)
  linarith [(near_image n p _ _).mp hp.2, h.gap j k hne, error_le n p, radius_pos n]

def dyadicValue (n i p : ℕ) : ℂ :=
  let z := pick n i p
  point (dyadic p) (truncate (factor n p) z.1, truncate (factor n p) z.2)

theorem output_error (n p : ℕ) : error n p + 2 / (dyadic p : ℝ) ≤ ((2 : ℝ)^p)⁻¹ := by
  have hd : 0 < (dyadic p : ℝ) := by exact_mod_cast dyadic_pos p
  have hs : error n p ≤ 1 / (dyadic p : ℝ) :=
    one_div_le_one_div_of_le hd (by exact_mod_cast Nat.le_mul_of_pos_left (dyadic p) (coarse_pos n))
  refine (add_le_add_left hs _).trans ?_
  simp only [dyadic, pow_add]
  field_simp
  norm_num
  linarith [show (0 : ℝ) < 2^p by positivity]

theorem Cover.precise (h : Cover n f) (p : ℕ) {j : Fin d}
    (hj : ‖image n 0 (anchor n i) - f j‖ ≤ radius n) :
    ‖f j - dyadicValue n i p‖ ≤ ((2 : ℝ)^p)⁻¹ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (image n p (pick n i p)) _).trans ?_
  rw [norm_sub_rev (f j)]
  exact (add_le_add (h.pick_bound p hj)
    (rounded (dyadic_pos p) (factor_pos n p) (pick n i p))).trans (output_error n p)

end LambertDigits.Pisot.Rates.Effective.Grid
