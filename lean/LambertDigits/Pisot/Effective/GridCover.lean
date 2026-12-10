import LambertDigits.Pisot.Effective.GridApproximation
import LambertDigits.Pisot.Effective.GridHorner
import LambertDigits.Pisot.Effective.RootProduct
import LambertDigits.Pisot.Effective.Separation

/-! # The residual test covers exactly the separated root neighbourhoods -/

open Finset LambertDigits.Pisot.Geometry
noncomputable section
namespace LambertDigits.Pisot.Rates.Effective.Grid

private theorem residual_small {d : ℕ} {z : ℂ} (f : Fin d → ℂ) (i : Fin d)
    {r m : ℝ} (hr : 0 ≤ r) (hm : 1 ≤ m) (h : ∀ j, ‖f j‖ ≤ r)
    (hi : ‖z - f i‖ ≤ 2/m) :
    (∏ j, ‖z - f j‖) ≤ 2/m * (2*r+2)^d := by
  have hz : ‖z‖ ≤ 2+r := by
    have hle : 2/m ≤ 2 := (div_le_iff₀ (by linarith : 0 < m)).mpr (by linarith)
    linarith [norm_le_norm_sub_add z (f i), h i]
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  apply mul_le_mul hi _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  calc
    _ ≤ ∏ _j ∈ (univ : Finset (Fin d)).erase i, (2*r+2) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      linarith [norm_sub_le z (f j), h j]
    _ ≤ _ := by
      rw [prod_const]
      apply pow_le_pow_right₀ (by linarith)
      simpa only [card_univ, Fintype.card_fin] using
        (card_erase_le (s := univ) (a := i))

private theorem mesh_bound (n p : ℕ) :
    2 / (mesh n p : ℝ) * (2*(R n : ℝ)+2) ^ degree n ≤ error n p ^ degree n := by
  have ht := precision_pos n p
  have hd : 1 ≤ (dyadic p : ℝ) := by exact_mod_cast (dyadic_pos p : 1 ≤ dyadic p)
  have h := R_pos n
  unfold mesh factor error
  push_cast
  rw [mul_pow, div_pow, one_pow]
  have hD : 0 < (dyadic p : ℝ) := by linarith
  field_simp
  linarith

variable {β : ℝ} (hβ : IsPisot β) (c : ConjugateCertificate β)

local notation "N" => minimalPolynomialCode β

include hβ in
private theorem grid_sound (p : ℕ) (z : Point) (hz : z ∈ hits N p) :
    ∃ i, ‖image N p z - c.value i‖ ≤ error N p := by
  have he := (passes_iff β (precision_pos N p) (mesh_pos N p) z).mp
    (of_decide_eq_true (List.mem_filter.mp hz).2)
  rw [norm_aeval_eq_product hβ c] at he
  by_contra! hn
  have hp : 0 < error N p := by
    have := precision_pos N p
    unfold error
    positivity
  have q := prod_lt_prod_of_nonempty₀ (s := univ)
    (f := fun _ => error N p) (g := fun i => ‖image N p z - c.value i‖)
    (fun _ _ => hp) (fun i _ => hn i) ⟨c.distinguished,mem_univ _⟩
  rw [prod_const, card_univ, Fintype.card_fin] at q
  exact (not_le_of_gt q) he

include hβ in
private theorem grid_complete (p : ℕ) (i : Fin (pisotDegree β)) :
    ∃ z ∈ hits N p, ‖image N p z - c.value i‖ ≤ error N p := by
  have hb j := root_le hβ (c.root j)
  obtain ⟨z,hz,hzi⟩ := exists_point (mesh_pos N p) (c.value i) (hb i)
  have hm : 1 ≤ (mesh N p : ℝ) := by exact_mod_cast (mesh_pos N p : 1 ≤ mesh N p)
  have he := mesh_bound N p
  have hr : 2 / (mesh N p : ℝ) ≤ error N p := by
    have hR := R_pos N
    have hP := precision_pos N p
    have hD := dyadic_pos p
    have hd : 1 ≤ degree N := by
      rw [degree_code]
      exact Nat.succ_le_of_lt c.distinguished.pos
    have hle := pow_le_pow_right₀ (a := (2 * R N + 2) * precision N p) (by exact Nat.mul_pos (by omega) hP) hd
    rw [pow_one] at hle
    have hl : 2 * precision N p ≤ mesh N p := by
      unfold mesh factor
      have hmul := Nat.le_mul_of_pos_left (4 * ((2 * R N + 2) * precision N p) ^ degree N) hD
      apply le_trans _ hmul
      nlinarith
    unfold error
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hl
  refine ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true ?_⟩,hzi.trans hr⟩
  rw [passes_iff β (precision_pos N p) (mesh_pos N p), norm_aeval_eq_product hβ c]
  rw [degree_code] at he
  exact (residual_small c.value i (by positivity) hm hb hzi).trans he

include hβ in
theorem covers : Cover N c.value := by
  refine ⟨grid_sound hβ c, grid_complete hβ c, ?_⟩
  intro i j hne
  have h := J_pos N
  have he : 8 * radius N = 1 / (J N : ℝ) := by
    simp only [radius, coarse, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [he]
  exact root_separation hβ (c.root i) (c.root j) (fun eq => hne (c.injective eq))

end LambertDigits.Pisot.Rates.Effective.Grid
