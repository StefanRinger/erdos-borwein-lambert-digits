import LambertDigits.Pisot.Effective.GridSelection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! # A single numbering of the roots for all precisions -/

noncomputable section
namespace LambertDigits.Pisot.Rates.Effective.Grid

def radius (n : ℕ) : ℝ := 1 / (coarse n : ℝ)
def error (n p : ℕ) : ℝ := 1 / (precision n p : ℝ)
def image (n p : ℕ) (x : Point) := point (mesh n p) x

theorem error_le (n p : ℕ) : error n p ≤ radius n := by
  have hc := coarse_pos n
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.le_mul_of_pos_right (coarse n) (dyadic_pos p))

theorem radius_pos (n : ℕ) : 0 < radius n := by
  have := coarse_pos n
  unfold radius
  positivity

theorem near_image (n p : ℕ) (x y : Point) :
    near (coarse n) (mesh n 0) (mesh n p) x y ↔
      ‖image n 0 x - image n p y‖ ≤ 2 * radius n := by
  rw [near_iff (coarse_pos n) (mesh_pos n 0) (mesh_pos n p), radius, ← mul_div_assoc, mul_one]
  rfl

structure Cover (n : ℕ) {d : ℕ} (f : Fin d → ℂ) : Prop where
  sound : ∀ p, ∀ z ∈ hits n p, ∃ i, ‖image n p z - f i‖ ≤ error n p
  complete : ∀ p i, ∃ z ∈ hits n p, ‖image n p z - f i‖ ≤ error n p
  gap : ∀ i j, i ≠ j → 8 * radius n ≤ ‖f i - f j‖

variable {n d : ℕ} {f : Fin d → ℂ}

theorem Cover.enough (h : Cover n f) : d ≤ (anchors n).length := by
  have ex (i : Fin d) :
      ∃ j : Fin (anchors n).length,
        ‖image n 0 ((anchors n).get j) - f i‖ ≤ 3 * radius n := by
    obtain ⟨x,hx,hxi⟩ := h.complete 0 i
    obtain ⟨y,hy,hxy⟩ := (anchor_spec n).2.2 x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
    refine ⟨j,(norm_sub_le_norm_sub_add_norm_sub _ (image n 0 x) _).trans ?_⟩
    rw [norm_sub_rev _ (image n 0 x)]
    linarith [(near_image n 0 _ _).mp hxy, error_le n 0]
  choose j hj using ex
  have inj : Function.Injective j := by
    intro u v he
    by_contra hne
    have hu := hj u
    rw [he, norm_sub_rev] at hu
    linarith [h.gap u v hne, hj v, radius_pos n,
      norm_sub_le_norm_sub_add_norm_sub (f u) (image n 0 ((anchors n).get (j v))) (f v)]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective j inj

def anchor (n i : ℕ) := (anchors n).getD i (0,0)

theorem anchor_eq {i : ℕ} (hi : i < (anchors n).length) : anchor n i = (anchors n)[i] := by
  simp only [anchor, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem Cover.indexing (h : Cover n f) :
    ∃ e : Fin d ≃ Fin d, ∀ i, ‖image n 0 (anchor n i.val) - f (e i)‖ ≤ radius n := by
  have ex (i : Fin d) : ∃ j, ‖image n 0 (anchor n i.val) - f j‖ ≤ radius n := by
    have hm : anchor n i.val ∈ anchors n := by
      rw [anchor_eq (i.isLt.trans_le h.enough)]
      exact List.getElem_mem _
    obtain ⟨j,hj⟩ := h.sound 0 _ ((anchor_spec n).1 hm)
    exact ⟨j,hj.trans (error_le n 0)⟩
  choose e he using ex
  have sep (i j : Fin d) (hij : i < j) (eq : e i = e j) : False := by
    have hi := he i
    have hj := he j
    rw [eq] at hi
    rw [norm_sub_rev] at hj
    have hn := (near_image n 0 (anchor n i.val) (anchor n j.val)).mpr (by
      linarith [norm_sub_le_norm_sub_add_norm_sub
        (image n 0 (anchor n i.val)) (f (e j)) (image n 0 (anchor n j.val))])
    rw [anchor_eq (i.isLt.trans_le h.enough), anchor_eq (j.isLt.trans_le h.enough)] at hn
    exact List.pairwise_iff_getElem.mp (anchor_spec n).2.1 _ _ _ _ hij hn
  have inj : Function.Injective e := by
    intro i j eq
    rcases lt_trichotomy i j with hl|heq|hg
    · exact (sep i j hl eq).elim
    · exact heq
    · exact (sep j i hg eq.symm).elim
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj),he⟩

end LambertDigits.Pisot.Rates.Effective.Grid
