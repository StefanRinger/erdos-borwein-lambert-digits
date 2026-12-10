import LambertDigits.Pisot.Effective.GridComplex

/-! # Separation and covering by the representatives of a finite grid -/

namespace LambertDigits.Pisot.Rates.Effective.Grid

theorem dyadic_pos (p : ℕ) : 0 < dyadic p := pow_pos (by decide) _

theorem coarse_pos (n : ℕ) : 0 < coarse n := Nat.mul_pos (by decide) (J_pos n)

theorem precision_pos (n p : ℕ) : 0 < precision n p :=
  Nat.mul_pos (coarse_pos n) (dyadic_pos p)

theorem factor_pos (n p : ℕ) : 0 < factor n p := by
  have := precision_pos n p
  unfold factor
  positivity

theorem mesh_pos (n p : ℕ) : 0 < mesh n p := Nat.mul_pos (dyadic_pos p) (factor_pos n p)

theorem mem_nearby {t a b : ℕ} {x z : Point} {l : List Point} :
    z ∈ nearby t a b x l ↔ z ∈ l ∧ near t a b x z := by
  simp [nearby]

theorem first_nearby {t a b : ℕ} {x : Point} {l : List Point}
    (h : nearby t a b x l ≠ []) :
    let y := (nearby t a b x l).head?.getD (0,0)
    y ∈ l ∧ near t a b x y := by
  apply mem_nearby.mp
  generalize nearby t a b x l = u at *
  cases u <;> simp_all

theorem separate_spec {t m : ℕ} (ht : 0 < t) (hm : 0 < m) (l : List Point) :
    separate t m l ⊆ l ∧
    (separate t m l).Pairwise (fun x y => ¬ near t m m x y) ∧
    ∀ x ∈ l, ∃ y ∈ separate t m l, near t m m x y := by
  induction l with
  | nil => simp [separate]
  | cons x l ih =>
    obtain ⟨hs,hp,hc⟩ := ih
    have he : separate t m (x :: l) =
        if nearby t m m x (separate t m l) = [] then x :: separate t m l
        else separate t m l := rfl
    rw [he]
    split
    next h =>
      refine ⟨List.cons_subset_cons x hs, List.pairwise_cons.mpr ⟨?_,hp⟩, ?_⟩
      · intro y hy hn
        have hh := mem_nearby.mpr ⟨hy,hn⟩
        rw [h] at hh
        exact List.not_mem_nil hh
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · refine ⟨z,List.mem_cons_self, (near_iff ht hm hm _ _).mpr ?_⟩
          rw [sub_self, norm_zero]
          positivity
        · obtain ⟨y,hy,he'⟩ := hc z hz
          exact ⟨y,List.mem_cons_of_mem _ hy,he'⟩
    next h =>
      refine ⟨fun _ hi => List.mem_cons_of_mem _ (hs hi), hp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨_,first_nearby h⟩
      · exact hc z hz

theorem anchor_spec (n : ℕ) :
    anchors n ⊆ hits n 0 ∧
    (anchors n).Pairwise (fun x y => ¬ near (coarse n) (mesh n 0) (mesh n 0) x y) ∧
    ∀ x ∈ hits n 0, ∃ y ∈ anchors n, near (coarse n) (mesh n 0) (mesh n 0) x y :=
  separate_spec (coarse_pos n) (mesh_pos n 0) (hits n 0)

end LambertDigits.Pisot.Rates.Effective.Grid
