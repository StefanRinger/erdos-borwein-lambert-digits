import LambertDigits.Pisot.Parry.Cylinder

/-!
# Full subcylinders by appending zeros

Every nonempty actual greedy cylinder contains a full subcylinder whose
length is at least `1 / β` of its own. Choosing the suffix length uses
only the Archimedean power estimate.
-/

noncomputable section

open MeasureTheory

namespace LambertDigits.Pisot.Parry

open LambertDigits.Pisot.Geometry

theorem greedyCylinderLeft_zero (β : ℝ) (r : ℕ) :
    greedyCylinderLeft β r (fun _ => 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [greedyCylinderLeft, Nat.cast_zero, ih, zero_add, zero_div]

theorem greedyCylinderRight_zero {β : ℝ} (hβ : 1 < β) (r : ℕ) :
    greedyCylinderRight β r (fun _ => 0) = (β ^ r)⁻¹ := by
  induction r with
  | zero => simp [greedyCylinderRight]
  | succ r ih =>
    simp only [greedyCylinderRight, Nat.cast_zero, ih, zero_add]
    have heq : (β ^ r)⁻¹ / β = (β ^ (r + 1))⁻¹ := by
      simp only [pow_succ, mul_inv_rev, div_eq_mul_inv]
      ring
    rw [heq]
    exact min_eq_right (inv_le_one_of_one_le₀ (one_le_pow₀ hβ.le))

theorem greedyCylinder_zero {β : ℝ} (hβ : 1 < β) (r : ℕ) :
    greedyCylinder β r (fun _ => 0) = Set.Ico (0 : ℝ) ((β ^ r)⁻¹) := by
  rw [greedyCylinder_eq_Ico (lt_trans zero_lt_one hβ), greedyCylinderLeft_zero,
    greedyCylinderRight_zero hβ]

theorem greedyWord_add_eq_iff (β x : ℝ) (r k : ℕ)
    (w : Fin r → ℕ) (v : Fin k → ℕ) :
    greedyWord β x (r + k) 0 = Fin.addCases w v ↔
      greedyWord β x r 0 = w ∧ greedyWord β ((betaMap β)^[r] x) k 0 = v := by
  constructor
  · intro h
    constructor
    · funext i
      simpa only [greedyWord, Nat.zero_add, Fin.val_castAdd, Fin.addCases_left]
        using congrFun h (Fin.castAdd k i)
    · funext i
      simpa only [greedyWord, Nat.zero_add, Fin.val_natAdd, Fin.addCases_right,
        greedyDigit_iterate, Nat.add_comm (i : ℕ) r]
        using congrFun h (Fin.natAdd r i)
  · rintro ⟨hw, hv⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [greedyWord, Nat.zero_add, Fin.val_castAdd, Fin.addCases_left]
        using congrFun hw j
    · simpa only [greedyWord, Nat.zero_add, Fin.val_natAdd, Fin.addCases_right,
        greedyDigit_iterate, Nat.add_comm (j : ℕ) r] using congrFun hv j

theorem mem_greedyCylinder_append_iff (β x : ℝ) (r k : ℕ)
    (w : Fin r → ℕ) (v : Fin k → ℕ) :
    x ∈ greedyCylinder β (r + k) (Fin.addCases w v) ↔
      x ∈ greedyCylinder β r w ∧
        (betaMap β)^[r] x ∈ greedyCylinder β k v := by
  constructor
  · intro hx
    obtain ⟨hw, hv⟩ := (greedyWord_add_eq_iff β x r k w v).mp hx.2
    exact ⟨⟨hx.1, hw⟩, ⟨betaMap_iterate_mem_Ico β hx.1 r, hv⟩⟩
  · rintro ⟨hx, ht⟩
    exact ⟨hx.1, (greedyWord_add_eq_iff β x r k w v).mpr ⟨hx.2, ht.2⟩⟩

theorem greedyCylinder_append_zero_eq_Ico {β : ℝ} (hβ : 1 < β)
    (r k : ℕ) (w : Fin r → ℕ) :
    greedyCylinder β (r + k) (Fin.addCases w (fun _ : Fin k => 0)) =
      Set.Ico (greedyCylinderLeft β r w)
        (min (greedyCylinderRight β r w)
          (greedyCylinderLeft β r w + (β ^ (r + k))⁻¹)) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hp : 0 < β ^ r := pow_pos hβ0 r
  have hscale : β ^ r * (β ^ (r + k))⁻¹ = (β ^ k)⁻¹ := by
    rw [pow_add]
    field_simp [ne_of_gt hβ0]
  ext x
  rw [mem_greedyCylinder_append_iff, greedyCylinder_zero hβ]
  constructor
  · rintro ⟨hx, ht⟩
    have hi := hx
    rw [greedyCylinder_eq_Ico hβ0] at hi
    rw [betaMap_iterate_eq_on_greedyCylinder hβ0 r w hx] at ht
    have hsmall : x - greedyCylinderLeft β r w < (β ^ (r + k))⁻¹ := by
      apply (mul_lt_mul_iff_right₀ hp).mp
      simpa only [hscale] using ht.2
    exact ⟨hi.1, lt_min hi.2 (by linarith)⟩
  · intro hx
    have hi : x ∈ greedyCylinder β r w := by
      rw [greedyCylinder_eq_Ico hβ0]
      exact ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    refine ⟨hi, ?_⟩
    rw [betaMap_iterate_eq_on_greedyCylinder hβ0 r w hi]
    refine ⟨mul_nonneg hp.le (sub_nonneg.mpr hx.1), ?_⟩
    have hsmall : x - greedyCylinderLeft β r w < (β ^ (r + k))⁻¹ := by
      have h := hx.2.trans_le (min_le_right _ _)
      linarith
    simpa only [hscale] using mul_lt_mul_of_pos_left hsmall hp

/-- If the appended cylinder has its full geometric length, it maps
onto the complete unit interval. -/
theorem full_image_of_greedyCylinder_eq_Ico {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) (a : ℝ)
    (hI : greedyCylinder β r w = Set.Ico a (a + (β ^ r)⁻¹)) :
    (betaMap β)^[r] '' greedyCylinder β r w = Set.Ico (0 : ℝ) 1 := by
  have hp : 0 < (β ^ r)⁻¹ := inv_pos.mpr (pow_pos hβ r)
  have hends : greedyCylinderLeft β r w = a ∧
      greedyCylinderRight β r w = a + (β ^ r)⁻¹ := by
    apply (Set.Ico_eq_Ico_iff (Or.inr (lt_add_of_pos_right a hp))).mp
    exact (greedyCylinder_eq_Ico hβ r w).symm.trans hI
  rw [betaMap_iterate_image_greedyCylinder hβ, hends.1, hends.2]
  congr 1
  field_simp [ne_of_gt hβ]
  ring

/-- A nonempty cylinder has a full zero extension of relative length at
least `1 / β`. This includes all bases greater than one. -/
theorem exists_full_zero_extension {β : ℝ} (hβ : 1 < β)
    (r : ℕ) (w : Fin r → ℕ) (hw : (greedyCylinder β r w).Nonempty) :
    ∃ k : ℕ,
      greedyCylinder β (r + k) (Fin.addCases w (fun _ : Fin k => 0)) =
        Set.Ico (greedyCylinderLeft β r w)
          (greedyCylinderLeft β r w + (β ^ (r + k))⁻¹) ∧
      greedyCylinder β (r + k) (Fin.addCases w (fun _ : Fin k => 0)) ⊆
        greedyCylinder β r w ∧
      (betaMap β)^[r + k] ''
        greedyCylinder β (r + k) (Fin.addCases w (fun _ : Fin k => 0)) =
          Set.Ico (0 : ℝ) 1 ∧
      (greedyCylinderRight β r w - greedyCylinderLeft β r w) / β ≤
        (β ^ (r + k))⁻¹ := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hp : 0 < β ^ r := pow_pos hβ0 r
  let a := greedyCylinderLeft β r w
  let b := greedyCylinderRight β r w
  let δ := β ^ r * (b - a)
  have hab : a < b := by
    rw [greedyCylinder_eq_Ico hβ0] at hw
    exact Set.nonempty_Ico.mp hw
  have hδ0 : 0 < δ := mul_pos hp (sub_pos.mpr hab)
  have hδ1 : δ ≤ 1 := by
    have hlength := greedyCylinderRight_sub_left_le hβ0 r w
    have hmul := mul_le_mul_of_nonneg_left hlength hp.le
    simpa only [mul_inv_cancel₀ (ne_of_gt hp)] using hmul
  obtain ⟨n, hsmall, hlarge⟩ := exists_nat_pow_near_of_lt_one
    hδ0 hδ1 (inv_pos.mpr hβ0) (inv_lt_one_of_one_lt₀ hβ)
  let k := n + 1
  have hklt : (β ^ k)⁻¹ < δ := by
    simpa only [k, inv_pow] using hsmall
  have hkle : δ / β ≤ (β ^ k)⁻¹ := by
    have hm := mul_le_mul_of_nonneg_right hlarge (inv_nonneg.mpr hβ0.le)
    change δ / β ≤ (β ^ (n + 1))⁻¹
    calc
      δ / β ≤ (β⁻¹) ^ n * β⁻¹ := by simpa only [div_eq_mul_inv] using hm
      _ = (β ^ (n + 1))⁻¹ := by rw [← pow_succ, inv_pow]
  have hscale : (β ^ (r + k))⁻¹ = (β ^ k)⁻¹ / β ^ r := by
    simp only [pow_add, mul_inv_rev, div_eq_mul_inv]
  have hlenlt : (β ^ (r + k))⁻¹ < b - a := by
    rw [hscale]
    apply (div_lt_iff₀ hp).mpr
    simpa only [δ, mul_comm] using hklt
  have hlenle : (b - a) / β ≤ (β ^ (r + k))⁻¹ := by
    rw [hscale]
    apply (le_div_iff₀ hp).mpr
    calc
      ((b - a) / β) * β ^ r = δ / β := by dsimp [δ]; ring
      _ ≤ (β ^ k)⁻¹ := hkle
  have hI : greedyCylinder β (r + k) (Fin.addCases w (fun _ : Fin k => 0)) =
      Set.Ico a (a + (β ^ (r + k))⁻¹) := by
    rw [greedyCylinder_append_zero_eq_Ico hβ]
    change Set.Ico a (min b (a + (β ^ (r + k))⁻¹)) = _
    rw [min_eq_right (by linarith : a + (β ^ (r + k))⁻¹ ≤ b)]
  refine ⟨k, hI, ?_, ?_, hlenle⟩
  · intro x hx
    exact ((mem_greedyCylinder_append_iff β x r k w _).mp hx).1
  · exact full_image_of_greedyCylinder_eq_Ico hβ0 (r + k) _ a hI

/-- Interval form for the density and ergodicity step: a full affine
branch covering at least a `1 / β` fraction of every cylinder. -/
theorem exists_full_interval_in_greedyCylinder {β : ℝ} (hβ : 1 < β)
    (r : ℕ) (w : Fin r → ℕ) (hw : (greedyCylinder β r w).Nonempty) :
    ∃ k : ℕ,
      Set.Ico (greedyCylinderLeft β r w)
        (greedyCylinderLeft β r w + (β ^ (r + k))⁻¹) ⊆
          greedyCylinder β r w ∧
      (greedyCylinderRight β r w - greedyCylinderLeft β r w) / β ≤
        (β ^ (r + k))⁻¹ ∧
      (∀ x ∈ Set.Ico (greedyCylinderLeft β r w)
          (greedyCylinderLeft β r w + (β ^ (r + k))⁻¹),
        (betaMap β)^[r + k] x =
          β ^ (r + k) * (x - greedyCylinderLeft β r w)) ∧
      (betaMap β)^[r + k] ''
        Set.Ico (greedyCylinderLeft β r w)
          (greedyCylinderLeft β r w + (β ^ (r + k))⁻¹) = Set.Ico (0 : ℝ) 1 := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  obtain ⟨k, hI, hsub, himage, hlen⟩ := exists_full_zero_extension hβ r w hw
  have hleft : greedyCylinderLeft β (r + k) (Fin.addCases w (fun _ : Fin k => 0)) =
      greedyCylinderLeft β r w := by
    have hp : 0 < (β ^ (r + k))⁻¹ := inv_pos.mpr (pow_pos hβ0 _)
    exact ((Set.Ico_eq_Ico_iff (Or.inr
      (lt_add_of_pos_right (greedyCylinderLeft β r w) hp))).mp
        ((greedyCylinder_eq_Ico hβ0 (r + k) _).symm.trans hI)).1
  refine ⟨k, ?_, hlen, ?_, ?_⟩
  · simpa only [hI] using hsub
  · intro x hx
    have hx' : x ∈ greedyCylinder β (r + k) (Fin.addCases w (fun _ : Fin k => 0)) := by
      rwa [hI]
    simpa only [hleft] using betaMap_iterate_eq_on_greedyCylinder hβ0 (r + k) _ hx'
  · simpa only [hI] using himage

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.greedyCylinder_zero
#print axioms LambertDigits.Pisot.Parry.greedyCylinder_append_zero_eq_Ico
#print axioms LambertDigits.Pisot.Parry.exists_full_zero_extension
#print axioms LambertDigits.Pisot.Parry.exists_full_interval_in_greedyCylinder
