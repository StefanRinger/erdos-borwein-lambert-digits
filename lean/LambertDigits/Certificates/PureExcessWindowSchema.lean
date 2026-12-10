import LambertDigits.Certificates.PureExcessWindowData

/-! Full finite-mark window geometry on the original physical cells. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectWindows
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary PureDirectModel

set_option backward.isDefEq.respectTransparency false

theorem list_window_single_hit (r t : ℕ) (ds : Finset ℕ)
    (x₀ ell R L s : ℕ) (hpos : ∀ d ∈ ds, 0 < d)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ)
    (v : {v // v ∈ windowStarts ds (r*x₀) (r*ell) R}) :
    (univ.filter fun j => encodedWindow ds (r*x₀) (r*ell) R v j ∈
      PureDirectLists.list r t ds x₀ ell L s κ keep u y).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj j' hj'
  have hm := (mem_filter.mp hj).2
  have hm' := (mem_filter.mp hj').2
  have hraw := (mem_encode_list_iff
    (PureDirectLists.rawList r t ds x₀ ell L s κ keep u y) _).mp hm
  have hraw' := (mem_encode_list_iff
    (PureDirectLists.rawList r t ds x₀ ell L s κ keep u y) _).mp hm'
  simp only [encodedWindow, Equiv.symm_apply_apply, windowCell] at hraw hraw'
  have he := PureDirectLists.rawList_one_cell_per_word hpos hraw hraw'
  apply Fin.ext
  omega

def heightSchema {t : ℕ} (r : ℕ) (ht : 0 < t) (Y η : ℝ)
    (R : ℕ) (hR : 0 < R) (hwide : 2*R ≤ r*ell Y-r*x0 Y)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.WindowScheme (arithToKernel (PureDirectModel.coupledField r ht Y η good K))
      R (1/2) R where
  window := fun _ => windowFamily (words Y η) (r*x0 Y) (r*ell Y) R
  distinct := by
    intro s v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact encoded_window_distinct _ _ _ _ z
  density := fun _ => window_family_density _ _ _ _ hR hwide
  overlap := by
    intro s v
    exact_mod_cast window_family_overlap _ _ _ _ hR v
  singleHits := by
    intro s i z hz v hv
    have hz' : z ∈ sourceAlphabet r t Y η good s i := hz
    obtain ⟨y,rfl⟩ := (PureDirectLists.mem_alphabet_iff ht).mp hz'
    obtain ⟨start,_,rfl⟩ := mem_image.mp hv
    exact list_window_single_hit r t (words Y η) (x0 Y) (ell Y) R
      (LPrime Y) s.val (fun _ hd => dilations_pos hd)
      (kappa Y s) (retained Y good s) i.val y start

def markedSchema {t G : ℕ} (r : ℕ) (ht : 0 < t) (hG : 0 < G)
    (Y η : ℝ) (R : ℕ) (hR : 0 < R) (hwide : 2*R ≤ r*ell Y-r*x0 Y)
    (good : Fin (Q Y) → Prop)
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.WindowScheme
      (arithToKernel (PureDirectMarked.coupledField r ht Y η good label K))
      (R*G) ((1/2 : ℝ)/G) R := by
  apply windowSchemeWithMarks
    (arithToKernel (PureDirectModel.coupledField r ht Y η good K))
    (arithToKernel (PureDirectMarked.coupledField r ht Y η good label K))
    (heightSchema r ht Y η R hR hwide good K) hG
  · intro s i z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [marks_list_projection_lift]
    exact hv
  · intro s i z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact marks_list_lift_proj_inj_on _ _

theorem physical_window_width {r : ℕ} (hr : 0 < r) (R : ℕ) :
    ∀ᶠ Y : ℝ in atTop, 2*R ≤ r*ell Y-r*x0 Y := by
  filter_upwards [minus_window_width_eventually R] with Y hY
  rw [← Nat.mul_sub_left_distrib]
  exact hY.trans (Nat.le_mul_of_pos_left _ hr)

theorem schema_eventually {r t G : ℕ} (hr : 0 < r) (ht : 0 < t) (hG : 0 < G)
    (R : ℕ) (hR : 0 < R) {l : Filter ℝ} (hl : l ≤ atTop)
    (label : ∀ Y, Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y (1/2)) → Fin G)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r Y (1/2)*G) (k Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y=PureDirectMarked.coupledField r ht Y (1/2) (goodClass Y) (label Y) K) :
    ∀ᶠ Y in l, ∃ W : LambertDigits.Probability.WindowScheme (arithToKernel (F Y))
      (R*G) ((1/2 : ℝ)/G) R, W.window=fun _ => windows r G R Y := by
  filter_upwards [hF,(physical_window_width hr R).filter_mono hl] with Y hFY hwide
  obtain ⟨K,hK⟩ := hFY
  rw [hK]
  exact ⟨markedSchema r ht hG Y (1/2) R hR hwide (goodClass Y) (label Y) K,rfl⟩

def nullField (r G : ℕ) (Y : ℝ) :
    ReadField (Fin (Q Y)) (cellCount r Y (1/2)*G) (k Y) where
  π := initialWeight Y
  admissible := fun _ _ => {∅}
  P := fun _ x => if x=(fun _ => ∅) then 1 else 0
  q := fun _ _ z => if z=∅ then 1 else 0
  π_nonneg := initial_weight_nonneg Y
  π_sum := initial_weight_sum Y
  P_nonneg := by intro s x; split_ifs <;> norm_num
  P_sum := by intro s; simp
  pAdmissible := by
    intro s x hx i
    by_cases h : x=(fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx
  q_nonneg := by intro s i z; split_ifs <;> norm_num
  q_sum := by intro s i; simp
  qAdmissible := by intro s i z hz; simp only [mem_singleton] at hz; simp [hz]
  P_ll_q := by
    intro s x hx i
    by_cases h : x=(fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx

def modelFamily {t G : ℕ} (r : ℕ) (ht : 0 < t) (Y : ℝ)
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y (1/2)) → Fin G) :
    ReadField (Fin (Q Y)) (cellCount r Y (1/2)*G) (k Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) then
    PureDirectMarked.coupledField r ht Y (1/2) (goodClass Y) label (Classical.choice h)
  else nullField r G Y

theorem modelFamily_eventually {t G : ℕ} (r : ℕ) (ht : 0 < t) (h26 : modelLemma26)
    (label : ∀ Y, Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y (1/2)) → Fin G) :
    ∀ᶠ Y : ℝ in atTop, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      modelFamily r ht Y (label Y)=
        PureDirectMarked.coupledField r ht Y (1/2) (goodClass Y) (label Y) K := by
  obtain ⟨Y₀,_,hY₀⟩ := h26
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h,by simp only [modelFamily,dif_pos h]⟩

#print axioms list_window_single_hit
#print axioms schema_eventually
#print axioms modelFamily_eventually

end LambertDigits.Certificates.PureDirectWindows
