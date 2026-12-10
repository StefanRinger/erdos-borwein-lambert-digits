import LambertDigits.Certificates.PureExcessDirectLists
import LambertDigits.Binary.ProxyPhases

/-! Geometry at the original dilation scale for arbitrary positive r and t. -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Certificates.PureDirectLists
open LambertDigits.Arithmetic.Model LambertDigits.Binary

theorem omega_list_inter_le {r t : ℕ} (hr : 0 < r) {ds full : Finset ℕ} {D : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D)
    {x₀ ell L s u u' y y' m₁ B₁ : ℕ} {good : Prop} (A : ℕ → ℕ)
    (hA : ∀ v, A v ≠ 0) (hdA : ∀ d ∈ ds, ∀ v, d ∣ s+v → d ∣ A v)
    (huu' : u ≠ u') :
    (list r t ds x₀ ell L s (fun d v => LambertDigits.Arithmetic.Model.omega (A v/d))
      (arithRetained good full D s m₁ B₁ A) u y ∩
     list r t ds x₀ ell L s (fun d v => LambertDigits.Arithmetic.Model.omega (A v/d))
      (arithRetained good full D s m₁ B₁ A) u' y').card ≤ 2*(t*B₁)+1 := by
  apply list_inter_le hr hpos huu'
    (fun v => (largePrimeFactors D (A v)).card)
    (fun d v => (smallPrimeFactors D (A v/d)).card)
  · intro d hd v _ hdv
    exact omega_div_split (hA v) (hpos d hd) (hdA d hd v hdv) (hbound d hd)
  · intro d hd v hv hdv
    exact (small_prime_factors_card_div_le (hA v) (hdA d hd v hdv)).trans hv.2.2

/-- The original incidence, source and deletion budgets suffice. -/
theorem geometry_general_pure {S : Type} [Fintype S] {r t : ℕ}
    (hr : 0 < r) (ht : 0 < t)
    {ds full : Finset ℕ} {D x₀ ell L m₁ B₁ : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D) (hsub : ds ⊆ full)
    (sValue : S → ℕ) (good : S → Prop) (A : S → ℕ → ℕ)
    (hA : ∀ s v, A s v ≠ 0)
    (hdA : ∀ s d, d ∈ ds → ∀ v, d ∣ sValue s+v → d ∣ A s v)
    (F : ReadField S (ds.card*(r*ell-r*x₀)) (D*(L+1)+1))
    (hzul : ∀ s i, F.admissible s i =
      alphabet r t ds x₀ ell L (sValue s) (fun d v => LambertDigits.Arithmetic.Model.omega (A s v/d))
        (arithRetained (good s) full D (sValue s) m₁ B₁ (A s)) i.val) :
    Geometry F (ds.card*L) (2*(t*B₁)+1) m₁
      (fun s i => listsMultiplicity ds L (sValue s)
        (arithRetained (good s) full D (sValue s) m₁ B₁ (A s)) i.val) := by
  constructor
  · intro s i z hz
    rw [hzul s i] at hz
    obtain ⟨y,rfl⟩ := (mem_alphabet_iff ht).mp hz
    rw [card_list]
    exact card_rawList_le _ _ _ _ _ _ _ _ _ _ _
  · intro s
    simpa only [Fin.sum_univ_eq_sum_range] using
      sum_lists_multiplicity_le ds (range (D*(L+1)+1)) L (sValue s)
        (arithRetained (good s) full D (sValue s) m₁ B₁ (A s))
  · intro s i
    exact lists_multiplicity_le_to_deletion hpos hsub L (sValue s) m₁
      (arithRetained (good s) full D (sValue s) m₁ B₁ (A s))
      (fun _ hi => hi.2.1) i.val
  · intro s i j hij z hz z' hz'
    rw [hzul s i] at hz
    rw [hzul s j] at hz'
    obtain ⟨y,rfl⟩ := (mem_alphabet_iff ht).mp hz
    obtain ⟨y',rfl⟩ := (mem_alphabet_iff ht).mp hz'
    exact omega_list_inter_le hr hpos hbound (A s) (hA s) (hdA s)
      (fun h => hij (Fin.ext h))
  · omega

/-- The restored original source lands at its true height and subcell. -/
theorem rawList_physical_landing {r t : ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s u y d z n b : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hz : (d,z) ∈ rawList r t ds x₀ ell L s κ keep u y)
    (hsource : n = b+positionsIndex d s u)
    (hread : LambertDigits.Digits.Laws.omega n = y+κ d u) :
    (r : ℤ)*proxyHeight r t n - proxySubcell r t n = (r : ℤ)*b+z := by
  obtain ⟨_,hd,_,_,j,_,_,hj,hland⟩ := mem_rawList_iff.mp hz
  rw [positions_index_eq (hpos d hd) hj] at hsource
  have hlandZ : (z : ℤ)+(t : ℤ)*((y : ℤ)+κ d u) = (r : ℤ)*j := by
    exact_mod_cast hland
  have hsourceZ : (n : ℤ) = (b : ℤ)+j := by exact_mod_cast hsource
  have hid := proxy_lattice_identity r t n
  rw [hread] at hid
  push_cast at hid
  nlinarith

end LambertDigits.Certificates.PureDirectLists

#print axioms LambertDigits.Certificates.PureDirectLists.geometry_general_pure
#print axioms LambertDigits.Certificates.PureDirectLists.rawList_physical_landing
