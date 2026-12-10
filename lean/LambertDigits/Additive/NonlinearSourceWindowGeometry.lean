import LambertDigits.Additive.NonlinearSourceCounts
import LambertDigits.Poisson.Hits.WindowCharacteristic

/-! # Genuine nonlinear source windows and their literal restored cells -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the full source count at a genuinely coded original cell. -/
def nonlinearFullCount (w : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell n : ℕ)
    (c : Fin (ds.card*(ell-x₀))) : ℕ :=
  let dx := ((cellsEncoding ds x₀ ell).symm c).val
  H w (coverIndex dx.1 n+dx.2)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the exceptional cells are precisely those with a genuine exterior source. -/
def nonlinearExteriorCells (w : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L n : ℕ) :
    Finset (Fin (ds.card*(ell-x₀))) :=
  univ.filter (fun c => let dx := ((cellsEncoding ds x₀ ell).symm c).val
    TameModel.outsideHits w (coverIndex dx.1 n) L dx.2)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
outside the real exterior-source cells the full inner path counts H exactly. -/
theorem nonlinearFullCountEqOutside (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (hpos : ∀d∈ds,0<d)
    (hcover : ∀d∈ds,∀j∈Icc 1 L,sourceShift d a j∈T)
    (c : Fin (ds.card*(ell-x₀))) (hc : c∉nonlinearExteriorCells w ds x₀ ell L n) :
    ReadField.hits (nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True)) c=
      nonlinearFullCount w ds x₀ ell n c := by
  rw [nonlinearFullSourceHitsEqInner w ds T x₀ ell L a n hpos hcover]
  apply arithmeticInnerCountEqH
  simpa only [nonlinearExteriorCells,mem_filter,mem_univ,true_and] using hc

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the original consecutive cell code gives the actual consecutive H-word. -/
theorem nonlinearFullCountWindow (w : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell R n : ℕ)
    (d : {d // d∈ds}) (x : {x // x∈Ioc x₀ (ell-R)}) (j : Fin R) :
    nonlinearFullCount w ds x₀ ell n (windowFromPair ds x₀ ell R d x j)=
      H w (coverIndex d.val n+x.val+(j.val+1)) := by
  simp only [nonlinearFullCount,windowFromPair,encodedWindow,
    Equiv.symm_apply_apply,windowCell,Nat.add_assoc]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the genuine exterior-cell cardinality is the exact original double sum. -/
theorem nonlinearExteriorCellsCard (w : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L n : ℕ) :
    ((nonlinearExteriorCells w ds x₀ ell L n).card : ℝ)=
      ∑d∈ds,∑x∈Ioc x₀ ell,
        if TameModel.outsideHits w (coverIndex d n) L x then (1 : ℝ) else 0 := by
  simp only [nonlinearExteriorCells,card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]
  have he := sum_cells_encoding ds x₀ ell
    (fun dx => if TameModel.outsideHits w (coverIndex dx.1 n) L dx.2 then (1 : ℝ) else 0)
  simpa only [cells,sum_product] using he

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
every masked source path is a literal subpath of the full inner source path. -/
theorem nonlinearSourcePathSubsetFull (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) (i : Fin T.card) :
    nonlinearSourcePath w ds T x₀ ell L a n read i⊆
      nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True) i := by
  rw [nonlinearSourcePathEqIte]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the literal list differences cost at most the true original discarded incidences. -/
theorem nonlinearSourceDifferenceSumLe (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) :
    (∑i : Fin T.card,((nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True) i\
      nonlinearSourcePath w ds T x₀ ell L a n read i).card : ℝ))≤
      ∑t∈T,if read t then (0 : ℝ) else (shiftIncidences ds L a t).card := by
  calc
    _ ≤ ∑i : Fin T.card,if read (coloredOffsetEquiv T i).val then (0 : ℝ)
        else (shiftIncidences ds L a (coloredOffsetEquiv T i).val).card := by
      apply sum_le_sum
      intro i hi
      rw [nonlinearSourcePathEqIte w ds T x₀ ell L a n read i]
      split_ifs
      · simp
      · simp only [sdiff_empty]
        exact_mod_cast nonlinearSourcePathCardLe w ds T x₀ ell L a n (fun _ => True) i
    _ = _ := by
      rw [←sum_coe_sort T]
      exact Fintype.sum_equiv (coloredOffsetEquiv T) _ _ (fun _ => rfl)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the pointwise joint source-window restoration keeps the norm before all
window averaging and charges precisely real deletions and exterior cells. -/
theorem nonlinearSourceWindowRestoration (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) (hpos : ∀d∈ds,0<d)
    (hcover : ∀d∈ds,∀j∈Icc 1 L,sourceShift d a j∈T)
    (R : ℕ) (hR : 0<R) (Psi : (Fin R→ℕ)→ℂ) (hPsi : ∀v,‖Psi v‖≤1) :
    (∑v∈windowFamily ds x₀ ell R,
      ‖Psi (fun j => ReadField.hits (nonlinearSourcePath w ds T x₀ ell L a n read) (v j))-
        Psi (fun j => nonlinearFullCount w ds x₀ ell n (v j))‖)/
      (windowFamily ds x₀ ell R).card≤
      2*R*((∑t∈T,if read t then (0 : ℝ) else (shiftIncidences ds L a t).card)+
        (nonlinearExteriorCells w ds x₀ ell L n).card)/(windowFamily ds x₀ ell R).card := by
  let V := windowFamily ds x₀ ell R
  let inner := nonlinearSourcePath w ds T x₀ ell L a n (fun _ => True)
  let kept := nonlinearSourcePath w ds T x₀ ell L a n read
  have hdel := window_test_deviation_mean_lists_recovery V R
    (fun c => window_family_overlap ds x₀ ell R hR c) kept inner
    (nonlinearSourcePathSubsetFull w ds T x₀ ell L a n read)
    Psi 1 (by norm_num) hPsi
  have hdiff := nonlinearSourceDifferenceSumLe w ds T x₀ ell L a n read
  have hout := window_test_deviation_mean_le V (nonlinearExteriorCells w ds x₀ ell L n) R
    (fun c _ => window_family_overlap ds x₀ ell R hR c)
    (ReadField.hits inner) (nonlinearFullCount w ds x₀ ell n) Psi 1 (by norm_num) hPsi
    (fun c hc => nonlinearFullCountEqOutside w ds T x₀ ell L a n hpos hcover c hc)
  simp only [mul_one] at hdel hout
  have hdel' := hdel.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ)≤2*R)) (Nat.cast_nonneg V.card))
  have ht : (∑v∈V,‖Psi (fun j => ReadField.hits kept (v j))-
      Psi (fun j => nonlinearFullCount w ds x₀ ell n (v j))‖)/V.card≤
      (∑v∈V,‖Psi (fun j => ReadField.hits kept (v j))-
        Psi (fun j => ReadField.hits inner (v j))‖)/V.card+
      (∑v∈V,‖Psi (fun j => ReadField.hits inner (v j))-
        Psi (fun j => nonlinearFullCount w ds x₀ ell n (v j))‖)/V.card := by
    rw [←add_div,←sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun v _ =>
      norm_sub_le_norm_sub_add_norm_sub _ _ _) (Nat.cast_nonneg _)
  exact ht.trans ((add_le_add hdel' hout).trans_eq (by ring))

end LambertDigits.Additive
#print axioms LambertDigits.Additive.nonlinearSourceWindowRestoration
