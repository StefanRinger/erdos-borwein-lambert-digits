import LambertDigits.Pisot.Geometry.Cube

/-!
# The exact alphabet of nonempty shifted-cube itinerary atoms

The alphabet filters the entire finite word type by actual nonemptiness
of its torus fibre. Thus boundary words are included with the same
half-open convention as the partition. The natural-word alphabet is an
injective relabelling of exactly these words.

No cardinality growth estimate or entropy-rate assertion is made here.
In particular, this does not prove (M2).
-/

noncomputable section

namespace LambertDigits.Pisot.Geometry

/-- Precisely the words attained by an actual torus point. -/
def cubeItineraryAlphabet {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ) (r : ℕ) :
    Finset (Fin r → (Fin q → Fin J)) := by
  classical
  exact Finset.univ.filter (fun w => (cubeItineraryAtom A J hJ θ r w).Nonempty)

theorem mem_cubeItineraryAlphabet_iff {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ) (r : ℕ)
    (w : Fin r → (Fin q → Fin J)) :
    w ∈ cubeItineraryAlphabet A J hJ θ r ↔
      ∃ x : UnitAddTorus (Fin q), cubeItinerary A J hJ θ x r 0 = w := by
  classical
  constructor
  · intro hw
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx⟩⟩

/-- Starting the itinerary at time `m` is the itinerary of the true iterate. -/
theorem cubeItinerary_shift_start {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ)
    (x : UnitAddTorus (Fin q)) (r m : ℕ) :
    cubeItinerary A J hJ θ x r m =
      cubeItinerary A J hJ θ ((integerTorusEndomorphism A)^[m] x) r 0 := by
  funext k
  have hit : (integerTorusEndomorphism A)^[m + k.val] x =
      (integerTorusEndomorphism A)^[k.val] ((integerTorusEndomorphism A)^[m] x) := by
    rw [Nat.add_comm m k.val, Function.iterate_add_apply]
  simpa only [cubeItinerary, Nat.zero_add] using
    congrArg (cubeLabel J hJ θ) hit

theorem cubeItinerary_mem_alphabet {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ)
    (x : UnitAddTorus (Fin q)) (r m : ℕ) :
    cubeItinerary A J hJ θ x r m ∈ cubeItineraryAlphabet A J hJ θ r := by
  apply (mem_cubeItineraryAlphabet_iff A J hJ θ r _).mpr
  exact ⟨(integerTorusEndomorphism A)^[m] x,
    (cubeItinerary_shift_start A J hJ θ x r m).symm⟩

/-- Apply the lossless symbol code at each word position. -/
def cubeWordCode {q J r : ℕ} (w : Fin r → (Fin q → Fin J)) : Fin r → ℕ :=
  fun k => cubeSymbolCode (w k)

theorem cubeWordCode_injective {q J r : ℕ} :
    Function.Injective (cubeWordCode (q := q) (J := J) (r := r)) := by
  intro u v huv
  funext k
  exact cubeSymbolCode_injective (congrFun huv k)

def cubeWordCodeEmbedding (q J r : ℕ) :
    (Fin r → (Fin q → Fin J)) ↪ (Fin r → ℕ) where
  toFun := cubeWordCode
  inj' := cubeWordCode_injective

/-- Literal alphabet field `r → θ → Finset (Fin r → ℕ)` for the frame. -/
def cubeFrameAlphabet {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (r : ℕ) (θ : CubeTheta q J) : Finset (Fin r → ℕ) :=
  (cubeItineraryAlphabet A J hJ θ.val r).map (cubeWordCodeEmbedding q J r)

/-- Membership excludes every spurious code: a real torus point must realize the word. -/
theorem mem_cubeFrameAlphabet_iff {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (r : ℕ) (θ : CubeTheta q J) (c : Fin r → ℕ) :
    c ∈ cubeFrameAlphabet A J hJ r θ ↔
      ∃ x : UnitAddTorus (Fin q), c = cubeWordCode (cubeItinerary A J hJ θ.val x r 0) := by
  constructor
  · intro hc
    obtain ⟨w, hw, hcode⟩ := Finset.mem_map.mp hc
    obtain ⟨x, hx⟩ := (mem_cubeItineraryAlphabet_iff A J hJ θ.val r w).mp hw
    refine ⟨x, ?_⟩
    rw [hx]
    exact hcode.symm
  · rintro ⟨x, hx⟩
    apply Finset.mem_map.mpr
    refine ⟨cubeItinerary A J hJ θ.val x r 0, ?_, ?_⟩
    · exact (mem_cubeItineraryAlphabet_iff A J hJ θ.val r _).mpr ⟨x, rfl⟩
    · exact hx.symm

/-- Every actual frame name is in the exact nonempty-atom alphabet. -/
theorem cubeFrameSymbols_word_mem_alphabet {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (x : UnitAddTorus (Fin q)) (θ : CubeTheta q J) (r m : ℕ) :
    (fun k : Fin r => cubeFrameSymbols A J hJ x θ (m + k.val)) ∈
      cubeFrameAlphabet A J hJ r θ := by
  apply (mem_cubeFrameAlphabet_iff A J hJ r θ _).mpr
  refine ⟨(integerTorusEndomorphism A)^[m] x, ?_⟩
  change cubeWordCode (cubeItinerary A J hJ θ.val x r m) =
    cubeWordCode (cubeItinerary A J hJ θ.val ((integerTorusEndomorphism A)^[m] x) r 0)
  exact congrArg cubeWordCode (cubeItinerary_shift_start A J hJ θ.val x r m)

/-- The natural relabelling preserves the number of nonempty itinerary atoms exactly. -/
theorem card_cubeFrameAlphabet {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (r : ℕ) (θ : CubeTheta q J) :
    (cubeFrameAlphabet A J hJ r θ).card =
      (cubeItineraryAlphabet A J hJ θ.val r).card :=
  Finset.card_map _

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.mem_cubeItineraryAlphabet_iff
#print axioms LambertDigits.Pisot.Geometry.cubeItinerary_mem_alphabet
#print axioms LambertDigits.Pisot.Geometry.cubeWordCode_injective
#print axioms LambertDigits.Pisot.Geometry.mem_cubeFrameAlphabet_iff
#print axioms LambertDigits.Pisot.Geometry.cubeFrameSymbols_word_mem_alphabet
#print axioms LambertDigits.Pisot.Geometry.card_cubeFrameAlphabet
