import RankTwoFiberEntries
import FiniteWindowCoordinates

open scoped ENNReal Matrix

namespace KlausenLattice.RankTwo

abbrev WindowSpace := EuclideanSpace ℂ (Fin 3)

/-- The ordered sites of the finite window, starting at -1. -/
def windowSite (i : Fin 3) : ℤ := (i.val : ℤ) - 1

def window : Finset ℤ := {-1, 0, 1}

private theorem windowSite_mem (i : Fin 3) : windowSite i ∈ window := by
  fin_cases i <;> decide

private noncomputable def windowIndex : Fin 3 ≃ window :=
  Equiv.ofBijective (fun i => ⟨windowSite i, windowSite_mem i⟩) <| by
    constructor
    · intro i j h
      apply Fin.ext
      have h' := congrArg Subtype.val h
      change (i.val : ℤ) - 1 = (j.val : ℤ) - 1 at h'
      omega
    · intro i
      have hi := i.property
      simp only [window, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h
      · exact ⟨0, Subtype.ext (by exact h.symm)⟩
      · exact ⟨1, Subtype.ext (by exact h.symm)⟩
      · exact ⟨2, Subtype.ext (by exact h.symm)⟩

private noncomputable def windowReindex : WindowSpace ≃ₗᵢ[ℂ] EuclideanSpace ℂ window :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ windowIndex

/-- Read the relative coordinates at -1, 0, and 1 in this order. -/
noncomputable def windowRead : RelativeSpace →L[ℂ] WindowSpace :=
  (windowReindex.symm : EuclideanSpace ℂ window →L[ℂ] WindowSpace) ∘L gainRead window

/-- Extend a vector on the three sites by zero. -/
noncomputable def windowInclusion : WindowSpace →L[ℂ] RelativeSpace :=
  gainInclusion window ∘L (windowReindex : WindowSpace →L[ℂ] EuclideanSpace ℂ window)

@[simp] theorem windowRead_apply (u : RelativeSpace) (i : Fin 3) :
    (windowRead u).ofLp i = u (windowSite i) := by
  change (windowReindex.symm (gainRead window u)).ofLp i = _
  rw [windowReindex, LinearIsometryEquiv.piLpCongrLeft_symm]
  change (gainRead window u).ofLp (windowIndex i) = _
  exact gainRead_apply window u (windowIndex i)

@[simp] theorem windowInclusion_apply (v : WindowSpace) (i : Fin 3) :
    windowInclusion v (windowSite i) = v.ofLp i := by
  change gainInclusion window (windowReindex v) (windowIndex i : ℤ) = _
  rw [gainInclusion_apply_mem]
  change v.ofLp (windowIndex.symm (windowIndex i)) = _
  rw [Equiv.symm_apply_apply]

theorem windowInclusion_apply_off (v : WindowSpace) (m : ℤ) (hm : m ∉ window) :
    windowInclusion v m = 0 :=
  gainInclusion_apply_notMem window (windowReindex v) hm

theorem windowInclusion_single (j : Fin 3) :
    windowInclusion (EuclideanSpace.single j 1) = lp.single 2 (windowSite j) 1 := by
  apply lp.ext
  funext m
  change windowInclusion (EuclideanSpace.single j 1) m =
    (lp.single 2 (windowSite j) 1 : RelativeSpace) m
  by_cases hm : m ∈ window
  · obtain ⟨i, hi⟩ := windowIndex.surjective ⟨m, hm⟩
    have he : windowSite i = m := congrArg Subtype.val hi
    rw [← he, windowInclusion_apply]
    by_cases hij : i = j
    · subst i
      simp [EuclideanSpace.single]
    · have hne : windowSite i ≠ windowSite j :=
        fun h => hij (windowIndex.injective (Subtype.ext h))
      simp [EuclideanSpace.single, hij, hne]
  · have hne : m ≠ windowSite j := fun h => hm (h.symm ▸ windowSite_mem j)
    rw [windowInclusion_apply_off _ _ hm, lp.single_apply_ne _ _ _ hne]

theorem windowRead_comp_windowInclusion :
    windowRead ∘L windowInclusion = (1 : WindowSpace →L[ℂ] WindowSpace) := by
  apply ContinuousLinearMap.ext
  intro v
  apply WithLp.ofLp_injective 2
  funext i
  change (windowRead (windowInclusion v)).ofLp i = _
  rw [windowRead_apply, windowInclusion_apply]
  rfl

/-- The gain matrix in the ordered coordinate basis of the window. -/
noncomputable def gainMatrix (q : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![d, d, 0;
     phase q (-1), 3 + phase q (-1), 1;
     0, star d * phase q (-1), star d]

theorem gainMatrix_entry_neg_one_zero (q : ℝ) : gainMatrix q 0 1 = d := rfl

theorem gainMatrix_entry_neg_one_one (q : ℝ) : gainMatrix q 0 2 = 0 := rfl

theorem gainMatrix_entry_zero_one (q : ℝ) : gainMatrix q 1 2 = 1 := rfl

noncomputable def gainWindow (q : ℝ) : WindowSpace →L[ℂ] WindowSpace :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (gainMatrix q)

theorem gainWindow_apply (q : ℝ) (v : WindowSpace) (i : Fin 3) :
    (gainWindow q v).ofLp i = ∑ j : Fin 3, gainMatrix q i j * v.ofLp j := rfl

/-- The bounded gain operator, factored through the three-dimensional window. -/
noncomputable def gainOperator (q : ℝ) : RelativeSpace →L[ℂ] RelativeSpace :=
  windowInclusion ∘L gainWindow q ∘L windowRead

theorem gainOperator_factor (q : ℝ) :
    gainOperator q = windowInclusion ∘L gainWindow q ∘L windowRead := rfl

private theorem gainOperator_apply_on_window (q : ℝ) (u : RelativeSpace) (i : Fin 3) :
    gainOperator q u (windowSite i) = gain q (fun m => u m) (windowSite i) := by
  simp only [gainOperator, ContinuousLinearMap.comp_apply, windowInclusion_apply,
    gainWindow_apply, windowRead_apply]
  fin_cases i <;> rw [Fin.sum_univ_three] <;>
    norm_num [gainMatrix, windowSite, gain_values]
  all_goals ring

/-- The operator reproduces the gain term at every relative coordinate. -/
theorem gainOperator_apply (q : ℝ) (u : RelativeSpace) (m : ℤ) :
    gainOperator q u m = gain q (fun j => u j) m := by
  by_cases hm : m ∈ window
  · obtain ⟨i, hi⟩ := windowIndex.surjective ⟨m, hm⟩
    have he : windowSite i = m := congrArg Subtype.val hi
    rw [← he]
    exact gainOperator_apply_on_window q u i
  · change windowInclusion (gainWindow q (windowRead u)) m = _
    rw [windowInclusion_apply_off _ _ hm]
    symm
    apply gain_eq_zero_off_rows
    · exact fun h => hm (by simp [window, h])
    · exact fun h => hm (by simp [window, h])
    · exact fun h => hm (by simp [window, h])

end KlausenLattice.RankTwo
