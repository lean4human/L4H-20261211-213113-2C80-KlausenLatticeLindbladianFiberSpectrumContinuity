import RelativeShift
open scoped ENNReal BigOperators

namespace KlausenLattice

/-- Embed the coordinates of a finite set into the relative-coordinate space. -/
noncomputable def gainInclusion (S : Finset ℤ) :
    EuclideanSpace ℂ S →L[ℂ] RelativeSpace :=
  ∑ m : S,
    (ContinuousLinearMap.toSpanSingleton ℂ (lp.single 2 (m : ℤ) 1 : RelativeSpace)).comp
      (EuclideanSpace.proj m)

/-- Read a finite set of relative coordinates. -/
noncomputable def gainRead (S : Finset ℤ) :
    RelativeSpace →L[ℂ] EuclideanSpace ℂ S :=
  ∑ m : S,
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single m 1)).comp
      (lp.evalCLM ℂ _ 2 (m : ℤ))

@[simp] theorem gainInclusion_apply_mem (S : Finset ℤ) (v : EuclideanSpace ℂ S) (k : S) :
    gainInclusion S v (k : ℤ) = v.ofLp k := by
  change (lp.evalCLM ℂ _ 2 (k : ℤ)) (gainInclusion S v) = v.ofLp k
  rw [gainInclusion, sum_apply, map_sum, Finset.sum_eq_single k]
  · simp [EuclideanSpace.proj, lp.evalCLM]
  · intro m _ hne
    have hmk : (k : ℤ) ≠ (m : ℤ) := fun h => hne (Subtype.ext h.symm)
    simp [lp.evalCLM, hmk]
  · simp

theorem gainInclusion_apply_notMem (S : Finset ℤ) (v : EuclideanSpace ℂ S)
    {k : ℤ} (hk : k ∉ S) : gainInclusion S v k = 0 := by
  change (lp.evalCLM ℂ _ 2 k) (gainInclusion S v) = 0
  rw [gainInclusion, sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro m _
  have hmk : k ≠ (m : ℤ) := fun h => hk (h.symm ▸ m.property)
  simp [lp.evalCLM, hmk]

@[simp] theorem gainRead_apply (S : Finset ℤ) (f : RelativeSpace) (k : S) :
    (gainRead S f).ofLp k = f (k : ℤ) := by
  change (EuclideanSpace.proj k) (gainRead S f) = f (k : ℤ)
  rw [gainRead, sum_apply, map_sum, Finset.sum_eq_single k]
  · simp [EuclideanSpace.proj, EuclideanSpace.single, lp.evalCLM]
  · intro m _ hne
    simp [EuclideanSpace.proj, EuclideanSpace.single, Ne.symm hne]
  · simp

end KlausenLattice
