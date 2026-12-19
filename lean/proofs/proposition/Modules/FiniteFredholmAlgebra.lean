import Mathlib
open scoped Ring Topology BigOperators
open Function Set Filter

namespace KlausenLattice

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private theorem isUnit_one_add_comp_of_swap
    (i : V →L[ℂ] E) (j : E →L[ℂ] V)
    (h : IsUnit (1 + j.comp i)) : IsUnit (1 + i.comp j) := by
  have hj := ContinuousLinearMap.isUnit_iff_bijective.mp h
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro x y hxy
    change x + i (j x) = y + i (j y) at hxy
    have hJ : j x = j y := hj.injective (by
      change j x + j (i (j x)) = j y + j (i (j y))
      simpa only [map_add] using congrArg j hxy)
    exact add_right_cancel (by simpa only [hJ] using hxy)
  · intro x
    obtain ⟨y, hy⟩ := hj.surjective (j x)
    change y + j (i y) = j x at hy
    refine ⟨x - i y, ?_⟩
    change x - i y + i (j (x - i y)) = x
    rw [map_sub, ← hy, add_sub_cancel_right, sub_add_cancel]

/-- The two rectangular products give equivalent invertibility tests after adding the identity. -/
theorem isUnit_one_add_comp_iff (i : V →L[ℂ] E) (j : E →L[ℂ] V) :
    IsUnit (1 + i.comp j) ↔ IsUnit (1 + j.comp i) :=
  ⟨isUnit_one_add_comp_of_swap j i, isUnit_one_add_comp_of_swap i j⟩

/-- The finite-dimensional operator that determines invertibility of the perturbed operator. -/
noncomputable def finiteFredholmOperator (i : V →L[ℂ] E) (j : E →L[ℂ] V)
    (D : E →L[ℂ] E) : V →L[ℂ] V :=
  1 + j.comp ((Ring.inverse D).comp i)

/-- Reduce a bounded invertible operator plus the product of two rectangular maps
to the associated finite-dimensional invertibility test. -/
theorem isUnit_add_comp_iff (i : V →L[ℂ] E) (j : E →L[ℂ] V)
    (D : E →L[ℂ] E) (hD : IsUnit D) :
    IsUnit (D + i.comp j) ↔ IsUnit (finiteFredholmOperator i j D) := by
  let J := j.comp (Ring.inverse D)
  have hfact : (1 + i.comp J) * D = D + i.comp j := by
    apply ContinuousLinearMap.ext
    intro x
    change D x + i (j (Ring.inverse D (D x))) = D x + i (j x)
    have he := DFunLike.congr_fun (Ring.inverse_mul_cancel D hD) x
    change Ring.inverse D (D x) = x at he
    rw [he]
  have hiff : IsUnit (D + i.comp j) ↔ IsUnit (1 + i.comp J) := by
    constructor
    · intro h
      have hInv := (hD.unit⁻¹).isUnit
      have hInvEq : (↑hD.unit⁻¹ : E →L[ℂ] E) = Ring.inverse D := by
        exact (Ring.inverse_unit hD.unit).symm.trans (congrArg Ring.inverse hD.unit_spec)
      rw [hInvEq] at hInv
      have hMul := h.mul hInv
      rwa [← hfact, mul_assoc, Ring.mul_inverse_cancel D hD, mul_one] at hMul
    · intro h
      rw [← hfact]
      exact h.mul hD
  exact hiff.trans (isUnit_one_add_comp_iff i J)

end KlausenLattice
