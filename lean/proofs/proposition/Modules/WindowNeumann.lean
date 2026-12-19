import RelativeShift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped ENNReal

namespace KlausenLattice

noncomputable section

/-- The Laurent part of the fiber minus the spectral parameter, after a scalar shift. -/
def windowLaurent (α γ w : ℂ) : RelativeSpace →L[ℂ] RelativeSpace :=
  α • relativeShift 1 + γ • relativeShift (-1) - w • 1

private def neumannTerm (α γ w : ℂ) : RelativeSpace →L[ℂ] RelativeSpace :=
  (w / α) • relativeShift (-1) - (γ / α) • relativeShift (-2)

private theorem relativeShift_mul (r s : ℤ) :
    relativeShift r * relativeShift s = relativeShift (r + s) := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext j
  simp [add_assoc]

private theorem relativeShift_zero : relativeShift 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext j
  simp

private def leadingShiftUnit (α : ℂ) (ha : α ≠ 0) :
    (RelativeSpace →L[ℂ] RelativeSpace)ˣ where
  val := α • relativeShift 1
  inv := α⁻¹ • relativeShift (-1)
  val_inv := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ ha,
      one_smul, relativeShift_mul, show (1 : ℤ) + (-1) = 0 by decide, relativeShift_zero]
  inv_val := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ ha,
      one_smul, relativeShift_mul, show (-1 : ℤ) + 1 = 0 by decide, relativeShift_zero]

private theorem relativeShift_norm_le_one (s : ℤ) : ‖relativeShift s‖ ≤ 1 :=
  (lpPullback (Equiv.addRight s)).toLinearIsometry.norm_toContinuousLinearMap_le

private theorem nonzero_alpha {α γ w : ℂ} (h : ‖w‖ + ‖γ‖ < ‖α‖) : α ≠ 0 :=
  norm_pos_iff.mp ((add_nonneg (norm_nonneg w) (norm_nonneg γ)).trans_lt h)

private theorem neumannTerm_norm_lt_one {α γ w : ℂ} (h : ‖w‖ + ‖γ‖ < ‖α‖) :
    ‖neumannTerm α γ w‖ < 1 := by
  have ha : 0 < ‖α‖ := norm_pos_iff.mpr (nonzero_alpha h)
  calc
    ‖neumannTerm α γ w‖ ≤
        ‖(w / α) • relativeShift (-1)‖ + ‖(γ / α) • relativeShift (-2)‖ := norm_sub_le ..
    _ ≤ ‖w / α‖ * 1 + ‖γ / α‖ * 1 := by
      simp only [norm_smul]
      gcongr <;> apply relativeShift_norm_le_one
    _ = (‖w‖ + ‖γ‖) / ‖α‖ := by simp [add_div]
    _ < 1 := (div_lt_one ha).mpr h

private theorem windowLaurent_factor {α γ w : ℂ} (ha : α ≠ 0) :
    windowLaurent α γ w = (α • relativeShift 1) * (1 - neumannTerm α γ w) := by
  have hw : w / α * α = w := by field_simp
  have hg : γ / α * α = γ := by field_simp
  simp only [neumannTerm, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    hw, hg, relativeShift_mul]
  rw [show (1 : ℤ) + (-1) = 0 by decide, show (1 : ℤ) + (-2) = -1 by decide,
    relativeShift_zero, windowLaurent]
  abel

theorem windowLaurent_isUnit {α γ w : ℂ} (h : ‖w‖ + ‖γ‖ < ‖α‖) :
    IsUnit (windowLaurent α γ w) := by
  have ha := nonzero_alpha h
  rw [windowLaurent_factor ha]
  exact (leadingShiftUnit α ha).isUnit.mul (isUnit_one_sub_of_norm_lt_one
    (neumannTerm_norm_lt_one h))

private theorem windowLaurent_inverse {α γ w : ℂ} (h : ‖w‖ + ‖γ‖ < ‖α‖) :
    Ring.inverse (windowLaurent α γ w) =
      α⁻¹ • ((∑' n : ℕ, neumannTerm α γ w ^ n) * relativeShift (-1)) := by
  have ha := nonzero_alpha h
  let u := leadingShiftUnit α ha
  rw [windowLaurent_factor ha]
  change Ring.inverse (↑u * (1 - neumannTerm α γ w)) = _
  rw [Ring.inverse_mul (Or.inl u.isUnit),
    ← geom_series_eq_inverse _ (neumannTerm_norm_lt_one h)]
  change (∑' n : ℕ, neumannTerm α γ w ^ n) * Ring.inverse (↑u) = _
  rw [Ring.inverse_unit]
  change (∑' n : ℕ, neumannTerm α γ w ^ n) * (α⁻¹ • relativeShift (-1)) = _
  rw [mul_smul_comm]

private def windowEntryEvaluation (row : ℤ) (u : RelativeSpace) :
    (RelativeSpace →L[ℂ] RelativeSpace) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ _ 2 row).comp (ContinuousLinearMap.apply ℂ RelativeSpace u)

@[simp] private theorem windowEntryEvaluation_apply (row : ℤ) (u : RelativeSpace)
    (A : RelativeSpace →L[ℂ] RelativeSpace) :
    windowEntryEvaluation row u A = A u row := rfl

private theorem neumannTerm_apply (α γ w : ℂ) (u : RelativeSpace) (j : ℤ) :
    neumannTerm α γ w u j = (w / α) * u (j - 1) - (γ / α) * u (j - 2) := by
  rfl

private theorem neumannTerm_pow_single_eq_zero {α γ w : ℂ} (k : ℤ) (n : ℕ) :
    ∀ j : ℤ, j < k + (n : ℤ) →
      ((neumannTerm α γ w ^ n) (lp.single 2 k 1)) j = 0 := by
  induction n with
  | zero =>
      intro j hj
      have hne : j ≠ k := by omega
      simp [lp.single_apply, hne]
  | succ n ih =>
      intro j hj
      rw [pow_succ', mul_apply_eq_comp, neumannTerm_apply,
        ih (j - 1) (by omega), ih (j - 2) (by omega)]
      simp

/-- Matrix elements of the Laurent resolvent in the three-site window. -/
theorem windowLaurent_inverse_entry {α γ w : ℂ} (h : ‖w‖ + ‖γ‖ < ‖α‖)
    {row col : ℤ} (hr : row ≤ 1) (hc : -1 ≤ col) :
    (Ring.inverse (windowLaurent α γ w)) (lp.single 2 col 1) row =
      if row = col + 1 then α⁻¹ else if row = col + 2 then w / α ^ 2 else 0 := by
  have ha := nonzero_alpha h
  let u : RelativeSpace := lp.single 2 (col + 1) 1
  rw [windowLaurent_inverse h]
  change α⁻¹ * ((∑' n : ℕ, neumannTerm α γ w ^ n)
    (relativeShift (-1) (lp.single 2 col 1)) row) = _
  rw [relativeShift_single, show col - (-1) = col + 1 by omega]
  change α⁻¹ * windowEntryEvaluation row u (∑' n : ℕ, neumannTerm α γ w ^ n) = _
  rw [(windowEntryEvaluation row u).map_tsum
    (summable_geometric_of_norm_lt_one (neumannTerm_norm_lt_one h))]
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => by
    simp only [windowEntryEvaluation_apply, u]
    apply neumannTerm_pow_single_eq_zero
    have hn' : ¬ n < 2 := by simpa only [Finset.mem_range] using hn
    omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    windowEntryEvaluation_apply, one_apply_eq_self, neumannTerm_apply, u,
    lp.single_apply, Pi.single_apply]
  have hz : row - 2 ≠ col + 1 := by omega
  by_cases h₁ : row = col + 1
  · have h₂ : row - 1 ≠ col + 1 := by omega
    simp [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right hz]
  · by_cases h₂ : row = col + 2
    · have h₂' : row - 1 = col + 1 := by omega
      simp only [ite_eq_right h₁, ite_eq_left h₂, ite_eq_left h₂', ite_eq_right hz, mul_zero,
        mul_one, sub_zero, zero_add]
      field_simp
    · have h₂' : row - 1 ≠ col + 1 := by omega
      simp [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₂', ite_eq_right hz]

theorem windowLaurent_inverse_matrix {α γ w : ℂ} (h : ‖w‖ + ‖γ‖ < ‖α‖) :
    (fun row col : Fin 3 =>
      (Ring.inverse (windowLaurent α γ w))
        (lp.single 2 ((col.val : ℤ) - 1) 1) ((row.val : ℤ) - 1)) =
      !![0, 0, 0; α⁻¹, 0, 0; w / α ^ 2, α⁻¹, 0] := by
  funext row col
  rw [windowLaurent_inverse_entry h (by omega) (by omega)]
  fin_cases row <;> fin_cases col <;> norm_num


end

end KlausenLattice
