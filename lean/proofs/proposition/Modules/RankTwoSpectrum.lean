import RankTwoPhase
import RankTwoGainOperator
import WindowNeumann
import WindowDeterminant
import FiniteFredholmAlgebra

open Complex
open scoped Matrix ENNReal

namespace KlausenLattice.RankTwo

noncomputable def fiberOperator (q : ℝ) : RelativeSpace →L[ℂ] RelativeSpace :=
  (-4 : ℂ) • 1 + windowLaurent (alpha q) (gamma q) 0 + gainOperator q

theorem fiberOperator_apply (q : ℝ) (u : RelativeSpace) (m : ℤ) :
    fiberOperator q u m = entry q (fun j => u j) m := by
  rw [entry_values]
  simp only [fiberOperator, windowLaurent, add_apply,
    sub_apply, smul_apply,
    lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, relativeShift_apply, gainOperator_apply,
    smul_eq_mul, zero_mul, sub_zero]
  rw [show (1 : RelativeSpace →L[ℂ] RelativeSpace) u = u from rfl]
  ring_nf

private theorem read_inverse (a b w : ℂ) (h : ‖w‖ + ‖b‖ < ‖a‖) :
    windowRead.comp ((Ring.inverse (windowLaurent a b w)).comp windowInclusion) =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (inverseWindow a w) := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.ext
  intro j
  apply PiLp.ext
  intro i
  change (windowRead (Ring.inverse (windowLaurent a b w)
      (windowInclusion ((EuclideanSpace.basisFun (Fin 3) ℂ) j)))).ofLp i =
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (inverseWindow a w) ((EuclideanSpace.basisFun (Fin 3) ℂ) j)).ofLp i
  rw [EuclideanSpace.basisFun_apply, windowInclusion_single, windowRead_apply,
    Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single]
  simp only [Matrix.mulVec_single_one]
  exact congrFun (congrFun (windowLaurent_inverse_matrix h) i) j

private theorem window_factor (q : ℝ) (w : ℂ)
    (h : ‖w‖ + ‖gamma q‖ < ‖alpha q‖) :
    finiteFredholmOperator windowInclusion (gainWindow q ∘L windowRead)
        (windowLaurent (alpha q) (gamma q) w) =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (1 + gainMatrix q * inverseWindow (alpha q) w) := by
  rw [map_add, map_one, map_mul]
  change 1 + (gainWindow q ∘L windowRead).comp
    ((Ring.inverse (windowLaurent (alpha q) (gamma q) w)).comp windowInclusion) =
    1 + (gainWindow q) * Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (inverseWindow (alpha q) w)
  rw [ContinuousLinearMap.comp_assoc, read_inverse _ _ _ h]
  rfl

private theorem difference (q : ℝ) (w : ℂ) :
    fiberOperator q - algebraMap ℂ (RelativeSpace →L[ℂ] RelativeSpace) (-4+w) =
      windowLaurent (alpha q) (gamma q) w +
        windowInclusion.comp ((gainWindow q).comp windowRead) := by
  unfold fiberOperator windowLaurent
  rw [gainOperator_factor, Algebra.algebraMap_eq_smul_one, add_smul]
  have hz : (0 : ℂ) • (1 : RelativeSpace →L[ℂ] RelativeSpace) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [smul_apply, zero_smul, zero_apply]
  rw [hz, sub_zero]
  abel

/-- Exact local spectral criterion in the disk where the Laurent part is invertible. -/
theorem mem_spectrum_iff (q : ℝ) (w : ℂ)
    (h : ‖w‖ + ‖gamma q‖ < ‖alpha q‖) :
    (-4+w : ℂ) ∈ spectrum ℂ (fiberOperator q) ↔
      (1+d/(alpha q))*(1+1/(alpha q)) = 0 := by
  rw [spectrum.mem_iff, ← IsUnit.neg_iff,
    neg_sub, difference, isUnit_add_comp_iff _ _ _ (windowLaurent_isUnit h),
    window_factor q w h]
  rw [isUnit_map_iff (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ))]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [det_window (gainMatrix q) (alpha q) w d rfl rfl rfl]

theorem center_mem_spectrum :
    (-4 : ℂ) ∈ spectrum ℂ (fiberOperator (Real.pi/2)) := by
  have hn : (0 : ℝ) < ‖d‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg Complex.re h
    norm_num [d, Complex.sub_re] at he
  have h : ‖(0 : ℂ)‖ + ‖gamma (Real.pi/2)‖ < ‖alpha (Real.pi/2)‖ := by
    simpa [alpha_pi_half, gamma_pi_half] using hn
  have ha : d ≠ 0 := norm_pos_iff.mp hn
  simpa only [add_zero] using (mem_spectrum_iff (Real.pi/2) 0 h).mpr (by
    rw [alpha_pi_half, div_neg, div_self ha]
    norm_num)

theorem spectrum_avoids_disk (q : ℝ) (h₁ : alpha q ≠ -d) (h₂ : alpha q ≠ (-1 : ℂ))
    (he : (1/2 : ℝ) + ‖gamma q‖ < ‖alpha q‖) (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
    (-4+w : ℂ) ∉ spectrum ℂ (fiberOperator q) := by
  have ha : alpha q ≠ 0 :=
    norm_pos_iff.mp ((by positivity : (0:ℝ) ≤ 1/2+‖gamma q‖).trans_lt he)
  have hm : ‖w‖ + ‖gamma q‖ < ‖alpha q‖ := (add_le_add_left hw ‖gamma q‖).trans_lt he
  intro h
  rcases mul_eq_zero.mp ((mem_spectrum_iff q w hm).mp h) with h | h
  · apply h₁
    field_simp [ha] at h
    linear_combination h
  · apply h₂
    field_simp [ha] at h
    linear_combination h


end KlausenLattice.RankTwo
