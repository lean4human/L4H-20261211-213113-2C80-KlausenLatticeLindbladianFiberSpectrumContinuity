import Mathlib

open Matrix
open scoped Matrix

namespace KlausenLattice.RankTwo

noncomputable def inverseWindow (a ξ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; a⁻¹, 0, 0; ξ/(a^2), a⁻¹, 0]

/-- Only three gain entries affect the finite-dimensional resolvent determinant. -/
theorem det_window (F : Matrix (Fin 3) (Fin 3) ℂ) (a ξ d : ℂ)
    (h₁ : F 0 1 = d) (h₂ : F 0 2 = 0) (h₃ : F 1 2 = 1) :
    (1 + F * inverseWindow a ξ).det = (1+d/a)*(1+1/a) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, inverseWindow]
  norm_num [Matrix.one_apply, h₁, h₂, h₃, div_eq_mul_inv]


end KlausenLattice.RankTwo
