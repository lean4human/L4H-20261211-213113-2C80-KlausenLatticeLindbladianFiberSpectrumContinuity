import RankTwoFiberEntries

open Complex Set Metric

namespace KlausenLattice.RankTwo

theorem continuous_alpha : Continuous alpha := by
  unfold alpha phase
  fun_prop

theorem continuous_gamma : Continuous gamma := by
  unfold gamma phase
  fun_prop

private theorem real_part_phase (q : ℝ) : (phase q 1).re = Real.cos q := by
  unfold phase
  rw [Int.cast_one, mul_one, show -I * (q : ℂ) = ((-q : ℝ) : ℂ) * I by push_cast; ring,
    exp_mul_I]
  simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private theorem alpha_eq_center_only (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) Real.pi)
    (he : alpha q = -d) : q = Real.pi/2 := by
  have hh := he.trans alpha_pi_half.symm
  unfold alpha at hh
  have hscale : ((-1-I)/2 : ℂ) ≠ 0 := by
    refine div_ne_zero (fun e => ?_) (by norm_num)
    have heq := congrArg Complex.re e
    norm_num [Complex.sub_re] at heq
  have hz : phase q 1 = phase (Real.pi/2) 1 := by
    exact mul_left_cancel₀ hscale (add_right_cancel hh)
  have hp : Real.cos q = Real.cos (Real.pi/2) := by
    simpa only [real_part_phase] using congrArg Complex.re hz
  exact Real.strictAntiOn_cos.injOn hq (by constructor <;> linarith [Real.pi_pos]) hp

private theorem norm_d_ge_one : 1 ≤ ‖d‖ := by
  have h := Complex.abs_re_le_norm d
  simpa [d, Complex.sub_re] using h

private theorem neg_d_ne_neg_one : -d ≠ (-1 : ℂ) := by
  intro he
  have h := congrArg Complex.im he
  norm_num [d, Complex.sub_im] at h

theorem nearby_frequency_with_hole (δ : ℝ) (hδ : 0 < δ) :
    ∃ q ∈ Set.Icc (0 : ℝ) (2*Real.pi), |q-Real.pi/2| < δ ∧
      alpha q ≠ -d ∧ alpha q ≠ (-1 : ℂ) ∧ (1/2:ℝ) + ‖gamma q‖ < ‖alpha q‖ := by
  let q₀ := Real.pi/2
  let U := {q : ℝ | alpha q ≠ (-1 : ℂ) ∧ (1/2:ℝ) + ‖gamma q‖ < ‖alpha q‖}
  have hU : IsOpen U :=
    (isClosed_eq continuous_alpha continuous_const).isOpen_compl.inter
      (isOpen_lt (continuous_const.add continuous_gamma.norm) continuous_alpha.norm)
  have hq₀ : q₀ ∈ U := by
    change alpha (Real.pi/2) ≠ (-1 : ℂ) ∧
      (1/2:ℝ) + ‖gamma (Real.pi/2)‖ < ‖alpha (Real.pi/2)‖
    rw [alpha_pi_half, gamma_pi_half, norm_zero, add_zero, norm_neg]
    exact ⟨neg_d_ne_neg_one, (by norm_num : (1/2:ℝ) < 1).trans_le norm_d_ge_one⟩
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  let a := min (min δ e) q₀ / 2
  have ha : 0 < a := div_pos (lt_min (lt_min hδ he) (by dsimp [q₀]; linarith [Real.pi_pos]))
    (by norm_num)
  have habδ : a < δ := by
    have h := (min_le_left (min δ e) q₀).trans (min_le_left δ e)
    dsimp [a]
    linarith
  have habe : a < e := by
    have h := (min_le_left (min δ e) q₀).trans (min_le_right δ e)
    dsimp [a]
    linarith
  have habq : a < q₀ := by
    have hqPos : 0 < q₀ := by dsimp [q₀]; linarith [Real.pi_pos]
    have h := min_le_right (min δ e) q₀
    dsimp [a]
    linarith
  let q := q₀+a
  have hqa : |q-q₀| = a := by
    dsimp [q]
    rw [add_sub_cancel_left, abs_of_pos ha]
  have hqU : q ∈ U := hball (by
    change dist q q₀ < e
    rwa [Real.dist_eq, hqa])
  have hqOrd : q ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor <;> dsimp [q,q₀] at * <;> linarith [Real.pi_pos]
  refine ⟨q, ⟨hqOrd.1, hqOrd.2.trans (by linarith [Real.pi_pos])⟩,
    hqa.trans_lt habδ, ?_, hqU.1, hqU.2⟩
  intro h
  have eq := alpha_eq_center_only q hqOrd h
  dsimp [q,q₀] at eq
  linarith


end KlausenLattice.RankTwo
