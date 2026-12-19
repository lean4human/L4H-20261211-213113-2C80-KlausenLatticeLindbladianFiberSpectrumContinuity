import Target
import RankTwoSpectrum

open scoped ENNReal

open KlausenLattice.RankTwo

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  dsimp only [wishpool_target_prop] at h
  obtain ⟨A, hEntry, hCont⟩ := h 1 1 hamiltonian jump (by norm_num)
    hamiltonian_hermitian hamiltonian_support jump_support
  have hA (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) (2*Real.pi)) :
      A q = fiberOperator q := by
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext m
    rw [fiberOperator_apply]
    exact hEntry q hq u m
  let q₀ := Real.pi/2
  have hq₀ : q₀ ∈ Set.Icc (0 : ℝ) (2*Real.pi) := by
    constructor <;> dsimp [q₀] <;> linarith [Real.pi_pos]
  obtain ⟨δ,hδ,hNear⟩ := hCont q₀ hq₀ (1/2) (by norm_num)
  obtain ⟨q,hq,hDist,hα,hα',hOpen⟩ := nearby_frequency_with_hole δ hδ
  have hZ : (-4 : ℂ) ∈ spectrum ℂ (A q₀) := by
    rw [hA q₀ hq₀]
    exact center_mem_spectrum
  obtain ⟨w, hw, hClose⟩ := (hNear q hq hDist).1 (-4) hZ
  rw [hA q hq] at hw
  let ξ : ℂ := w - (-4)
  have hξ : ‖ξ‖ ≤ 1/2 := (by simpa only [ξ, norm_sub_rev] using hClose : ‖ξ‖ < 1/2).le
  have hNo := spectrum_avoids_disk q hα hα' hOpen ξ hξ
  exact hNo (by simpa only [ξ, add_sub_cancel] using hw)
