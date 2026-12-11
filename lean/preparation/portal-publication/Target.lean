import Mathlib

open scoped BigOperators ENNReal

def wishpool_target_prop : Prop :=
  let E := lp (fun _ : ℤ => ℂ) 2
  let frequencies := Set.Icc (0 : ℝ) (2 * Real.pi)
  ∀ (r : ℕ) (G : ℝ) (h : ℤ → ℂ) (jump : ℤ → ℤ → ℂ),
    0 < G →
    (∀ s : ℤ, h (-s) = star (h s)) →
    (∀ s : ℤ, (r : ℤ) < |s| → h s = 0) →
    (∀ x y : ℤ, (r : ℤ) < |x| ∨ (r : ℤ) < |y| → jump x y = 0) →
    let support := Finset.Icc (-(r : ℤ)) (r : ℤ)
    let band := Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ))
    let coefficient : ℤ → ℂ := fun s =>
      h s - Complex.I * (G : ℂ) / 2 *
        (∑ t ∈ support, ∑ w ∈ support, star (jump w (t + s)) * jump w t)
    let entry : ℝ → E → ℤ → ℂ := fun q u m =>
      -Complex.I *
          (∑ s ∈ band, coefficient s *
            Complex.exp (-Complex.I * (q : ℂ) * (s : ℂ)) * u (m + s)) +
        Complex.I * (∑ s ∈ band, star (coefficient s) * u (m - s)) +
        (G : ℂ) * (∑ a ∈ support, ∑ b ∈ support, ∑ c ∈ support,
          Complex.exp (-Complex.I * (q : ℂ) * ((a - b : ℤ) : ℂ)) *
            jump a b * star (jump (a + m) c) * u (c - b))
    ∃ A : ℝ → (E →L[ℂ] E),
      (∀ q ∈ frequencies, ∀ (u : E) (m : ℤ), A q u m = entry q u m) ∧
      (∀ q₀ ∈ frequencies, ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ q ∈ frequencies, |q - q₀| < δ →
            (∀ z ∈ spectrum ℂ (A q₀), ∃ w ∈ spectrum ℂ (A q), ‖z - w‖ < ε) ∧
            (∀ w ∈ spectrum ℂ (A q), ∃ z ∈ spectrum ℂ (A q₀), ‖w - z‖ < ε))
