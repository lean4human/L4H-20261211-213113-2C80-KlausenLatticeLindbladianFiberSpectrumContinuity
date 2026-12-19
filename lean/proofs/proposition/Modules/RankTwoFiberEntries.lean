import Mathlib

open Complex
open scoped BigOperators

namespace KlausenLattice.RankTwo

noncomputable def d : ℂ := 1 - I

noncomputable def hamiltonian (s : ℤ) : ℂ :=
  if s = -1 ∨ s = 1 then 1 / 2 else 0

noncomputable def jump (x y : ℤ) : ℂ :=
  if x = 0 ∧ (y = 0 ∨ y = 1) then 1 else
    if x = 1 ∧ y = 1 then d else 0

theorem hamiltonian_hermitian (s : ℤ) :
    hamiltonian (-s) = star (hamiltonian s) := by
  have hs : (-s = -1 ∨ -s = 1) ↔ (s = -1 ∨ s = 1) := by omega
  rw [hamiltonian, hamiltonian, if_congr hs rfl rfl]
  split_ifs <;> simp

theorem hamiltonian_support (s : ℤ) (hs : 1 < |s|) : hamiltonian s = 0 := by
  have h : ¬(s = -1 ∨ s = 1) := by
    rintro (rfl | rfl) <;> norm_num at hs
  simp [hamiltonian, h]

theorem jump_support (x y : ℤ) (h : 1 < |x| ∨ 1 < |y|) : jump x y = 0 := by
  have h₀ : ¬(x = 0 ∧ (y = 0 ∨ y = 1)) := by
    rintro ⟨rfl, rfl | rfl⟩ <;> norm_num at h
  have h₁ : ¬(x = 1 ∧ y = 1) := by
    rintro ⟨rfl, rfl⟩
    norm_num at h
  simp [jump, h₀, h₁]

def support : Finset ℤ := Finset.Icc (-1) 1

def band : Finset ℤ := Finset.Icc (-2) 2

private theorem support_eq : support = {-1, 0, 1} := by
  ext s
  simp [support]
  omega

private theorem band_eq : band = {-2, -1, 0, 1, 2} := by
  ext s
  simp [band]
  omega

noncomputable def gram (s : ℤ) : ℂ :=
  ∑ t ∈ support, ∑ w ∈ support, star (jump w (t+s)) * jump w t

theorem gram_values (s : ℤ) : gram s =
    if s = 0 then 4 else if s = -1 ∨ s = 1 then 1 else 0 := by
  by_cases h₀ : s = 0
  · subst s
    apply Complex.ext <;>
      norm_num [gram, support_eq, Finset.sum_insert, jump, d, Complex.mul_re, Complex.mul_im]
  by_cases h₁ : s = 1
  · subst s
    norm_num [gram, support_eq, Finset.sum_insert, jump, d]
  by_cases h₂ : s = -1
  · subst s
    norm_num [gram, support_eq, Finset.sum_insert, jump, d]
  have h₃ : ¬(1+s = 0) := by omega
  have h₄ : ¬(1+s = 1) := by omega
  simp [gram, support_eq, Finset.sum_insert, jump, h₀, h₁, h₂, h₃, h₄]

noncomputable def coefficient (s : ℤ) : ℂ :=
  hamiltonian s - I * (1 : ℂ) / 2 * gram s

theorem coefficient_values (s : ℤ) : coefficient s =
    if s = 0 then -2*I else if s = -1 ∨ s = 1 then (1-I)/2 else 0 := by
  rw [coefficient, gram_values, hamiltonian]
  by_cases h₀ : s = 0
  · subst s
    norm_num
    ring
  · by_cases h₁ : s = -1 ∨ s = 1
    · simp [h₀, h₁]
      ring
    · simp [h₀, h₁]

noncomputable def phase (q : ℝ) (s : ℤ) : ℂ :=
  Complex.exp (-I * (q : ℂ) * (s : ℂ))

@[simp] theorem phase_zero (q : ℝ) : phase q 0 = 1 := by simp [phase]

noncomputable def alpha (q : ℝ) : ℂ :=
  ((-1-I)/2) * phase q 1 + (-1+I)/2

noncomputable def gamma (q : ℝ) : ℂ :=
  ((-1-I)/2) * phase q (-1) + (-1+I)/2

noncomputable def gain (q : ℝ) (u : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑ a ∈ support, ∑ b ∈ support, ∑ c ∈ support,
    phase q (a-b) * jump a b * star (jump (a+m) c) * u (c-b)

private theorem gain_minus_one (q : ℝ) (u : ℤ → ℂ) :
    gain q u (-1) = d * (u (-1) + u 0) := by
  norm_num [gain, support_eq, Finset.sum_insert, jump]
  ring

private theorem gain_zero (q : ℝ) (u : ℤ → ℂ) :
    gain q u 0 = phase q (-1)*u (-1) + (3+phase q (-1))*u 0 + u 1 := by
  norm_num [gain, support_eq, Finset.sum_insert, jump]
  have hd : d * (starRingEnd ℂ) d = 2 := by
    apply Complex.ext <;> norm_num [d, Complex.mul_re, Complex.mul_im]
  rw [hd]
  ring

private theorem gain_one (q : ℝ) (u : ℤ → ℂ) :
    gain q u 1 = star d * (phase q (-1)*u 0 + u 1) := by
  norm_num [gain, support_eq, Finset.sum_insert, jump]
  ring

theorem gain_eq_zero_off_rows (q : ℝ) (u : ℤ → ℂ) (m : ℤ)
    (hm₀ : m ≠ -1) (hm₁ : m ≠ 0) (hm₂ : m ≠ 1) : gain q u m = 0 := by
  have h₁ : ¬(1+m = 0) := by omega
  have h₂ : ¬(1+m = 1) := by omega
  simp [gain, support_eq, Finset.sum_insert, jump, hm₁, hm₂, h₁, h₂]

/-- Full three-row computation of the gain term from the frozen sum. -/
theorem gain_values (q : ℝ) (u : ℤ → ℂ) (m : ℤ) :
    gain q u m =
      if m = -1 then d * (u (-1) + u 0)
      else if m = 0 then phase q (-1)*u (-1) + (3+phase q (-1))*u 0 + u 1
      else if m = 1 then star d * (phase q (-1)*u 0 + u 1)
      else 0 := by
  split_ifs with h₀ h₁ h₂
  · subst m
    exact gain_minus_one q u
  · subst m
    exact gain_zero q u
  · subst m
    exact gain_one q u
  · exact gain_eq_zero_off_rows q u m h₀ h₁ h₂

theorem gain_entry_neg_one_zero (q : ℝ) :
    gain q (Pi.single 0 1) (-1) = d := by
  simp [gain_minus_one]

theorem gain_entry_neg_one_one (q : ℝ) :
    gain q (Pi.single 1 1) (-1) = 0 := by
  simp [gain_minus_one]

theorem gain_entry_zero_one (q : ℝ) :
    gain q (Pi.single 1 1) 0 = 1 := by
  simp [gain_zero]

/-- The exact coordinate expression of the frozen fiber at the chosen parameters. -/
noncomputable def entry (q : ℝ) (u : ℤ → ℂ) (m : ℤ) : ℂ :=
  -I * (∑ s ∈ band, coefficient s * phase q s * u (m+s)) +
    I * (∑ s ∈ band, star (coefficient s) * u (m-s)) +
    (1 : ℂ) * gain q u m

/-- For the pullback shift Su(m)=u(m+1), the Laurent part is
minus four times the identity plus alpha times S plus gamma times its inverse. -/
theorem entry_values (q : ℝ) (u : ℤ → ℂ) (m : ℤ) :
    entry q u m =
      -4*u m + alpha q * u (m+1) + gamma q * u (m-1) + gain q u m := by
  norm_num [entry, band_eq, Finset.sum_insert, coefficient_values, alpha, gamma, sub_neg_eq_add,
    sub_eq_add_neg, star_div₀]
  ring_nf
  simp [Complex.I_sq, map_ofNat]
  ring

theorem phase_pi_half_one : phase (Real.pi/2) 1 = -I := by
  rw [phase, show -I * ((Real.pi/2 : ℝ) : ℂ) * ((1 : ℤ) : ℂ) =
      -(Real.pi : ℂ)/2*I by push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]

theorem phase_pi_half_minus_one : phase (Real.pi/2) (-1) = I := by
  rw [phase, show -I * ((Real.pi/2 : ℝ) : ℂ) * ((-1 : ℤ) : ℂ) =
      (Real.pi : ℂ)/2*I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

theorem alpha_pi_half : alpha (Real.pi/2) = -d := by
  rw [alpha, phase_pi_half_one, d]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

theorem gamma_pi_half : gamma (Real.pi/2) = 0 := by
  rw [gamma, phase_pi_half_minus_one]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

end KlausenLattice.RankTwo
