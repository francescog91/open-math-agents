import OMAReductions.R_mo_292417_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

open Filter
open scoped Chebyshev Topology

theorem OMA.solution : OMA.R_mo_292417_R1_H1_R1_H1_R1.H2 := by
  intro ε hε
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := |C| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hCK : C ≤ K := (le_abs_self C).trans (by dsimp [K]; linarith)
  have hsmall : ∀ᶠ t : ℝ in atTop, t ^ (-(1 / 6 : ℝ)) < ε / K :=
    Filter.Tendsto.eventually_lt_const (div_pos hε hK)
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hsmall
  refine ⟨max 1 ⌈X⌉₊, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hxX : X ≤ (x : ℝ) := (Nat.le_ceil X).trans (by
    exact_mod_cast (le_max_right 1 ⌈X⌉₊).trans hx)
  have hrate : K * (x : ℝ) ^ (-(1 / 6 : ℝ)) ≤ ε := by
    linarith [(lt_div_iff₀ hK).mp (hX (x : ℝ) hxX)]
  calc
    ψ (x : ℝ) - θ (x : ℝ) ≤ C * Real.sqrt x := hC x
    _ ≤ K * Real.sqrt x := mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)
    _ = (K * (x : ℝ) ^ (-(1 / 6 : ℝ))) * (x : ℝ) ^ (2 / 3 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hxpos, Real.sqrt_eq_rpow]
      norm_num
    _ ≤ ε * (x : ℝ) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right hrate (by positivity)
    _ ≤ ε * ((⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
