import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Are Kähler differentials the same as one-forms for compact manifolds?

Source: Kevin Casto, MathOverflow question 248595, https://mathoverflow.net/questions/248595
Credit: @francescog91

The source asks whether the natural map from algebraic Kähler differentials to smooth
one-forms is an isomorphism for compact manifolds. On the compact circle
ℝ / (2πℤ), smooth functions pull back to smooth 2π-periodic functions, and one-forms are
identified with their coefficient of the angular one-form. This coefficient for an
ordinary differential is the derivative on ℝ. The pair sin and exp ∘ sin exhibits a
failure of injectivity.
-/

namespace OMA.S_mo_248595

open scoped ContDiff

/-- Smooth real-valued functions on the circle, pulled back to its universal cover. -/
noncomputable def smoothCircle : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * Real.pi)}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  algebraMap_mem' r := by
    change ContDiff ℝ ∞ (fun _ : ℝ => r) ∧ Function.Periodic (fun _ : ℝ => r) _
    exact ⟨contDiff_const, fun _ => rfl⟩

noncomputable def sine : smoothCircle :=
  ⟨Real.sin, Real.contDiff_sin, Real.sin_periodic⟩

noncomputable def expSine : smoothCircle :=
  ⟨fun θ => Real.exp (Real.sin θ), Real.contDiff_exp.comp Real.contDiff_sin,
    fun θ => congrArg Real.exp (Real.sin_periodic θ)⟩

theorem main :
    (∀ θ : ℝ,
      deriv (expSine : ℝ → ℝ) θ = (expSine : ℝ → ℝ) θ * deriv (sine : ℝ → ℝ) θ) ∧
      KaehlerDifferential.D ℝ smoothCircle expSine ≠
        expSine • KaehlerDifferential.D ℝ smoothCircle sine := by
  sorry

end OMA.S_mo_248595

