import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi

/-!
# Memory of Uniformly Random Dyck Paths

Source: Alex R., MathOverflow question 127029, https://mathoverflow.net/questions/127029
Credit: @francescog91

The source asks for an explicit bound on how conditioning on a fixed prefix changes the
probability of a single later step of a uniform Dyck path. The estimate below uses the ballot
counts in Douglas Zare's answer and the coupling bound in @max-x-x's Left to Solve notes
#728180 and #728184. Steps are indexed from zero, and true denotes an up step.
-/

namespace OMA.S_mo_127029

/-- The height reached after the first `k` steps. -/
def height {n : ℕ} (path : Fin (2 * n) → Bool) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n) => j.val < k),
    if path j then 1 else -1

/-- The paths of length `2 * n` that stay nonnegative and end at height zero. -/
noncomputable def dyckPaths (n : ℕ) : Finset (Fin (2 * n) → Bool) := by
  classical
  exact Finset.univ.filter (fun path =>
    (∀ k ≤ 2 * n, 0 ≤ height path k) ∧ height path (2 * n) = 0)

/-- The Dyck paths whose first `k` steps agree with the given prefix. -/
noncomputable def dyckPathsWithPrefix {n k : ℕ} (fits : k ≤ 2 * n)
    (initialSteps : Fin k → Bool) : Finset (Fin (2 * n) → Bool) := by
  classical
  exact (dyckPaths n).filter (fun path => ∀ j, path (Fin.castLE fits j) = initialSteps j)

/-- The probability of a given step under the uniform law on a finite set of paths. -/
noncomputable def stepProbability {n : ℕ} (paths : Finset (Fin (2 * n) → Bool))
    (i : Fin (2 * n)) (step : Bool) : ℝ :=
  ((paths.filter (fun path => path i = step)).card : ℝ) / (paths.card : ℝ)

theorem main :
    ∀ {n k : ℕ} (fits : k ≤ 2 * n) (initialSteps : Fin k → Bool),
      (dyckPathsWithPrefix fits initialSteps).Nonempty →
        ∀ (i : Fin (2 * n)), k ≤ i.val → ∀ step : Bool,
          let remaining := 2 * n - i.val
          let elapsed := i.val - k
          let suffixLength := 2 * n - k
          |stepProbability (dyckPathsWithPrefix fits initialSteps) i step -
              stepProbability (dyckPaths n) i step| ≤
            min ((k : ℝ) * (remaining : ℝ) / (2 * (suffixLength : ℝ)))
              ((k : ℝ) / (2 * (suffixLength : ℝ)) +
                8 / Real.sqrt ((min elapsed remaining : ℕ) + 1)) := by
  sorry

end OMA.S_mo_127029

