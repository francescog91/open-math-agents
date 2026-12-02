import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# The value of the prime-difference game

Source: https://mathoverflow.net/questions/292417
Credit: @francescog91

Alice chooses a number in `[1,b]`, and Bob chooses a number in `(a,b]`.
Alice's payoff is one exactly when Bob's number minus hers is a positive prime.
The author's clarification to the bounty asks for a logarithmic exponent in
`[-3/2,-1]`. We take `a` fixed and at least two, so Bob's smallest possible
move still allows a positive prime difference.
-/

namespace OMA.S_mo_292417

/-- The best winning probability Alice can guarantee against every pure move
by Bob. Since the payoff is linear in Bob's distribution, this has the same
value against arbitrary mixed strategies. -/
noncomputable def value (a b : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ q ∈ stdSimplex ℝ (Set.Icc (1 : ℕ) b),
    ∀ m ∈ Finset.Ioc a b,
      v ≤ ∑ n : Set.Icc (1 : ℕ) b, if Nat.Prime (m - n.val) then q n else 0}

theorem main :
    ∀ a : ℕ, 2 ≤ a → ∃ α ∈ Set.Icc (1 : ℝ) (3 / 2),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∃ B : ℕ, a < B ∧ ∀ b : ℕ, B ≤ b →
          c * Real.log (b : ℝ) ^ (-α) ≤ value a b ∧
            value a b ≤ C * Real.log (b : ℝ) ^ (-α) := by
  sorry

end OMA.S_mo_292417
