import OMAReductions.R_mo_292417_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

namespace OMA.R_mo_292417_R1_H1_R1

open Finset

/-- Uniform lower bounds for the number of primes at dyadic distances from a
sufficiently large move. Only bands at least on the three-quarter-power scale
and at most half the move are needed. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ j ∈ Ico (Nat.log 2 m - Nat.log 2 m / 4) (Nat.log 2 m - 1),
      c * (2 : ℝ) ^ j ≤
        (((Ico (2 ^ j) (2 ^ (j + 1))).filter fun n => Nat.Prime (m - n)).card : ℝ) * Real.log m

/-- A lower bound in each disjoint dyadic band implies a lower bound for the
sum of reciprocal weights. This estimate works for any selection of distances. -/
def H2 : Prop :=
  ∀ (P : ℕ → Prop) [DecidablePred P] (m b : ℕ) (c : ℝ),
    2 ^ 16 ≤ m → m ≤ b → 0 < c →
    (∀ j ∈ Ico (Nat.log 2 m - Nat.log 2 m / 4) (Nat.log 2 m - 1),
      c * (2 : ℝ) ^ j ≤ (((Ico (2 ^ j) (2 ^ (j + 1))).filter P).card : ℝ) * Real.log m) →
    c / (32 * Real.log 2) ≤ ∑ n ∈ Icc 1 b, if P n then (n : ℝ)⁻¹ else 0

theorem main : H1 → H2 → OMA.R_mo_292417_R1.H1 := by
  intro h1 h2
  obtain ⟨c, hc, M, hcounts⟩ := h1
  let B : ℕ := max M (2 ^ 16)
  have hB : 0 < (B : ℝ) := by
    have h : 0 < B := (by decide : 0 < 2 ^ 16).trans_le (le_max_right _ _)
    exact_mod_cast h
  let k := min (c / (32 * Real.log 2)) ((B : ℝ)⁻¹)
  have hk : 0 < k := lt_min (div_pos hc (by positivity)) (inv_pos.mpr hB)
  refine ⟨k, hk, fun b m hm hmb => ?_⟩
  let w (n : ℕ) : ℝ := if Nat.Prime (m - n) then (n : ℝ)⁻¹ else 0
  change k ≤ ∑ n : Set.Icc (1 : ℕ) b, w n.val
  rw [← sum_subtype (Icc 1 b) (p := (· ∈ Set.Icc (1 : ℕ) b))
    (fun _ => mem_Icc) w]
  by_cases hmB : B ≤ m
  · have hmLarge : 2 ^ 16 ≤ m := (le_max_right _ _).trans hmB
    have hmM : M ≤ m := (le_max_left _ _).trans hmB
    exact (min_le_left _ _).trans (h2 (fun n => Nat.Prime (m - n)) m b c hmLarge hmb hc (hcounts m hmM))
  · have hn : m - 2 ∈ Icc 1 b := mem_Icc.mpr ⟨by omega, by omega⟩
    have hnpos : 0 < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 2 by omega)
    have hprime : Nat.Prime (m - (m - 2)) := by
      rw [show m - (m - 2) = 2 by omega]
      exact Nat.prime_two
    calc
      k ≤ (B : ℝ)⁻¹ := min_le_right _ _
      _ ≤ ((m - 2 : ℕ) : ℝ)⁻¹ :=
        (inv_le_inv₀ hB hnpos).mpr (by exact_mod_cast (show m - 2 ≤ B by omega))
      _ = w (m - 2) := (if_pos hprime).symm
      _ ≤ ∑ n ∈ Icc 1 b, w n := by
        apply single_le_sum _ hn
        intro n _
        dsimp [w]
        split <;> positivity

end OMA.R_mo_292417_R1_H1_R1
