import OMAStatements.S_mo_292417
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.R_mo_292417_R1

open OMA.S_mo_292417

private lemma sum_inv_moves (b : ℕ) :
    (∑ n : Set.Icc (1 : ℕ) b, (n.val : ℝ)⁻¹) = (harmonic b : ℝ) := by
  let e : Fin b ≃ Set.Icc (1 : ℕ) b :=
    { toFun := fun i => ⟨i.val + 1, by exact ⟨by omega, i.isLt⟩⟩
      invFun := fun n => ⟨n.val - 1, by
        have hn : 1 ≤ n.val ∧ n.val ≤ b := n.property
        omega⟩
      left_inv := fun i => Fin.ext (by
        change i.val + 1 - 1 = i.val
        omega)
      right_inv := fun n => Subtype.ext (by
        have hn : 1 ≤ n.val ∧ n.val ≤ b := n.property
        exact Nat.sub_add_cancel hn.1) }
  calc
    _ = ∑ i : Fin b, ((i.val + 1 : ℕ) : ℝ)⁻¹ := by
      symm
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    _ = (harmonic b : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹), harmonic,
        Rat.cast_sum]
      simp

private lemma bounded_guarantees {a b : ℕ} (hab : a < b) :
    BddAbove {v : ℝ | ∃ q ∈ stdSimplex ℝ (Set.Icc (1 : ℕ) b),
      ∀ m ∈ Finset.Ioc a b,
        v ≤ ∑ n : Set.Icc (1 : ℕ) b, if Nat.Prime (m - n.val) then q n else 0} := by
  refine ⟨1, ?_⟩
  rintro v ⟨q, hq, hv⟩
  have hb : b ∈ Finset.Ioc a b := Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩
  calc
    v ≤ ∑ n : Set.Icc (1 : ℕ) b, if Nat.Prime (b - n.val) then q n else 0 := hv b hb
    _ ≤ ∑ n, q n := by
      apply Finset.sum_le_sum
      intro n _
      split <;> first | exact le_rfl | exact hq.1 n
    _ = 1 := hq.2

private lemma lower {k : ℝ}
    (hweights : ∀ (b m : ℕ), 3 ≤ m → m ≤ b →
      k ≤ ∑ n : Set.Icc (1 : ℕ) b, if Nat.Prime (m - n.val) then ((n.val : ℝ)⁻¹) else 0)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) : k / (harmonic b : ℝ) ≤ value a b := by
  have hh : (0 : ℝ) < harmonic b :=
    (Real.log_pos (by exact_mod_cast (show 1 < b + 1 by omega))).trans_le
      (log_add_one_le_harmonic b)
  let q (n : Set.Icc (1 : ℕ) b) : ℝ := (n.val : ℝ)⁻¹ / harmonic b
  have hq : q ∈ stdSimplex ℝ (Set.Icc (1 : ℕ) b) := by
    refine ⟨fun n => div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hh.le, ?_⟩
    simp only [q, ← Finset.sum_div, sum_inv_moves, div_self hh.ne']
  apply le_csSup (bounded_guarantees hab)
  refine ⟨q, hq, fun m hm => ?_⟩
  obtain ⟨ham, hmb⟩ := Finset.mem_Ioc.mp hm
  have hw := hweights b m (by omega) hmb
  calc
    k / (harmonic b : ℝ) ≤ (∑ n : Set.Icc (1 : ℕ) b,
        if Nat.Prime (m - n.val) then (n.val : ℝ)⁻¹ else 0) / harmonic b :=
      div_le_div_of_nonneg_right hw hh.le
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n _
      dsimp [q]
      split <;> simp_all

/-- A uniform lower bound for inverse distances from each eligible move to primes. -/
def H1 : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ (b m : ℕ), 3 ≤ m → m ≤ b →
    k ≤ ∑ n : Set.Icc (1 : ℕ) b, if Nat.Prime (m - n.val) then ((n.val : ℝ)⁻¹) else 0

/-- The upper bound from averaging Alice's payoff against uniform Bob moves. -/
def H2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ C : ℝ, 0 < C ∧
    ∃ B : ℕ, a < B ∧ ∀ b : ℕ, B ≤ b → value a b ≤ C / Real.log (b : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_292417.main := by
  intro h1 h2 a ha
  obtain ⟨k, hk, hweights⟩ := h1
  obtain ⟨C, hC, B, hB, hupper⟩ := h2 a ha
  refine ⟨1, by norm_num, k / 2, C, by positivity, hC, B, hB, ?_⟩
  intro b hb
  have hab : a < b := hB.trans_le hb
  have hlog : 1 ≤ Real.log (b : ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < b by omega))).mpr
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ b by omega))
  have hden : (harmonic b : ℝ) ≤ 2 * Real.log (b : ℝ) := by
    linarith [harmonic_le_one_add_log b]
  have hpos : (0 : ℝ) < harmonic b :=
    (Real.log_pos (by exact_mod_cast (show 1 < b + 1 by omega))).trans_le
      (log_add_one_le_harmonic b)
  rw [Real.rpow_neg_one]
  constructor
  · calc
      k / 2 * (Real.log (b : ℝ))⁻¹ = k / (2 * Real.log (b : ℝ)) := by ring
      _ ≤ k / (harmonic b : ℝ) := div_le_div_of_nonneg_left hk.le hpos hden
      _ ≤ value a b := lower hweights ha hab
  · simpa only [div_eq_mul_inv] using hupper b hb

end OMA.R_mo_292417_R1
