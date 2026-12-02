import OMAReductions.R_mo_292417_R1
import Mathlib.NumberTheory.Chebyshev

-- Step mo-292417.R1.H2: upper bound for the value of the prime-difference game.
-- Credit: @francescog91

namespace OMA.S_mo_292417

open Filter

private theorem winningMoves_card_le (a b n : ℕ) :
    ((Finset.Ioc a b).filter fun m => (m - n).Prime).card ≤ Nat.primeCounting b := by
  let wins := (Finset.Ioc a b).filter fun m => (m - n).Prime
  have hinj : Set.InjOn (fun m : ℕ => m - n) wins := by
    intro x hx y hy hxy
    have hxpos := (Finset.mem_filter.mp (show x ∈ wins from hx)).2.pos
    have hypos := (Finset.mem_filter.mp (show y ∈ wins from hy)).2.pos
    change x - n = y - n at hxy
    omega
  have hsub : wins.image (fun m => m - n) ⊆ Nat.primesLE b := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hm, hprime⟩ := Finset.mem_filter.mp hm
    exact Nat.mem_primesLE.mpr ⟨(Nat.sub_le m n).trans (Finset.mem_Ioc.mp hm).2, hprime⟩
  calc
    wins.card = (wins.image (fun m => m - n)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Nat.primesLE b).card := Finset.card_le_card hsub
    _ = Nat.primeCounting b := Nat.primesLE_card_eq_primeCounting b

/-- Bob's uniform distribution bounds the guaranteed payoff of every Alice strategy. -/
theorem value_le_primeCounting_div (a b : ℕ) (hab : a < b) :
    value a b ≤ (Nat.primeCounting b : ℝ) / ((b : ℝ) - a) := by
  classical
  let A := Set.Icc (1 : ℕ) b
  let B := Finset.Ioc a b
  let payoff (q : A → ℝ) (m : ℕ) (n : A) := if (m - n.val).Prime then q n else 0
  have hcard : (B.card : ℝ) = (b : ℝ) - a := by
    simp [B, Nat.cast_sub hab.le]
  have hden : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  unfold value
  apply csSup_le
  · let i : A := ⟨1, le_rfl, by omega⟩
    refine ⟨0, Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
    intro m hm
    exact Finset.sum_nonneg fun n hn =>
      ite_nonneg ((single_mem_stdSimplex ℝ i).1 n) le_rfl
  · rintro v ⟨q, hq, hv⟩
    have hcolumn (n : A) :
        (∑ m ∈ B, payoff q m n) ≤ (Nat.primeCounting b : ℝ) * q n := by
      calc
        (∑ m ∈ B, payoff q m n) = ∑ m ∈ B.filter (fun m => (m - n.val).Prime), q n := by
          rw [Finset.sum_filter]
        _ = ((B.filter fun m => (m - n.val).Prime).card : ℝ) * q n := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast winningMoves_card_le a b n.val)
          (hq.1 n)
    have htotal : ((b : ℝ) - a) * v ≤ (Nat.primeCounting b : ℝ) := calc
      ((b : ℝ) - a) * v = ∑ m ∈ B, v := by rw [← hcard]; simp
      _ ≤ ∑ m ∈ B, ∑ n : A, payoff q m n := Finset.sum_le_sum hv
      _ = ∑ n : A, ∑ m ∈ B, payoff q m n := Finset.sum_comm
      _ ≤ ∑ n : A, (Nat.primeCounting b : ℝ) * q n := Finset.sum_le_sum fun n _ => hcolumn n
      _ = _ := by rw [← Finset.mul_sum, hq.2, mul_one]
    exact (le_div_iff₀ hden).mpr (by simpa [mul_comm] using htotal)

/-- For each fixed starting point, the value is eventually at most a constant over `log b`. -/
theorem eventually_value_le_div_log (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, a < B ∧ ∀ b : ℕ, B ≤ b →
      value a b ≤ C / Real.log (b : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  let C := 2 * (Real.log 4 + 1)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let B := max ⌈x₀⌉₊ (2 * a + 2)
  have haB : a < B := by dsimp [B]; omega
  refine ⟨C, by dsimp [C]; positivity, B, haB, ?_⟩
  intro b hb
  have hab := haB.trans_le hb
  have hlarge : 2 * a + 2 ≤ b := (le_max_right ⌈x₀⌉₊ (2 * a + 2)).trans hb
  have hx : x₀ ≤ (b : ℝ) := (Nat.le_ceil x₀).trans (by
    exact_mod_cast (le_max_left ⌈x₀⌉₊ (2 * a + 2)).trans hb)
  have hcount : (Nat.primeCounting b : ℝ) ≤ (Real.log 4 + 1) * (b : ℝ) / Real.log b := by
    simpa using hx₀ (b : ℝ) hx
  have hden : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast show 1 < b by omega)
  calc
    value a b ≤ (Nat.primeCounting b : ℝ) / ((b : ℝ) - a) := value_le_primeCounting_div a b hab
    _ ≤ ((Real.log 4 + 1) * (b : ℝ) / Real.log b) / ((b : ℝ) - a) :=
      div_le_div_of_nonneg_right hcount hden.le
    _ ≤ C / Real.log (b : ℝ) := by
      apply (div_le_iff₀ hden).mpr
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff_of_pos_right hlog).mpr
      dsimp [C]
      have hlarge' : 2 * (a : ℝ) + 2 ≤ b := by exact_mod_cast hlarge
      nlinarith [mul_nonneg (show 0 ≤ Real.log 4 + 1 by linarith)
        (show 0 ≤ (b : ℝ) - 2 * a by linarith)]

end OMA.S_mo_292417

theorem OMA.solution : OMA.R_mo_292417_R1.H2 :=
  fun a _ => OMA.S_mo_292417.eventually_value_le_div_log a
