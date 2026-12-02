import OMAReductions.R_mo_292417_R1_H1_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PrimeGameDyadicMass

open Finset

/-- The distances in the `j`th dyadic interval before Bob's move. -/
def band (j : ℕ) : Finset ℕ := Ico (2 ^ j) (2 ^ (j + 1))

/-- A set of disjoint bands with lengths between the three-quarter power of
the move and half of it, up to absolute factors. -/
def bands (m : ℕ) : Finset ℕ :=
  let L := Nat.log 2 m
  Ico (L - L / 4) (L - 1)

noncomputable def weight (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℝ :=
  if P n then (n : ℝ)⁻¹ else 0

private theorem nonneg_weight (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : 0 ≤ weight P n := by
  unfold weight
  split <;> positivity

private theorem band_mass (P : ℕ → Prop) [DecidablePred P] {m j : ℕ} {c : ℝ} (hm : 1 < m)
    (hcount : c * (2 : ℝ) ^ j ≤ ((band j).filter P).card * Real.log m) :
    c / (2 * Real.log m) ≤ ∑ n ∈ band j, weight P n := by
  let S := (band j).filter P
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have htwo : 0 < (2 : ℝ) ^ j := by positivity
  have hdiv : c / Real.log m ≤ (S.card : ℝ) / (2 : ℝ) ^ j :=
    (div_le_div_iff₀ hlog htwo).mpr hcount
  calc
    c / (2 * Real.log m) = (c / Real.log m) / 2 := by ring
    _ ≤ ((S.card : ℝ) / (2 : ℝ) ^ j) / 2 :=
      div_le_div_of_nonneg_right hdiv (by norm_num)
    _ = ∑ _n ∈ S, ((2 : ℝ) ^ (j + 1))⁻¹ := by
      simp [pow_succ, div_eq_mul_inv, mul_assoc, mul_comm]
    _ ≤ ∑ n ∈ S, weight P n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hb, hp⟩ := mem_filter.mp hn
      have hlt : n < (2 : ℕ) ^ (j + 1) := (mem_Ico.mp hb).2
      have hnpos : 0 < n := (by positivity : 0 < (2 : ℕ) ^ j).trans_le (mem_Ico.mp hb).1
      rw [weight, if_pos hp]
      exact (inv_le_inv₀ (by positivity) (by exact_mod_cast hnpos)).mpr (by exact_mod_cast hlt.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => nonneg_weight P n

private theorem bands_disjoint (m : ℕ) : (↑(bands m) : Set ℕ).PairwiseDisjoint band := by
  intro j _ k _ hjk
  apply disjoint_left.mpr
  intro n hn hn'
  obtain ⟨hjl, hju⟩ := mem_Ico.mp hn
  obtain ⟨hkl, hku⟩ := mem_Ico.mp hn'
  rcases lt_or_gt_of_ne hjk with h | h
  · have hh : (2 : ℕ) ^ (j + 1) ≤ 2 ^ k := by gcongr <;> omega
    exact (hju.trans_le (hh.trans hkl)).false
  · have hh : (2 : ℕ) ^ (k + 1) ≤ 2 ^ j := by gcongr <;> omega
    exact (hku.trans_le (hh.trans hjl)).false

private theorem bands_subset {m b : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    (bands m).biUnion band ⊆ Icc 1 b := by
  intro n hn
  obtain ⟨j, hj, hjn⟩ := mem_biUnion.mp hn
  have hj' : j < Nat.log 2 m - 1 := (mem_Ico.mp hj).2
  obtain ⟨hnl, hnu⟩ := mem_Ico.mp hjn
  have hpow : (2 : ℕ) ^ (j + 1) ≤ 2 ^ Nat.log 2 m := by gcongr <;> omega
  exact mem_Icc.mpr ⟨(by positivity : 0 < (2 : ℕ) ^ j).trans_le hnl,
    hnu.le.trans (hpow.trans ((Nat.pow_log_le_self 2 hm.ne').trans hmb))⟩

/-- Uniform lower bounds on counts in the dyadic bands give positive
reciprocal mass. The constant does not depend on either player's upper limit. -/
theorem mass_of_dyadic_counts (P : ℕ → Prop) [DecidablePred P]
    {m b : ℕ} {c : ℝ} (hm : 2 ^ 16 ≤ m) (hmb : m ≤ b)
    (hc : 0 < c) (hcount : ∀ j ∈ bands m,
      c * (2 : ℝ) ^ j ≤ ((band j).filter P).card * Real.log m) :
    c / (32 * Real.log 2) ≤ ∑ n ∈ Icc 1 b, weight P n := by
  let L := Nat.log 2 m
  have hL : 16 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hm
  have hmp : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : L ≤ 8 * (bands m).card := by
    change Nat.log 2 m ≤ 8 * (bands m).card
    simp only [bands, Nat.card_Ico]
    omega
  have hcardR : (L : ℝ) ≤ 8 * ((bands m).card : ℝ) := by exact_mod_cast hcard
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hlt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hlog_le : Real.log (m : ℝ) ≤ (2 * (L : ℝ)) * Real.log 2 := by
    calc
      Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
      _ = ((L : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlog2.le
  have hden : 2 * Real.log (m : ℝ) ≤ ((bands m).card : ℝ) * (32 * Real.log 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hcardR hlog2.le]
  calc
    c / (32 * Real.log 2) ≤ ((bands m).card : ℝ) * (c / (2 * Real.log m)) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hden hc.le]
    _ = ∑ _j ∈ bands m, c / (2 * Real.log m) := by simp
    _ ≤ ∑ j ∈ bands m, ∑ n ∈ band j, weight P n := by
      apply sum_le_sum
      intro j hj
      exact band_mass P hm1 (hcount j hj)
    _ = ∑ n ∈ (bands m).biUnion band, weight P n := (sum_biUnion (bands_disjoint m)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (bands_subset hmp hmb) fun n _ _ => nonneg_weight P n

end PrimeGameDyadicMass

theorem OMA.solution : OMA.R_mo_292417_R1_H1_R1.H2 := by
  intro P _ m b c hm hmb hc hcounts
  simpa only [PrimeGameDyadicMass.band, PrimeGameDyadicMass.bands, PrimeGameDyadicMass.weight] using
    (PrimeGameDyadicMass.mass_of_dyadic_counts P hm hmb hc (by simpa only
      [PrimeGameDyadicMass.band, PrimeGameDyadicMass.bands] using hcounts))
