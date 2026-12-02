import OMAReductions.R_mo_292417_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting

namespace OMA.R_mo_292417_R1_H1_R1_H1_R1

open scoped Chebyshev

/-- Starting on the right, take complete successive blocks until the next block would extend
past `lo`. A single block of length at most `cap` accounts for the uncovered part. -/
private theorem tileBackward {P : ℕ → ℝ} (hP : Monotone P)
    {weight : ℝ} (hweight : 0 ≤ weight) (block : ℕ → ℕ) {lo top cap : ℕ}
    (hblock : ∀ x : ℕ, lo ≤ x → x ≤ top → 0 < block x ∧ block x ≤ cap ∧
      weight * (block x : ℝ) ≤ P x - P (x - block x)) :
    ∀ hi : ℕ, lo ≤ hi → hi ≤ top →
      weight * ((hi - lo - cap : ℕ) : ℝ) ≤ P hi - P lo := by
  intro hi
  induction hi using Nat.strong_induction_on with
  | h hi ih =>
    intro hlo htop
    obtain ⟨hpos, hcap, hcount⟩ := hblock hi hlo htop
    by_cases hfit : block hi ≤ hi - lo
    · have hleft : lo ≤ hi - block hi := by omega
      have hsmaller : hi - block hi < hi := by omega
      have hrest := ih (hi - block hi) hsmaller hleft (hsmaller.le.trans htop)
      have hlength : hi - lo - cap ≤ block hi + (hi - block hi - lo - cap) := by omega
      calc
        weight * ((hi - lo - cap : ℕ) : ℝ) ≤
            weight * ((block hi + (hi - block hi - lo - cap) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hlength) hweight
        _ ≤ P hi - P lo := by
          push_cast
          rw [mul_add]
          linarith
    · have hlength : hi - lo - cap = 0 := by omega
      simpa [hlength] using sub_nonneg.mpr (hP hlo)

private theorem primeInterval_card {low high : ℕ} (h : low ≤ high) :
    ((((Finset.Ioc low high).filter Nat.Prime).card : ℕ) : ℝ) =
      (Nat.primeCounting high : ℝ) - Nat.primeCounting low := by
  have hsets : (Finset.Ioc low high).filter Nat.Prime =
      Nat.primesLE high \ Nat.primesLE low := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hl, hh⟩, hp⟩
      exact ⟨⟨hh, hp⟩, fun hlow => (not_le_of_gt hl) hlow.1⟩
    · rintro ⟨⟨hh, hp⟩, hl⟩
      exact ⟨⟨lt_of_not_ge (fun hlow => hl ⟨hlow, hp⟩), hh⟩, hp⟩
  rw [hsets, Finset.card_sdiff_of_subset (Nat.primesLE_mono h),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
    Nat.cast_sub (Nat.monotone_primeCounting h)]

private theorem shortLength_le_halfBand {m j x : ℕ} (hm : 20 ≤ Nat.log 2 m)
    (hj : Nat.log 2 m - Nat.log 2 m / 4 ≤ j) (hx : x ≤ m) :
    (⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ) ≤ 2 ^ (j - 1) := by
  have hpow : m < 2 ^ (Nat.log 2 m + 1) :=
    Nat.lt_pow_succ_log_self (by decide) m
  have hexp : 2 * (Nat.log 2 m + 1) ≤ 3 * (j - 1) := by omega
  have hexp' : (Nat.log 2 m + 1 : ℝ) * (2 / 3 : ℝ) ≤ (j - 1 : ℕ) := by
    have hcast : 2 * (↑(Nat.log 2 m + 1) : ℝ) ≤ 3 * (↑(j - 1) : ℝ) := by
      exact_mod_cast hexp
    push_cast at hcast
    linarith
  apply Nat.ceil_le.mpr
  calc
    (x : ℝ) ^ (2 / 3 : ℝ) ≤ ((2 : ℝ) ^ (Nat.log 2 m + 1)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx.trans hpow.le) (by norm_num)
    _ = (2 : ℝ) ^ ((Nat.log 2 m + 1 : ℝ) * (2 / 3 : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) (Nat.log 2 m + 1) (2 / 3)).symm
    _ ≤ (2 : ℝ) ^ (↑(j - 1) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp'
    _ = ((2 ^ (j - 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- A fixed-length short-interval estimate gives a bound in every dyadic band, uniformly
in its index. The dyadic band can lose at most half its length at the last incomplete block. -/
private theorem dyadicPrimeEstimate_of_shortInterval (h : ∃ k : ℝ, 0 < k ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    k * ((⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ) : ℝ) / Real.log (x : ℝ) ≤
      (Nat.primeCounting x : ℝ) - Nat.primeCounting (x - (⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ))) :
    ∃ k : ℝ, 0 < k ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ j ∈ Finset.Ico (Nat.log 2 m - Nat.log 2 m / 4) (Nat.log 2 m - 1),
      k * ((2 ^ j : ℕ) : ℝ) / Real.log (m : ℝ) ≤
        (((Finset.Ioc (m - 2 ^ (j + 1)) (m - 2 ^ j)).filter Nat.Prime).card : ℝ) := by
  obtain ⟨k, hk, N, hlocal⟩ := h
  let threshold := max (2 ^ 20) (2 * max 2 N)
  refine ⟨k / 2, by positivity, threshold, ?_⟩
  intro m hm j hj
  obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ico.mp hj
  have hbig : 2 ^ 20 ≤ m := (le_max_left _ _).trans hm
  have hm20 : 20 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hbig
  have hmin : 2 * max 2 N ≤ m := (le_max_right _ _).trans hm
  have hm0 : m ≠ 0 := by omega
  have hj1 : 1 ≤ j := by omega
  have hbandPow : 2 ^ (j + 2) ≤ m := by
    exact (Nat.pow_le_pow_right (by decide) (show j + 2 ≤ Nat.log 2 m by omega)).trans
      (Nat.pow_log_le_self 2 hm0)
  have htwice : 2 * 2 ^ (j + 1) ≤ m := by
    calc
      2 * 2 ^ (j + 1) = 2 ^ (j + 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ (j + 2) := (pow_succ (2 : ℕ) (j + 1)).symm
      _ ≤ m := hbandPow
  let low := m - 2 ^ (j + 1)
  let high := m - 2 ^ j
  let cap := 2 ^ (j - 1)
  have hlowN : max 2 N ≤ low := by dsimp [low]; omega
  have hhighM : high ≤ m := Nat.sub_le _ _
  have hcap2 : 2 * cap = 2 ^ j := by
    calc
      2 * cap = 2 ^ (j - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ (j - 1 + 1) := (pow_succ (2 : ℕ) (j - 1)).symm
      _ = 2 ^ j := by rw [Nat.sub_add_cancel hj1]
  have hhighLow : low ≤ high := by
    dsimp [low, high]
    rw [pow_succ]
    omega
  have hleft : high - low - cap = cap := by
    dsimp [high, low]
    rw [pow_succ] at htwice ⊢
    omega
  have hmlog : 0 < Real.log (m : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < m by omega))
  have htile := tileBackward (P := fun x => (Nat.primeCounting x : ℝ))
    (fun x y hle => by
      change (Nat.primeCounting x : ℝ) ≤ (Nat.primeCounting y : ℝ)
      exact_mod_cast Nat.monotone_primeCounting hle)
    (weight := k / Real.log (m : ℝ)) (div_nonneg hk.le hmlog.le)
    (fun x : ℕ => ⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊) (lo := low) (top := m) (cap := cap) (by
      intro x hxlo hxhi
      have hx2 : 2 ≤ x := (le_max_left _ _).trans (hlowN.trans hxlo)
      have hxN : N ≤ x := (le_max_right _ _).trans (hlowN.trans hxlo)
      have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
      have hxlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx2)
      refine ⟨Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hx0 _),
        shortLength_le_halfBand hm20 hjlo hxhi, ?_⟩
      calc
        k / Real.log (m : ℝ) * ((⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ) : ℝ) =
            k * ((⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ) : ℝ) / Real.log (m : ℝ) := by ring
        _ ≤ k * ((⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ) : ℝ) / Real.log (x : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hxlog
            (Real.log_le_log hx0 (by exact_mod_cast hxhi))
        _ ≤ _ := hlocal x hxN)
    high hhighLow hhighM
  rw [hleft] at htile
  rw [primeInterval_card hhighLow]
  have hlen : (2 * (cap : ℝ)) = ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hcap2
  rw [← hlen]
  calc
    (k / 2) * (2 * (cap : ℝ)) / Real.log (m : ℝ) =
        k / Real.log (m : ℝ) * (cap : ℝ) := by ring
    _ ≤ _ := htile

/-- Subtraction from `m` reverses the endpoints and takes the distance band to its primes. -/
private theorem distance_card (m low high : ℕ) (hhigh : high ≤ m) :
    ((Finset.Ico low high).filter fun n => (m - n).Prime).card =
      ((Finset.Ioc (m - high) (m - low)).filter Nat.Prime).card := by
  refine Finset.card_bij' (fun n _ => m - n) (fun p _ => m - p) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnband, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnl, hnh⟩ := Finset.mem_Ico.mp hnband
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp⟩
  · intro p hp
    obtain ⟨hpband, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpl, hph⟩ := Finset.mem_Ioc.mp hpband
    have hback : m - (m - p) = p := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
      simpa only [hback] using hprime⟩
  · intro n hn
    have hnh := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    change m - (m - n) = n
    omega
  · intro p hp
    have hph := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    change m - (m - p) = p
    omega

private theorem dyadicDistances_of_dyadicPrimeEstimate (h : ∃ k : ℝ, 0 < k ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ j ∈ Finset.Ico (Nat.log 2 m - Nat.log 2 m / 4) (Nat.log 2 m - 1),
      k * ((2 ^ j : ℕ) : ℝ) / Real.log (m : ℝ) ≤
        (((Finset.Ioc (m - 2 ^ (j + 1)) (m - 2 ^ j)).filter Nat.Prime).card : ℝ)) :
    OMA.R_mo_292417_R1_H1_R1.H1 := by
  obtain ⟨c, hc, M, hcounts⟩ := h
  refine ⟨c, hc, max M (2 ^ 16), ?_⟩
  intro m hm j hj
  have hmM : M ≤ m := (le_max_left _ _).trans hm
  have hmbig : 2 ^ 16 ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 < m := by omega
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm1)
  have hjhigh := (Finset.mem_Ico.mp hj).2
  have hpow : 2 ^ (j + 1) ≤ m := Nat.pow_le_of_le_log (by omega) (by omega)
  have hcount := (div_le_iff₀ hlog).mp (hcounts m hmM j hj)
  rw [← distance_card m (2 ^ j) (2 ^ (j + 1)) hpow] at hcount
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcount

private theorem theta_sub_le_primeCounting_sub_mul_log {low high : ℕ} (h : low ≤ high) :
    θ (high : ℝ) - θ (low : ℝ) ≤
      ((Nat.primeCounting high : ℝ) - Nat.primeCounting low) * Real.log (high : ℝ) := by
  let allPrimes := Nat.primesLE high
  let earlyPrimes := Nat.primesLE low
  have hsub : earlyPrimes ⊆ allPrimes := Nat.primesLE_mono h
  have hcard : ((allPrimes \ earlyPrimes).card : ℝ) =
      (Nat.primeCounting high : ℝ) - Nat.primeCounting low := by
    rw [Finset.card_sdiff_of_subset hsub]
    dsimp [allPrimes, earlyPrimes]
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
      Nat.cast_sub (Nat.monotone_primeCounting h)]
  calc
    θ (high : ℝ) - θ (low : ℝ) = ∑ p ∈ allPrimes \ earlyPrimes, Real.log (p : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
      have hsum := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
      dsimp [allPrimes, earlyPrimes] at hsum ⊢
      linarith
    _ ≤ ∑ _p ∈ allPrimes \ earlyPrimes, Real.log (high : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpAll := Finset.mem_sdiff.mp hp |>.1
      exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hpAll).pos)
        (by exact_mod_cast Nat.le_of_mem_primesLE hpAll)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- A lower estimate for Chebyshev's ψ on left intervals of length `x^(2/3)`. -/
def H1 : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    k * (⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ) ≤
      ψ (x : ℝ) - ψ (x - ⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ)

/-- Higher prime powers contribute negligibly at the same scale. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ψ (x : ℝ) - θ (x : ℝ) ≤ ε * (⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ)

theorem shortIntervalEstimate_of_psi (hψ : H1) (herr : H2) :
    ∃ k : ℝ, 0 < k ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    k * ((⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ) : ℝ) / Real.log (x : ℝ) ≤
      (Nat.primeCounting x : ℝ) - Nat.primeCounting (x - (⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ)) := by
  obtain ⟨k, hk, N, hlower⟩ := hψ
  obtain ⟨E, herror⟩ := herr (k / 2) (by positivity)
  refine ⟨k / 2, by positivity, max 2 (max N E), ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxNE : max N E ≤ x := (le_max_right _ _).trans hx
  have hmain := hlower x ((le_max_left _ _).trans hxNE)
  have hsmall := herror x ((le_max_right _ _).trans hxNE)
  have hlow := Chebyshev.theta_le_psi (x - (⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ) : ℕ)
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < x by omega))
  have htheta := theta_sub_le_primeCounting_sub_mul_log (Nat.sub_le x ((⌈(x : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℕ)))
  apply (div_le_iff₀ hlog).mpr
  linarith

theorem main : H1 → H2 → OMA.R_mo_292417_R1_H1_R1.H1 := by
  intro hψ herr
  exact dyadicDistances_of_dyadicPrimeEstimate
    (dyadicPrimeEstimate_of_shortInterval (shortIntervalEstimate_of_psi hψ herr))

end OMA.R_mo_292417_R1_H1_R1_H1_R1
