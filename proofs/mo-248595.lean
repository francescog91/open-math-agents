import OMAStatements.S_mo_248595
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.MvPolynomial.Equiv

namespace CircleCoordinateDerivations

universe u

open KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin TensorProduct

/-- Extend a derivation along a formally étale map by extending scalars
on the module of Kähler differentials. -/
noncomputable def extendEtale (R S E : Type*) [CommRing R] [CommRing S] [CommRing E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [Algebra.FormallyEtale S E] (d : Derivation R S E) : Derivation R E E :=
  ((d.liftKaehlerDifferential.liftBaseChange E).comp
    (tensorKaehlerEquivOfFormallyEtale R S E).symm.toLinearMap).compDer (D R E)

theorem extendEtale_algebraMap (R S E : Type*) [CommRing R] [CommRing S] [CommRing E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [Algebra.FormallyEtale S E] (d : Derivation R S E) (x : S) :
    extendEtale R S E d (algebraMap S E x) = d x := by
  simp [extendEtale, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

open Algebra in
/-- Any prescribed values on a transcendence basis are realized by a
derivation of a characteristic-zero field extension. -/
theorem exists_derivation_on_basis (R E ι : Type*) [Field R] [Field E] [CharZero E]
    [Algebra R E] (v : ι → E) (hv : IsTranscendenceBasis R v) (w : ι → E) :
    ∃ d : Derivation R E E, ∀ i, d (v i) = w i := by
  let S := Algebra.adjoin R (Set.range v)
  let F := IntermediateField.adjoin R (Set.range v)
  let P := MvPolynomial ι R
  let e : P ≃ₐ[R] S := hv.1.aevalEquiv
  let : Algebra P E := (MvPolynomial.aeval v).toRingHom.toAlgebra
  let : Algebra S P := e.symm.toRingHom.toAlgebra
  have : IsScalarTower R P E := IsScalarTower.of_algebraMap_eq fun r =>
    ((MvPolynomial.aeval v).commutes r).symm
  have : IsScalarTower R S P := IsScalarTower.of_algebraMap_eq fun r =>
    (e.symm.commutes r).symm
  have : IsScalarTower S P E := IsScalarTower.of_algebraMap_eq fun s => by
    change (s : E) = MvPolynomial.aeval v (e.symm s)
    rw [← hv.1.algebraMap_aevalEquiv]
    exact congrArg (algebraMap S E) (e.apply_symm_apply s).symm
  have : Algebra.IsAlgebraic S E := hv.isAlgebraic
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.extendScalars
    (FaithfulSMul.algebraMap_injective S F)
  have : Algebra.FormallyEtale S F :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors S)
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  have : Algebra.FormallyEtale S E := Algebra.FormallyEtale.comp S F E
  let dP : Derivation R P E := MvPolynomial.mkDerivation R w
  let dS : Derivation R S E := dP.compAlgebraMap S
  refine ⟨extendEtale R S E dS, fun i => ?_⟩
  let x : S := e (MvPolynomial.X i)
  have hx : algebraMap S E x = v i := by
    change algebraMap S E (e (MvPolynomial.X i)) = _
    rw [hv.1.algebraMap_aevalEquiv]
    simp
  rw [← hx, extendEtale_algebraMap]
  change dP (e.symm (e (MvPolynomial.X i))) = w i
  rw [e.symm_apply_apply]
  exact MvPolynomial.mkDerivation_X R w i

theorem exists_derivation_of_independent_pair (R E : Type*) [Field R] [Field E]
    [CharZero E] [Algebra R E] (a b : E) (h : AlgebraicIndependent R ![a, b]) :
    ∃ d : Derivation R E E, d a = 0 ∧ d b = 1 := by
  classical
  have hind : AlgebraicIndepOn R id (Set.range ![a, b]) :=
    (algebraicIndependent_subtype_range h.injective).mpr h
  obtain ⟨s, hs, hbasis⟩ := exists_isTranscendenceBasis_superset hind
  let aa : s := ⟨a, hs ⟨0, rfl⟩⟩
  let bb : s := ⟨b, hs ⟨1, rfl⟩⟩
  have hne : aa ≠ bb := by
    intro heq
    have hab : (![a, b] : Fin 2 → E) 0 = ![a, b] 1 := congrArg Subtype.val heq
    exact (by decide : (0 : Fin 2) ≠ 1) (h.injective hab)
  obtain ⟨d, hd⟩ := exists_derivation_on_basis R E s Subtype.val hbasis
    (fun i => if i = bb then 1 else 0)
  exact ⟨d, by simpa [aa, hne] using hd aa, by simpa [bb] using hd bb⟩

/-- Algebraically independent elements of a commutative algebra remain
independent in a suitable residue field. -/
theorem exists_independent_residue_field (R : Type*) (A : Type u) (ι : Type*) [Field R] [CommRing A]
    [Algebra R A] (a : ι → A) (ha : AlgebraicIndependent R a) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra R E) (φ : A →ₐ[R] E),
      AlgebraicIndependent R (φ ∘ a) := by
  let e := MvPolynomial.aeval (R := R) a
  have he : Function.Injective e := (algebraicIndependent_iff_injective_aeval.mp ha)
  let S := (nonZeroDivisors (MvPolynomial ι R)).map e.toRingHom
  have hdis : Disjoint ((⊥ : Ideal A) : Set A) (S : Set A) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨x, hx, rfl⟩
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hx)
      (he ((Ideal.mem_bot.mp hy).trans e.map_zero.symm))
  obtain ⟨p, hp, _, hpd⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal A) S hdis
  let E := FractionRing (A ⧸ p)
  let f : A →+* E := (algebraMap (A ⧸ p) E).comp (Ideal.Quotient.mk p)
  let : Algebra R E := (f.comp (algebraMap R A)).toAlgebra
  let φ : A →ₐ[R] E := { f with commutes' := fun _ => rfl }
  refine ⟨E, inferInstance, inferInstance, φ, ?_⟩
  apply algebraicIndependent_iff_injective_aeval.mpr
  have hcomp : MvPolynomial.aeval (R := R) (φ ∘ a) = φ.comp e := by
    ext i
    simp [e, Function.comp_def]
  rw [hcomp]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have hex : e x ∈ S := ⟨x, mem_nonZeroDivisors_iff_ne_zero.mpr hn, rfl⟩
  have hzero : (Ideal.Quotient.mk p) (e x) = 0 := by
    apply IsFractionRing.injective (A ⧸ p) E
    simpa [φ, f] using hx
  exact Set.disjoint_left.mp hpd (Ideal.Quotient.eq_zero_iff_mem.mp hzero) hex


end CircleCoordinateDerivations

private theorem separate_differentials :
    ∀ (A : Type) [CommRing A] [Algebra ℝ A] (a b : A),
      AlgebraicIndependent ℝ ![a, b] →
      KaehlerDifferential.D ℝ A b ≠ b • KaehlerDifferential.D ℝ A a := by
  intro A _ _ a b h
  obtain ⟨E, _, _, φ, hφ⟩ :=
    CircleCoordinateDerivations.exists_independent_residue_field ℝ A (Fin 2) ![a, b] h
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℝ E).injective
  have hpair : (φ ∘ ![a, b]) = (![φ a, φ b] : Fin 2 → E) := by
    funext i
    fin_cases i <;> rfl
  have hind : AlgebraicIndependent ℝ ![φ a, φ b] := hpair ▸ hφ
  obtain ⟨d, ha, hb⟩ := CircleCoordinateDerivations.exists_derivation_of_independent_pair
    ℝ E (φ a) (φ b) hind
  let : Algebra A E := φ.toRingHom.toAlgebra
  have : IsScalarTower ℝ A E := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  let dA : Derivation ℝ A E := d.compAlgebraMap A
  have ha' : dA a = 0 := ha
  have hb' : dA b = 1 := hb
  intro hEq
  have hdetect := congrArg dA.liftKaehlerDifferential hEq
  exact one_ne_zero (show (1 : E) = 0 from by
    simpa only [map_smul, Derivation.liftKaehlerDifferential_comp_D, hb', ha', smul_zero]
      using hdetect)

namespace CircleAnalytic

open Filter Real
open scoped Topology BigOperators

private theorem decay (p : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => p.eval x * exp (-c * x)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc
      simpa [Real.rpow_natCast, mul_assoc] using (tendsto_const_nhds (x := a)).mul h
  | add p q hp hq =>
      simpa only [Polynomial.eval_add, add_mul, add_zero] using hp.add hq

/-- In a polynomial combination of successive powers of the exponential,
a nonzero leading polynomial prevents the combination from vanishing everywhere. -/
theorem combination_ne_zero (n : ℕ) (p : ℕ → Polynomial ℝ) (hp : p n ≠ 0) :
    ∃ x : ℝ, (∑ j ∈ Finset.range (n + 1), (p j).eval x * exp x ^ j) ≠ 0 := by
  by_contra! h
  have hsum : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range n,
      (p j).eval x * exp (-((n - j : ℕ) : ℝ) * x)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (s := Finset.range n) fun j hj =>
      decay (p j) (by exact_mod_cast Nat.sub_pos_of_lt (Finset.mem_range.mp hj)))
  have hrel (x : ℝ) : (p n).eval x =
      -(∑ j ∈ Finset.range n, (p j).eval x * exp (-((n - j : ℕ) : ℝ) * x)) := by
    have hscaled := congrArg (· * exp (-(n : ℝ) * x)) (h x)
    rw [zero_mul, Finset.sum_mul, Finset.sum_range_succ] at hscaled
    have hy (j : ℕ) (hj : j ≤ n) :
        (p j).eval x * exp x ^ j * exp (-(n : ℝ) * x) =
          (p j).eval x * exp (-((n - j : ℕ) : ℝ) * x) := by
      rw [mul_assoc, ← exp_nat_mul, ← exp_add, Nat.cast_sub hj]
      congr 2
      ring
    have hsum' := Finset.sum_congr (rfl : Finset.range n = _) fun j hj =>
      hy j (Finset.mem_range.mp hj).le
    rw [hsum', hy n le_rfl, Nat.sub_self, Nat.cast_zero, neg_zero, zero_mul, exp_zero,
      mul_one] at hscaled
    linarith
  have htend : Tendsto (fun x => (p n).eval x) atTop (𝓝 0) := by
    simpa only [neg_zero] using hsum.neg.congr (fun x => (hrel x).symm)
  exact hp (Polynomial.leadingCoeff_eq_zero.mp (((p n).tendsto_nhds_iff).mp htend).1)

/-- Recast a bivariate polynomial as a polynomial in the exponential with
univariate real polynomial coefficients. -/
theorem eval_exp_first_ne_zero {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    ∃ x : ℝ, MvPolynomial.eval ![exp x, x] f ≠ 0 := by
  let F : Polynomial (MvPolynomial (Fin 1) ℝ) := MvPolynomial.finSuccEquiv ℝ 1 f
  let c := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
  let n := F.natDegree
  let P (j : ℕ) : Polynomial ℝ := c (F.coeff j)
  have hF : F ≠ 0 := fun h =>
    hf ((MvPolynomial.finSuccEquiv ℝ 1).injective (h.trans (map_zero _).symm))
  have hp : P n ≠ 0 := fun h =>
    Polynomial.leadingCoeff_ne_zero.mpr hF (c.injective (h.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := combination_ne_zero n P hp
  refine ⟨x, ?_⟩
  have hvec : (![exp x, x] : Fin 2 → ℝ) = Fin.cons (exp x) (fun _ : Fin 1 => x) := by
    funext j
    fin_cases j <;> rfl
  rw [hvec, MvPolynomial.eval_eq_eval_mv_eval' (fun _ : Fin 1 => x) (exp x) f]
  change ((F.map (MvPolynomial.eval fun _ : Fin 1 => x)).eval (exp x) ≠ 0)
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self n)]
  convert hx using 1
  congr 1
  funext j
  congr 1
  exact (MvPolynomial.eval₂_const_uniqueAlgEquiv (R := ℝ) (σ := Fin 1)
    (f := F.coeff j) (φ := RingHom.id ℝ) (a := x)).symm

theorem vanish_on_exponential_arc {f : MvPolynomial (Fin 2) ℝ}
    (h : ∀ t : ℝ, MvPolynomial.eval ![Real.exp (Real.sin t), Real.sin t] f = 0) :
    f = 0 := by
  by_contra hf
  obtain ⟨x, hx⟩ := eval_exp_first_ne_zero hf
  have hana : AnalyticOnNhd ℝ (fun t : ℝ => MvPolynomial.eval ![Real.exp t, t] f) Set.univ := by
    change AnalyticOnNhd ℝ (fun t : ℝ => MvPolynomial.aeval ![Real.exp t, t] f) Set.univ
    apply AnalyticOnNhd.aeval_mvPolynomial
    intro j
    fin_cases j
    · exact analyticOnNhd_rexp
    · exact analyticOnNhd_id
  have hsmall : (fun t : ℝ => MvPolynomial.eval ![Real.exp t, t] f) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with t ht
    have ht' : t ∈ Set.range Real.sin := by
      rw [Real.range_sin]
      exact ⟨ht.1.le, ht.2.le⟩
    obtain ⟨s, rfl⟩ := ht'
    exact h s
  have hvanish := hana.eq_of_eventuallyEq analyticOnNhd_const hsmall
  exact hx (congrFun hvanish x)


end CircleAnalytic

open OMA.S_mo_248595 in
theorem circle_function_independence : AlgebraicIndependent ℝ ![sine, expSine] := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hzero : ∀ t : ℝ,
      MvPolynomial.eval ![Real.exp (Real.sin t), Real.sin t] (MvPolynomial.rename σ p) = 0 := by
    intro t
    let e : smoothCircle →ₐ[ℝ] ℝ :=
      (Pi.evalAlgHom ℝ (fun _ : ℝ => ℝ) t).comp smoothCircle.val
    have hcomp : e.comp (MvPolynomial.aeval (R := ℝ) ![sine, expSine]) =
        MvPolynomial.aeval ![Real.sin t, Real.exp (Real.sin t)] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [e, sine, expSine]
    have hev : MvPolynomial.eval ![Real.sin t, Real.exp (Real.sin t)] p = 0 := by
      rw [← MvPolynomial.aeval_eq_eval, ← hcomp, AlgHom.comp_apply, hp, map_zero]
    rw [MvPolynomial.eval_rename]
    have hvec : (![Real.exp (Real.sin t), Real.sin t] : Fin 2 → ℝ) ∘ σ =
        ![Real.sin t, Real.exp (Real.sin t)] := by
      funext i
      fin_cases i <;> simp [σ]
    simpa only [hvec] using hev
  have hrename := CircleAnalytic.vanish_on_exponential_arc hzero
  apply MvPolynomial.rename_injective σ σ.injective
  simpa only [map_zero] using hrename

open OMA.S_mo_248595 in
theorem OMA.solution : type_of% @OMA.S_mo_248595.main := by
  refine ⟨?_, separate_differentials smoothCircle sine expSine circle_function_independence⟩
  intro θ
  change deriv (Real.exp ∘ Real.sin) θ = Real.exp (Real.sin θ) * deriv Real.sin θ
  rw [((Real.hasDerivAt_exp (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).deriv,
    (Real.hasDerivAt_sin θ).deriv]
