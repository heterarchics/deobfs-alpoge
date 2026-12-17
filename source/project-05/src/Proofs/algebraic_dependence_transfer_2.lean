module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence
public import Proofs.mv_polynomial_l1_norm_2
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem eval_optionEquivLeft_aeval {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun h H

theorem polynomial_relation_implies_algebraic {E K : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    {σ : Type} (y : σ → K) (hy : ∀ s, y s ∈ F) (x : K) (H : MvPolynomial (Option σ) ℤ)
    (hH : aeval (fun o : Option σ => o.elim x y) H = 0)
    (hl : aeval y (optionEquivLeft ℤ σ H).leadingCoeff ≠ 0) : IsAlgebraic F x := by
  let f : MvPolynomial σ ℤ →+* F := (aeval fun s => (⟨y s, hy s⟩ : F)).toRingHom
  have hcomp : (algebraMap F K).comp f = (aeval y).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [f]) (fun s => by simp [f])
  have hlc : f (optionEquivLeft ℤ σ H).leadingCoeff ≠ 0 := by
    intro h0
    apply hl
    have hfK : ∀ q, algebraMap F K (f q) = aeval y q := fun q => RingHom.congr_fun hcomp q
    rw [← hfK, h0, map_zero]
  refine ⟨(optionEquivLeft ℤ σ H).map f, fun h0 => hlc ?_, ?_⟩
  · rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero f hlc, h0, Polynomial.leadingCoeff_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, eval_optionEquivLeft_aeval, hH]

theorem algebraicIndependent_aeval_ne_zero {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K]
    {σ : Type} {y : σ → K} (hy : AlgebraicIndependent E y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) :
    aeval y p ≠ 0 := by
  have hz : AlgebraicIndependent ℤ y := hy.restrictScalars (algebraMap ℤ E).injective_int
  intro h0
  exact hp (algebraicIndependent_iff_injective_aeval.mp hz (h0.trans (map_zero _).symm))

theorem approximant_is_algebraic {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {σ : Type}
    {y : σ → K} (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : bounded_dependence_with_constant g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_alg_indep_apply, -, hH⟩ := hx
  refine polynomial_relation_implies_algebraic _ y (fun s => IntermediateField.subset_adjoin _ _ (Set.mem_range_self s)) x H hH ?_
  refine algebraicIndependent_aeval_ne_zero hy ?_
  rw [Ne, Polynomial.leadingCoeff_eq_zero]
  exact fun h => h_alg_indep_apply ((optionEquivLeft ℤ σ).injective (h.trans (map_zero _).symm))

theorem dependence_transfer_under_G {G : ℕ → ℕ} (hD : size_bound_class.non_indep_bounded_is_small G) {F : Type} [Field F] [CharZero F] {σ τ : Type}
    [Fintype σ] [Fintype τ] {y : σ → F} (hy : AlgebraicIndependent ℚ y) {v : τ → F}
    {g : ℕ} (hσ : Fintype.card σ ≤ g) (hτ : Fintype.card τ + 1 ≤ g)
    (hvs : ∀ i, bounded_dependence_with_constant g y (v i)) {x : F} (hx : bounded_dependence_with_constant g y x)
    (hxa : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x) : bounded_dependence_with_constant (G g) v x := by
  let B : alg_indep_data_algebraic_independence_bounding := { K := F, τ := σ, y := y, indep := hy }
  have weighted_monomial_function : B.good_tuple_structure_truncated_gauge_approximation g (fun o : Option τ => o.elim x v) := by
    refine ⟨hσ, by simpa [Fintype.card_option] using hτ, ?_⟩
    rintro (_ | i)
    · exact hx
    · exact hvs i
  have not_indep_x : ¬ AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := fun h =>
    (AlgebraicIndependent.option_iff.mp h).2 (IntermediateField.isAlgebraic_adjoin_iff.mp hxa)
  exact hD B g (Option τ) _ weighted_monomial_function not_indep_x

theorem nonzero_poly_nonvanishing_eval {τ : Type} [Fintype τ] {a : MvPolynomial τ ℤ} (ha : a ≠ 0) :
    ∃ c : τ → ℕ, (∀ i, c i ≤ a.totalDegree) ∧ eval (fun i => (c i : ℤ)) a ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply ha
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset a
    (fun _ => (Finset.range (a.totalDegree + 1)).image (fun n : ℕ => (n : ℤ))) (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree a i)
  · choose c hc using fun i => Finset.mem_image.mp (hx i)
    have hxc : x = fun i => (c i : ℤ) := funext fun i => (hc i).2.symm
    rw [hxc]
    exact h c fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc i).1)

theorem polynomial_identity_from_injective_map {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} {K L A : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [CommRing A] [Algebra k A]
    (i : A →ₐ[k] K) (hi : Function.Injective i) (φ : A →ₐ[k] L) {P : ω.pointed_stalk_hom K} {p p' : ω.pointed_stalk_hom L}
    (z z' : Fin (r + 1) → A) (hz : P.compatibility_condition_extension_data_boundedness fun l => i (z l)) (hz' : P.compatibility_condition_extension_data_boundedness fun l => i (z' l))
    (hp : p.compatibility_condition_extension_data_boundedness fun l => φ (z l)) (hp' : p'.compatibility_condition_extension_data_boundedness fun l => φ (z' l)) : p = p' := by
  obtain ⟨u, -, hzu⟩ := hz.kernel_eq_image_pi_smul hz'
  have hrel : ∀ a b, z' a * z b = z' b * z a := by
    intro a b
    apply hi
    have ha := congrFun hzu a
    have hb := congrFun hzu b
    simp only [Pi.smul_apply, smul_eq_mul] at ha hb
    rw [map_mul, map_mul, ha, hb]
    ring
  obtain ⟨b, hb⟩ : ∃ b, φ (z b) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hp.ne_zero_of_equiv (funext h)
  have aeval_scaling_homogeneous_norm_and_integral_dependence : (fun l => φ (z' l)) = (φ (z' b) / φ (z b)) • fun l => φ (z l) := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hb, ← map_mul, ← map_mul, hrel a b]
  have kernel_nonzero : φ (z' b) / φ (z b) ≠ 0 := by
    intro h0
    apply hp'.ne_zero_of_equiv
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence, h0, zero_smul]
  have hp'' := hp.smul kernel_nonzero
  rw [← aeval_scaling_homogeneous_norm_and_integral_dependence] at hp''
  exact hp''.ext hp'

end valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
