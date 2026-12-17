module
public import Proofs.transcendence_setup
public import Proofs.polynomial_size_bounds
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schur_vanishing_and_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace independence_via_derivations

theorem aeval_nonzero_transfer {σ C : Type} [Field C] [CharZero C] {x : σ → C} (hx : AlgebraicIndependent ℚ x)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  refine hP (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [map_zero]
  exact hx (h.trans (map_zero _).symm)

theorem algebraicity_via_derivate_kernels {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0)
    (c : C) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  by_contra hc
  have hi : AlgebraicIndependent F (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  obtain ⟨D, hD1⟩ := derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (E := F) (C := C) (K := C) hi fun _ => (1 : C)
  let D' : Derivation ℚ C C := D.restrictScalars ℚ
  have hE : ∀ e : E, D' (algebraMap E C e) = 0 := fun e =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure (E := ℚ) (K := C) D'
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (algebraMap E C).toRatAlgHom)
  obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := ℚ) (C := E) (K := C) D' hE
  have cons_le_sum_pairs : v = 0 := hD v fun l => by
    rw [boolean_component_weight]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (boolean_component_weight c).trans (hD1 ())
  rw [cons_le_sum_pairs, Derivation.zero_apply] at h1
  exact zero_ne_one h1

theorem singleton_element {τ C : Type} [CommRing C] (u : τ → C) (i : τ) {g : ℕ} (hg : 2 ≤ g) :
    bounded_dependence_with_constant g u (u i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 fun h => Option.some_ne_none i (X_injective h).symm, ?_, by simp⟩
  have hX : ∀ j : Option τ, bounded_height_number_field_structure 1 (X j : MvPolynomial (Option τ) ℤ) := fun j =>
    (bounded_poly_closure_properties_holds (Option τ) (Option τ) 0 0 0 0).2.2.1 j
  have hn : bounded_height_number_field_structure 1 (-X (some i) : MvPolynomial (Option τ) ℤ) :=
    (bounded_poly_closure_properties_holds (Option τ) (Option τ) 1 1 (X (some i)) 0).2.2.2.2.1 (hX _)
  have h2 : bounded_height_number_field_structure (1 + 1) (X none + -X (some i) : MvPolynomial (Option τ) ℤ) :=
    (bounded_poly_closure_properties_holds (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (hX _) hn
  rw [sub_eq_add_neg]
  exact step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (by omega) h2

end independence_via_derivations

open independence_via_derivations

theorem schur_type_polynomial_vanishing {G : ℕ → ℕ} (hG : size_bound_class.entropy_admissibility G) (h_bounded_3 : good_function_structure_probabilistic_independence_bounds G) {E C : Type} [Field E]
    [CharZero E] [Field C] [CharZero C]
    [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C) (hu : AlgebraicIndependent ℚ u)
    {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, bounded_dependence_with_constant g u (y l))
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0) (i : Fin a) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), poly_of_mv_poly_bounded_bounded_model_framework (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom (u i) = 0 := by
  classical
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i).elim0
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) C := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨algebraicity_via_derivate_kernels y hD⟩
  obtain ⟨t, h_bound_72, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Fintype t := ((Set.finite_range y).subset h_bound_72).fintype
  choose e he using fun s : t => h_bound_72 s.2
  have e_injective : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim (u i) Subtype.val
  let EB : alg_indep_data_algebraic_independence_bounding := ⟨C, Fin a, u, hu⟩
  have weighted_monomial_function : EB.good_tuple_structure_truncated_gauge_approximation g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e e_injective
      omega
    · rintro (_ | s)
      · exact singleton_element u i (by omega)
      · change bounded_dependence_with_constant g u (s : C)
        rw [← he s]
        exact hy _
  have not_indep_x : ¬ AlgebraicIndependent ℚ z := by
    rw [ht.1.option_iff_transcendental]
    intro pred_trace
    refine pred_trace ?_
    have := ht.isAlgebraic
    rw [Subtype.range_coe] at this ⊢
    exact Algebra.IsAlgebraic.isAlgebraic (u i)
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := hG.2.2.1 EB g (Option t) z weighted_monomial_function not_indep_x
  have h_g_dominates : G g ≤ G (G g) := by
    refine h_bounded_3.1 ?_
    have h1 := h_bounded_3.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => h_alg_indep_apply ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := step_base_weak_bound.g_tightness_option_equiv h_second_component_16
  have h_y_decomp : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans h_g_dominates), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_12, -⟩ := bounded_poly_closure_properties_holds t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact h_aeval_eq_12 (step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding h_g_dominates (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push_neg at cubic_diophantine_bound_for_helper_fn
      exact hP0 (Polynomial.ext fun k => by rw [cubic_diophantine_bound_for_helper_fn k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h_y_decomp]
    exact aeval_nonzero_transfer ht.1 hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [h_y_decomp.symm]
    rw [hcomp, step_base_weak_bound.eval_optionEquivLeft_aeval]
    exact h_coeff_degree_3

theorem single_element_polynomial_vanishing {C : Type} [Field C] [CharZero C] {τ : Type} {u : τ → C}
    (hu : AlgebraicIndependent ℚ u) {g : ℕ} {c : C} (hc : bounded_dependence_with_constant g u c) :
    ∃ R : Polynomial (MvPolynomial τ ℤ), poly_of_mv_poly_bounded_bounded_model_framework g R ∧ aeval u R.leadingCoeff ≠ 0 ∧
      R.eval₂ (aeval u).toRingHom c = 0 := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := hc
  refine ⟨optionEquivLeft ℤ τ H, step_base_weak_bound.g_tightness_option_equiv h_second_component_16, ?_, ?_⟩
  · refine aeval_nonzero_transfer hu (Polynomial.leadingCoeff_ne_zero.2 fun h => h_alg_indep_apply ?_)
    exact (optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm)
  · rw [AlgHom.toRingHom_eq_coe, step_base_weak_bound.eval_optionEquivLeft_aeval]
    exact h_coeff_degree_3

end valuation_height_bounds_4.derivation_height_main.schur_vanishing_and_height_bounds
