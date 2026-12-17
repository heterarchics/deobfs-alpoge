import Proofs.bounded_existence_chains
import Proofs.bounded_solution_existence
import Proofs.arithmetic_level_transfer
import Proofs.valuation_transfer_automorphism
import Proofs.transcendence_bound_assembly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open matrix_quadratic_form_bounds.number_theoretic_transfer.I (analytic_set_structure family_of_points evaluation_set_is_closed xi_i_in_T_span norm_xi_bound norm_le_total_norm eventually_for_mvpoly rank_preserved_under_injective_rename size eval_mul_X0_identity)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bezout_coprime_data eval_mod_p)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (algebra_extension_step val_map_mul val_map_pow val_phi_finset_prod val_phi_aeval val_phi_zero aeval_in_subfield)
attribute [local irreducible] fast_growing_bounds_algebraic.A
def bounded_derivative_property_definition {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (ζ : ℂ) (m n : ℕ) := fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : function_growth_property ∧ is_admissible_algebraic_number C ζ ∧ bounded_truncation_existence C => h.1 D C ζ h.2.1 m n h.2.2
def bounded_derivative_property_v2 {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (ζ : ℂ) (m n : ℕ) := fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : degree_bound_or_galois ∧ is_admissible_algebraic_number C ζ ∧ bounded_truncation_existence C => h.1 D C ζ h.2.1 m n h.2.2
theorem mv_polynomial_coefficient_bound {σ : Type} (i : σ) {P : Polynomial ℤ} {R : ℕ} (d : P.natDegree ≤ R) (c : ∀ i, |P.coeff i| ≤ R) :
    integer_matrix_properties (P.aeval (X i : MvPolynomial σ ℤ)) (2 * R) (2 ^ (2 * R)) := fun t ρ r h => by
  rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  refine (norm_sum_le_of_le _ (n := fun _ => R * ρ ^ (2 * R)) fun j m => ?_).trans ?_
  · rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast c j) ((pow_le_pow_left₀ (norm_nonneg _) (h i) j).trans
      (pow_le_pow_right₀ r (by have := Finset.mem_range.1 m; omega))) (by positivity) (by positivity)
  · have := @Nat.lt_two_pow_self R
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (R + 1) * R ≤ 2 ^ (2 * R) by rw [two_mul, pow_add]; exact Nat.mul_le_mul this this.le)) (by positivity)
theorem card_units_bool_function_zmod4_bound (n : ℕ) : Nat.card (Bool → sq_matrix n (ZMod 4))ˣ ≤ ((4 ^ n) ^ n) ^ 2 :=
  (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    rw [Nat.card_fun, Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun]; simp)
theorem existence_bounded_solution_under_many_hypotheses {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (chart_data_nonempty : group_action_analytic_solution.domain_topology_conditions) (ub : group_action_analytic_solution.derivation_approximation_framework) (c0 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set) (action_preserves_C : group_action_analytic_solution.field_ring_hom_injective_nonsingular_lift) (c2 : group_action_analytic_solution.connected_component_subgroup) (p1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) (block_embed : algebra_extension_step)
    (re : matrix_quadratic_form_bounds.number_theoretic_transfer.norm_torsion_bound) (lt_def_2 : matrix_quadratic_form_bounds.number_theoretic_transfer.transcendence_basis_auxiliary_polynomial) (op : matrix_quadratic_form_bounds.number_theoretic_transfer.embedding_continuity) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} (cast_vec_int_to_rat : fast_growing_bounds_algebraic.H.main_hypothesis_structure_hypothesis_chains_and_bounded_existence normalized_valuation_ratio_diophantine_approximation_and_valuation C ζ) (m n : ℕ) (bound_iterated : m ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (k_leq_R_bound : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 14 normalized_valuation_ratio_diophantine_approximation_and_valuation, bounded_derivative_property_definition C ζ m n c := by
  classical
  have f_preserves_bound := cast_vec_int_to_rat.mk_derivative_from_leibniz.tower_one_lower_bound
  have epsilon_M := cast_vec_int_to_rat.epsilon_M
  have q0 : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  have prime_power_norm := cast_vec_int_to_rat.mk_derivative_from_leibniz.sz.1
  choose 𝓔 mu_prime_at_base A_succ2_E1 using cast_vec_int_to_rat.eqn
  obtain ⟨P, poly_q, subspace_data_structure, domain_conditions, lie_adjoint_and_bilinear_forms⟩ := cast_vec_int_to_rat.cast_vec_int_to_rat.2.2.1
  obtain ⟨nat_matrix_to_real, rat_matrix_to_real_matrix, R⟩ := fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (re m normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound bound_iterated)
  obtain ⟨c, qc, Eq⟩ := fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (lt_def_2 n m normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound k_leq_R_bound bound_iterated)
  obtain ⟨k, mod_p_ring_hom, hk⟩ : ∃ k ≤ fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ b ≥ k, integer_matrix_properties (P.aeval (.X none : MvPolynomial (Option (Fin (C.r 3))) ℤ)) b (2 ^ b) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, integer_matrix_properties f b (2 ^ b) := ⟨2 * normalized_valuation_ratio_diophantine_approximation_and_valuation, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fun b h => ⟨approximation_growth_bounds.mv_poly_height_bound_mono (mv_polynomial_coefficient_bound _ subspace_data_structure domain_conditions) h, fun c₀ f m => approximation_growth_bounds.mv_poly_height_bound_mono (mu_prime_at_base c₀ f m) (by omega)⟩⟩
  obtain ⟨ch, hc⟩ := chart_data_nonempty D
  obtain ⟨a₀, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → sq_matrix D.n (ZMod 4))ˣ = K
  have h_integral_5 : K ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation := (eK ▸ Nat.card_eq_fintype_card.ge.trans (card_units_bool_function_zmod4_bound D.n)).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * nat_matrix_to_real), by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fun L _ _ _ I T ξ x S X Z ev N dt one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  clear h_integral_5 mod_p_ring_hom qc rat_matrix_to_real_matrix prime_power_norm q0 bound_iterated k_leq_R_bound subspace_data_structure
  have c0_prime_bound := dt.two
  have monomial_to_poly : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + K + (k + 1) * nat_matrix_to_real) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := xi_i_in_T_span dt.mod
  obtain ⟨one_le_y_x, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self c0_prime_bound).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : Fin (C.r 3) → Fin m) f h => R _ L S X _ Z T ξ ev N dt.mod (c0_prime_bound.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds) _ (rank_preserved_under_injective_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ := Eq L T dt.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le c0_prime_bound fun i => ⟨dt.mod.pos, by simpa using dt.mod.hs i,
      norm_le_total_norm dt.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have witt_index_inr_inr_inr_inl : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_mono_bound_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((integer_matrix_properties.X 0).mul pm_identity).mono (witt_index_inr_inr_inr_inl.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := ext_galois_basis block_embed op dt.mod (Q := Q) (fun φ i => field_extension_rational_function_closure φ i _ (by
    simp [val_map_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (P.rootSet_finite ℂ) fun φ => by
      have e : ∀ s : Fin m → ℂ, aeval s (rename (fun o => Option.elim o I.ζ (I.u true))
          (P.aeval (.X none : MvPolynomial _ ℤ))) = P.aeval (s I.ζ) := fun s => by rw [aeval_rename, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
      have := congrArg (val φ) (R _ _ one_le_y_x ((e S).trans (dt.loc.1 ▸ lie_adjoint_and_bilinear_forms)))
      rw [val_phi_aeval φ a1, e, val_phi_zero] at this
      exact Polynomial.mem_rootSet.2 ⟨poly_q, this⟩
  obtain ⟨T₀, t1, A, -, -, t2⟩ := dt.ty.1
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, -⟩ := ub D ch 3 a₀ ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality _ _ _ three_pos (base_three_property_automorphism_valuation_transfer C) T₀ t1 _
    (Finset.subset_insert I.c₀ T₀) _ (Finset.mem_insert_self _ _)
  have n0 : ∀ p ∈ family_of_points T ξ, eval p.1 (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 → ∀ j, ∏ c ∈ T₀, p.2 (I.u j c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j
    obtain ⟨G, -, e⟩ := dt.div
    rw [h1, eval_mul_X0_identity, map_mul, aeval_X, e, val_map_mul φ (a1 _) (aeval_in_subfield _ a1 G)] at h
    have := pow_ne_zero A (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    rw [← val_map_pow φ (a1 _), ← t2 j, val_map_mul φ (a1 _) (prod_mem fun _ _ => a1 _), val_phi_finset_prod φ _ fun _ _ => a1 _] at this
    simpa only [h2] using right_ne_zero_of_mul this
  have om : ∀ y ∈ D.X, C.θ 3 y I.c₀ ≠ 0 → ∀ u, proportional_entries_from (C.θ 3) I.c₀ y = u → ∏ c ∈ T₀, u c ≠ 0 → ∏ c ∈ insert I.c₀ T₀, u c ≠ 0 ∧
      ch.cd y ∈ U.Ω ∧ U.x (ch.cd y) = fun o => o.elim (∏ c ∈ insert I.c₀ T₀, u c)⁻¹ u := by
    rintro y h h0 _ rfl e
    have z : ∀ c ∈ insert I.c₀ T₀, C.θ 3 y c ≠ 0 := (Finset.forall_mem_insert _ _ _).2
      ⟨h0, fun c a => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 e c a)⟩
    refine ⟨Finset.prod_ne_zero_iff.2 fun c a => div_ne_zero (z c a) h0, double_submodule_via_product.ge ⟨(ch.bij.2 y h).1, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (ch.bij.2 y h).2.1]; exact ⟨h, Finset.prod_ne_zero_iff.2 z⟩
    refine (congrFun triple_product_of_t_minus_one_is_zero _).trans ((congrArg _ (ch.bij.2 y h).2.1).trans (funext fun o => o.rec ?_ fun _ => rfl))
    simp only [theta_series_lie_algebra.good_uniformization_hypotheses.dx_ratio_eq_co_ratio, proportional_entries_from, Option.elim, Finset.prod_div_distrib, Finset.prod_const, inv_div]
  have p0 : (matrix_to_complex fun i => val ev (T i), S) ∈ family_of_points T ξ := ⟨ev, rfl, fun i => (dt.mod.eval_linear_map_equals_eval i).symm⟩
  have p1' : eval (matrix_to_complex fun i => val ev (T i)) (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 := fun h => q_bracket_bound (by
    rw [(mul_eq_zero.1 (dt.mod.indep _ (h_mono_bound_4 Z ((monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds)) ((eval_mul_X0_identity _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  let φ : D.tag_of 3 →* sq_matrix D.n (ZMod 4) :=
    ((Int.castRingHom (ZMod 4)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (D.tag_of 3).subtype
  obtain ⟨𝒮, Γ, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary⟩ := main_covering_existence_automorphism_valuation_transfer c0 action_preserves_C c2 b U u1 u4 (φ.compLeft Bool).toHomUnits ev_negation_identity four_arg_typed_product
    (fun s j o => o.elim (∏ c ∈ insert I.c₀ T₀, s (I.u j c))⁻¹ fun c => s (I.u j c)) (fun p hp h j => by
      have analytic : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      obtain ⟨y, h1, h2, h3⟩ := (A_succ2_E1 I.c₀ (fun c => p.2 (I.u j c)) ⟨T₀, t1, n0 p hp.2 h j⟩).1 fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (I.u j) f (y2 _ f hf) (by
          rw [aeval_rename, ← (A_succ2_E1 I.c₀ _ ⟨T₀, t1, n0 _ p0 p1' j⟩).2 ⟨_, (dt.loc.2 j).1, (dt.loc.2 j).2.1,
            (funext (dt.loc.2 j).2.2).symm⟩ f hf, ← dt.loc.1]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [val_phi_aeval φ a1, ← funext h2, val_phi_zero, aeval_rename] at this
        rw [← this, ← dt.loc.1, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)
      have := om y h1 h2 _ h3 (n0 p hp.2 h j)
      exact ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => analytic _).fun_inv this.1) fun c => analytic _,
        _, this.2⟩) (p := (_, fun q => ch.cd (x q.1) q.2, S)) p1' ⟨rfl, p0⟩ fun j => (om _ (dt.loc.2 j).1 (dt.loc.2 j).2.1 _
          (funext (dt.loc.2 j).2.2).symm (n0 _ p0 p1' j)).2
  refine ⟨e_is_idempotent ⟨_, _, _, _, a₀, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, _, ch.op.1, h₁, h₂⟩, ⟨fun j v => ch.pt (v.curry j),
    Pi.evalMonoidHom _, fun j v h => ⟨(ch.bij.1 _ (h j)).1, fun γ => (congrArg ch.pt
    ((product_action_curry γ h j).trans ((group_action_analytic_solution.extend_action_on_domain _ (h j)).trans (pair_relation_preserves_integrality.1 _ _).1))).trans (ch.bij.2 _ (action_preserves_set_analytic_inverse_branch _ (ch.bij.1 _ (h j)).1)).2.1⟩,
    fun j v h => ((ch.B.mulVecLin.toContinuousLinearMap.analyticAt _).comp (analyticAt_curry_bool j v)).congr (((group_action_analytic_solution.main_structure_unitary_approximation_setup.op _).eventually_mem
      h).mono fun w k => (congrArg _ (ch.bij.1 _ (k j)).2.symm).trans (ch.bij.2 _ (ch.bij.1 _ (k j)).1).2.2)⟩, J, 𝒮, Γ,
    ⟨⟨dt.mod.basis, a1⟩, ⟨q_bracket_bound, size p1 (rank_preserved_under_injective_rename (h_mono_bound_4 _ le_rfl) _) (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self c0_prime_bound).le) (monomial_to_poly (Nat.le_add_right _ _))), (p1 _ J _ _ pm_identity).1.trans
        (monomial_to_poly (by omega))⟩, ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, fun w => (integer_null_vector_existence_result w).imp fun _ => And.imp_left fun l => le_trans l (Nat.cast_le.2 ?_), fun γ h j a b => ?_⟩,
      fun p h => ⟨⟨(existence_bound_lie_auxiliary p h).1.1.trans dt.loc.1, fun j => ?_⟩, (existence_bound_lie_auxiliary p h).1.2⟩, pointwise_has_witness⟩, _, g2, rfl,
    funext fun j => (ch.bij.2 _ (dt.loc.2 j).1).2.1, rfl⟩
  · rw [Fintype.card_fin, eK]
    exact (Nat.mul_le_mul_left _ (Nat.lt_pow_self c0_prime_bound).le).trans ((pow_add X m K).ge.trans (monomial_to_poly (by omega)))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (congrFun₂ ((map_sub (Int.castRingHom (ZMod 4)).mapMatrix _ 1).trans
      (sub_eq_zero.2 ((congrFun (congrArg Units.val (g1 h)) j).trans (map_one _).symm))) a b)
  have := (double_submodule_via_product.le ((existence_bound_lie_auxiliary p h).2 j).1).2
  exact ⟨this.1, Finset.prod_ne_zero_iff.1 this.2 _ (Finset.mem_insert_self _ _), fun c =>
    congrFun (((existence_bound_lie_auxiliary p h).2 j).2.symm.trans (congrFun triple_product_of_t_minus_one_is_zero _)) (some c)⟩
end almost_complex_lattice_automorphic.H.E
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (polynomial_growth_bound_gauss_sum_identities norm_le_total_norm eval2_ring_hom_compatibility)
attribute [local irreducible] fast_growing_bounds_algebraic.A
theorem existence_bounded_coefficient_solution {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (p1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) (h3 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (f2 : bilinear_form_shift_operator.zmod_two) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} (cast_vec_int_to_rat : fast_growing_bounds_algebraic.H.main_hypothesis_structure_hypothesis_chains_and_bounded_existence normalized_valuation_ratio_diophantine_approximation_and_valuation C ζ) (m n : ℕ) (bound_iterated : m ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 14 normalized_valuation_ratio_diophantine_approximation_and_valuation, bounded_derivative_property_v2 C ζ m n c := by
  have f_preserves_bound := cast_vec_int_to_rat.mk_derivative_from_leibniz.tower_one_lower_bound
  have epsilon_M := cast_vec_int_to_rat.epsilon_M
  obtain ⟨ce, root_of_unity_map, modular_form_norm_estimates⟩ := cast_vec_int_to_rat.modular_form_norm_estimates
  obtain ⟨c, qc, hC⟩ : ∃ c : ℝ, ⌈|c| * (C.r 3 + 1)⌉₊ ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ fast_growing_bounds_algebraic.H.apply_h_to_D_C C c := by
    obtain ⟨b, q, h⟩ := cast_vec_int_to_rat.weight_div_mul_left
    have : C.r 3 ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_self_add.trans cast_vec_int_to_rat.cast_vec_int_to_rat.2.1
    refine ⟨b, (Nat.ceil_le.2 (show _ ≤ ((b * (C.r 3 + 1) : ℕ) : ℝ) by rw [Nat.abs_cast]; norm_cast)).trans ?_, h⟩
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  obtain ⟨e, qq, he⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.R.exponent_bound_existence_gauss_sum_identities m ce (|c| * (C.r 3 + 1))
  refine ⟨e, by
    rw [qq]
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ monic_weighted_homogeneous_structure hX hY transfer_structure_embedding_tower_proportionality W hW p hp ⟨q, a, q0, q_bracket_bound, ha⟩ => ?_⟩
  clear qq qc root_of_unity_map bound_iterated
  obtain ⟨⟨hz, hr⟩, φ, f1, h_witness_24⟩ := transfer_structure_embedding_tower_proportionality.special_mu_set p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, fin_succ_equiv_apply]
  have boolean_component_weight : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_map_mul φ (natCast_mem _ N) (transfer_structure_embedding_tower_proportionality.bas.2 i), matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_phi_nat_cast, h_witness_24]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h3 _ L T monic_weighted_homogeneous_structure.basis _ (monic_weighted_homogeneous_structure.hs i).1
      have ackermann_bound_by_A := eval2_ring_hom_compatibility φ (monic_weighted_homogeneous_structure.hs i).val_in_ring_of_int (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, boolean_component_weight] at ackermann_bound_by_A
      have := matrix_quadratic_form_bounds.torus_fourier_theta_series.scaled_root_integrality_and_degree_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a_le_t_minus_invR_times_J_with_Q _ _ (one_le_pow₀ one_le_two) (monic_weighted_homogeneous_structure.hs i) k)).1) _ ackermann_bound_by_A
      exact ⟨this.1, this.2.trans (a2 ▸ norm_le_total_norm monic_weighted_homogeneous_structure i)⟩
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := matrix_quadratic_form_bounds.torus_fourier_theta_series.finite_dimensional_field_containing_integral_elements _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast monic_weighted_homogeneous_structure.pos.ne')
  have pair_four_eq_neg_2 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (unit_shift_lemma i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have opaque_X_property_from_group_data : C.monotone_predicate_le k x := ⟨hτ, matrix_right_inverse, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ pair_four_eq_neg_2 _) epsilon_M.2, fun c c₁ => by
    have := div_mem (pair_four_eq_neg_2 (I.u false c)) (pair_four_eq_neg_2 (I.u false c₁))
    rwa [hr c, hr c₁, proportional_entries_from, proportional_entries_from, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.bounded_growth_embeddings k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← proportional_entries_from, ← hr c, mul_assoc]
    refine ⟨unit_shift_lemma _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have e2_matrix_product : ∀ x ∈ integral_closure_with_rationals T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.for_all_F_S _ hx, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.for_all_F_S _ hx]; rfl
    have bound_iterated := (monic_weighted_homogeneous_structure.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [e2_matrix_product _ (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [e2_matrix_product _ (monic_weighted_homogeneous_structure.hs _).val_in_ring_of_int, boolean_component_weight] at bound_iterated
    have k_leq_R_bound : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (bound_iterated.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, shift_two⟩ := he X Y _ W hX hY hW (by simpa using matrix_left_inverse)
  refine ⟨(modular_form_norm_estimates _ k _ opaque_X_property_from_group_data ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨eta_pos, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (base_three_property_automorphism_valuation_transfer C).model.Z_F_family x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (product_norm_inequality_automorphism_valuation_transfer t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (shift_two.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) eta_pos (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((base_three_property_automorphism_valuation_transfer C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)
end almost_complex_lattice_automorphic.H.E
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply holonomic_decomposition constant_function_satisfies_analytic_and_growth)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
attribute [local irreducible] fast_growing_bounds_algebraic.A
set_option maxHeartbeats 800000 in
theorem hypothesis_chain_holds : fast_growing_bounds_algebraic.H.main_to_algebraic_independence := by
  intro chart_data_nonempty ub c0 action_preserves_C connected_component monotone_growth_cond p1 h3 block_embed f2 re lt_def_2 op h_shifted_2 h_intro_var_2 h_intro_132 deg_preserving_emb h_param_11 intro_hypothesis_4 h_intro_var_52 intro_var_2 h_bound_17 h_param_16 h_intro_115 D C ζ normalized_valuation_ratio_diophantine_approximation_and_valuation m n cast_vec_int_to_rat bound_iterated k_leq_R_bound
  classical
  have f_preserves_bound := cast_vec_int_to_rat.mk_derivative_from_leibniz.tower_one_lower_bound
  have epsilon_M := cast_vec_int_to_rat.epsilon_M
  have modular_form_norm_estimates : bounded_truncation_existence C := cast_vec_int_to_rat.modular_form_norm_estimates.imp fun _ h => h.2
  obtain ⟨c1, q_bracket_bound, h_intro_var_42⟩ := existence_bounded_solution_under_many_hypotheses chart_data_nonempty ub c0 action_preserves_C connected_component p1 block_embed re lt_def_2 op cast_vec_int_to_rat m n bound_iterated k_leq_R_bound
  obtain ⟨c2, pm_identity, h_intro_var_15⟩ := existence_bounded_coefficient_solution p1 h3 f2 cast_vec_int_to_rat m n bound_iterated
  obtain ⟨abs_le_one_cases, ev_negation_identity, h_intro_115⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 214) (h_intro_115 D _ c2 (Fin n) (cast_vec_int_to_rat.mk_derivative_from_leibniz.up (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) pm_identity)
  obtain ⟨_, h_shifted_2⟩ := h_shifted_2 D C ζ epsilon_M m n modular_form_norm_estimates
  obtain ⟨_, h_intro_var_2⟩ := h_intro_var_2 D C ζ epsilon_M m n modular_form_norm_estimates
  obtain ⟨_, h_intro_132⟩ := h_intro_132 D C ζ epsilon_M m n modular_form_norm_estimates
  obtain ⟨_, deg_preserving_emb⟩ := deg_preserving_emb D C ζ epsilon_M m n modular_form_norm_estimates
  obtain ⟨_, h_param_11⟩ := h_param_11 D C ζ epsilon_M m n modular_form_norm_estimates
  refine ⟨(c1 + 1) * abs_le_one_cases + 1 + (c1 + 1) + abs_le_one_cases, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, ?_⟩
  clear q_bracket_bound pm_identity ev_negation_identity bound_iterated k_leq_R_bound chart_data_nonempty ub c0 action_preserves_C connected_component p1 h3 block_embed f2 re lt_def_2 op
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD one_point_weighted_sum_probabilistic_independence_bounds block_sign_matrix boolean_component_weight hN
  have span_of_pair := hD.two
  have nat_poly_bound_growth_bound_predicates : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, is_isomorphism_data, 𝒮, Γ, hC, s, hs, s1, rfl, existence_bound_nat_param⟩ := h_intro_var_42 L I T ξ x S X Z ev N hD ((nat_poly_bound_growth_bound_predicates (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds)
  replace hC := main_conclusion_under_bound hC (nat_poly_bound_growth_bound_predicates (Nat.le_add_right c1 1))
  have h_le_self_pow_4 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, affine_transform, M, hP, hG⟩ := h_intro_115 g R (Fin m) (X ^ (c1 + 1) : ℕ) (rename_polynomial_with_factor is_isomorphism_data) 𝒮 Γ (by exact_mod_cast span_of_pair.trans h_le_self_pow_4)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) is_isomorphism_data, by simp [rename_polynomial_with_factor]⟩ hC.block_to_move_alt.1 hC.block_to_move_alt.2.1 hC.block_to_move_alt.2.2.2 hC.block_to_move_alt.2.2.1
    (h_intro_var_15 L I T ξ S X Z ev N _ is_isomorphism_data g R 𝒮 Γ hD.mod span_of_pair h_le_self_pow_4 hC)
  have hL := deg_preserving_emb L I T ξ X _ is_isomorphism_data g R 𝒮 Γ r y k β affine_transform M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) → I.t → nonvanishing_pair_condition I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, root_group_element⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := fin_succ_equiv_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_map_mul ev (root_group_element _) (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ root_group_element Q), hD.mod.eval_linear_map_equals_eval, e, zero_mul]
    exact (hC.block_to_move_alt.1.mem s hs).1 (by simp [int_to_complex_polynomial, rename_polynomial_with_factor, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.eval_linear_map_equals_eval, e, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_phi_zero])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_le_self_pow_4)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rcases hG s hs U N₀ v K κ block_sign_matrix boolean_component_weight hN' with P_holds_for_algebra_map | ⟨sc_reaches_class, h_class_reach, h_weight_3, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := P_holds_for_algebra_map
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨is_isomorphism_data, sc_reaches_class, hC.nd.1, hC.nd.2.2.trans (nat_poly_bound_growth_bound_predicates (by omega)), h_class_reach, (matrix_quadratic_form_bounds.number_theoretic_transfer.exp_bound_polynomial span_of_pair h_weight_3).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp lam_eq homogeneous_valuation_norm_bounds => ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) →
      fraction_ring_embedding K abs_le_one_cases fun γ : Γ => lam R l (gamma_existence_2 l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl l lp lam_eq i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl l lp lam_eq i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.eval_linear_map_equals_eval, a, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_map_sub ev (root_group_element _) (root_group_element _), hD.mod.eval_linear_map_equals_eval, hD.mod.eval_linear_map_equals_eval, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (action_preserves_theta_and _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, scaled_sequence_is_cauchy, forall_D_C_R, hO, witness_exists_2⟩ := intro_var_2 n r y hP.pos hP.ind
  have uH := witness_exists_2.1
  obtain ⟨q₀, hq₀⟩ := monotone_growth_cond _ _ _ _ 𝒮 Γ hC.block_to_move_alt.1 hC.block_to_move_alt.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, span_p_equals_under_integers, hφ, hσ, transcendence_bounded_freeness_2⟩ := h_intro_var_2 L I T ξ _ is_isomorphism_data g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ scaled_sequence_is_cauchy
  obtain ⟨eval2_vanishing_specialized, e1⟩ := hφ s hs
  have eT : (fun j => val eval2_vanishing_specialized (T j)) = fun j => val ev (T j) := funext fun j =>
    (fin_succ_equiv_apply (fun j => val eval2_vanishing_specialized (T j)) j).symm.trans (by rw [← e1.1, s1, fin_succ_equiv_apply])
  haveI := (h_shifted_2 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod span_of_pair ok).2.1
  have matrix_compatibility_under_map : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) (forall_D_C_R.comap G.j) := fun x => by
    have e : G.j (eval_ring_hom_transcendence_valuation_bounds_3 T x) = eval_ring_hom_transcendence_valuation_bounds_3 (fun i => zero_t r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_ring_hom_transcendence_valuation_bounds_3 T) = eval_ring_hom_transcendence_valuation_bounds_3 fun i => zero_t r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_p_equals_under_integers.1 (finSuccEquiv n i)
        rw [fin_succ_equiv_apply] at this
        simpa [eval_ring_hom_transcendence_valuation_bounds_3] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(index_to_variable (Λ := Λ) (m := m) G.j forall_D_C_R).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (zero_t r y u₀, fiber_action_on_point γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.block_to_move_alt.1.u_range_countable _ γ.2 _ ((hP.commutator_x i).2 u₀ uH)
  choose σ σa h_sigma_5 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), fiber_action_on_point (x * a).1 (β i u₀) = fiber_action_on_point x.1 (fiber_action_on_point a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((group_action_analytic_solution.prove_group_action_analyticity g _).2 a.1 (projection_in_X_automorphism_valuation_transfer hC ((hP.commutator_x i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), lift_zmod_equidistribution_approximation (G.K T ξ) (σ i a) = lift_zmod_equidistribution_approximation (G.K T ξ) (σ i' b) →
      lift_zmod_equidistribution_approximation (G.K T ξ) (σ i (x * a)) = lift_zmod_equidistribution_approximation (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [field_iso_eq_iff_index_eq G T ξ (h_sigma_5 _ _) (h_sigma_5 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (U_transformation_for_S_elements hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (U_transformation_for_S_elements hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have h_lift_invariant : ∀ i (a : Γ), ∀ h ∈ H, lift_zmod_equidistribution_approximation (G.K T ξ) (σ i (h * a)) = lift_zmod_equidistribution_approximation (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [field_iso_eq_iff_index_eq G T ξ (h_sigma_5 _ _) (h_sigma_5 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (U_transformation_for_S_elements hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := holonomic_decomposition fun ι : G.K T ξ →ₐ[kernel_sub T] L =>
    ∃ σ : L ≃ₐ[kernel_sub T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = lift_zmod_equidistribution_approximation _ σ
  have hI' : (⋃ i, Set.range fun γ => lift_zmod_equidistribution_approximation (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := transcendence_bounded_freeness_2 s' h1
      obtain rfl : zero_t r y u₀ = w := span_p_equals_under_integers.1.trans (by simpa only [matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.alg_equiv_fixes_T] using up.1.symm)
      obtain ⟨β', bound_iterated, rfl⟩ := hP.bounded_iff_threshold u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' bound_iterated
      exact ⟨i, ⟨γ, hγ⟩, (field_iso_eq_iff_index_eq G T ξ (h_sigma_5 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨solve_linear_system, zmod_two⟩ := intro_hypothesis_4 n L T hb (G.K T ξ) _ I₀ matrix_compatibility_under_map hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_sigma_5 i 1).2.1 I.z
    rw [this]; simpa using x0
  have tendsto_diff : ∀ i, forall_D_C_R.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s := fun i h => by
    have inverse_map_roundtrip := (hL i).1
    obtain ⟨s, -, h2⟩ := h_intro_var_52 _ r y _ inverse_map_roundtrip ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (witness_exists_2.2.2 _ _ _ _ (constant_function_satisfies_analytic_and_growth r y).1 inverse_map_roundtrip (constant_function_satisfies_analytic_and_growth r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have main_conclusion_gauss_sum_identities := fun i (γ : Γ) v' (h : forall_D_C_R.valuation ((β i u₀).2 I.z) < 1) =>
    h_param_11 L I T ξ _ is_isomorphism_data g R 𝒮 Γ r y (β i) (affine_transform i) (M i) γ (κ i) u₀ forall_D_C_R m₀ l Y Λ (gamma_existence_2 l v) v' hC (hP.commutator_x i) witness_exists_2 lp
      (hP.affine_transform i).2.2 (hP.teichm_ller_lift i false) (hκ i (tendsto_diff i h))
  refine ⟨G, eval2_vanishing_specialized, forall_D_C_R.comap G.j, { hD with mod := { hD.mod with
      eval_linear_map_equals_eval := fun i => by rw [← e1.2.1 i, existence_bound_nat_param]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    h_intro_132 L I T ξ _ S X Z ev N _ is_isomorphism_data g R 𝒮 Γ m₀ l Y Λ G hD hC homogeneous_valuation_norm_bounds ok, matrix_compatibility_under_map, fun drop_prefix_x s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := solve_linear_system (lift_zmod_equidistribution_approximation _ s')
    have e : transcendental_witness G T ξ (forall_D_C_R.comap G.j) (lift_zmod_equidistribution_approximation _ s') = transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := comap_valuation_transfer I G T ξ (forall_D_C_R.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := comap_valuation_transfer_with_j G T ξ forall_D_C_R (h_sigma_5 i γ) 1 1
    rw [e] at a
    exact ((main_conclusion_gauss_sum_identities i γ 1 (b.1.1 (a.1.2 h))).1 drop_prefix_x).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := holonomic_decomposition fun ι : G.K T ξ →ₐ[kernel_sub T] L =>
      (transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι).valuation (H_satisfies_conditions G T ξ I.z) < 1 ∧
        matroid_structure_entropy_decomposition_determinant_4 Λ (gamma_existence_2 l v) v' (H_satisfies_conditions G T ξ) (commutation_with G T ξ) (transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι) I.t
    have sat : truncation_cone_approximation (forall_D_C_R.comap G.j) B := fun ι h ι' h2 => by
      have e : transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι = transcendental_witness G T ξ (forall_D_C_R.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := h_param_16 _ k K abs_le_one_cases (fun i => Set.range fun γ => lift_zmod_equidistribution_approximation (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := zmod_two B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : abs_le_one_cases ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (kernel_sub T) (G.K T ξ) := by rw [f]; ring
          _ ≤ abs_le_one_cases * I₀.card * Module.finrank (kernel_sub T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : forall_D_C_R.valuation ((β i u₀).2 I.z) < 1
        · exact h_bound_17 Γ _ (fun γ => lift_zmod_equidistribution_approximation (G.K T ξ) (σ i γ)) (fun γ => lam R l (gamma_existence_2 l v) v' (κ i) (M i) γ I.t) B K abs_le_one_cases H (eqv i i)
            (h_lift_invariant i) (fun a ha => (main_conclusion_gauss_sum_identities i a v' h).2
            ((comap_valuation_transfer_with_j G T ξ forall_D_C_R (h_sigma_5 i a) (gamma_existence_2 l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (tendsto_diff i h))
        · have : ((B : Set _) ∩ Set.range fun γ => lift_zmod_equidistribution_approximation (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((comap_valuation_transfer_with_j G T ξ forall_D_C_R (h_sigma_5 i a) (gamma_existence_2 l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := comap_valuation_transfer I G T ξ (forall_D_C_R.comap G.j) s' (gamma_existence_2 l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end almost_complex_lattice_automorphic.H.E
