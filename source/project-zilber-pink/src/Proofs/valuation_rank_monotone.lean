import Proofs.lattice_relation_unique
import Proofs.ackermann_growth_bound_2
import Proofs.lie_subalgebra_fiber_membership
import Proofs.lie_module_cardinality
import Proofs.lie_algebra_filtration_rank

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open automorphic_transfer_framework almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.augmented_filter_structure matrix_quadratic_form_bounds.F automorphic_transfer_framework.diophantine_approximation_structure_automorphic_transfer_framework MvPolynomial Module Matrix
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open fast_growing_bounds_algebraic (growth_param_conditions vanishing_ideal_cone_geometry bounded_integral_element_bounded_integrality iterate_99)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem extend_valuation_with_bounded_degree (x : full_theorem_hypotheses) (M_of : transfer_structure_congruence.step_2_commutator_property) {D : data_bundle_almost_complex_lattice_automorphic} {c N' : ℕ} (hN : ∀ (U V : nat_le_mul_class D.n) y, D.compatible_tau_lie U y → D.compatible_tau_lie V y → D.compatible_tau_lie (U ⊔ V) y →
    (∃ n ≤ c, D.valuation_divisibility_property_bounded_integer_matrix_constructions U n) → (∃ n ≤ c, D.valuation_divisibility_property_bounded_integer_matrix_constructions V n) → ∃ n ≤ N', D.valuation_divisibility_property_bounded_integer_matrix_constructions (U ⊔ V) n) {U : nat_le_mul_class D.n} {y y' t} (h : D.compatible_tau_lie U y)
    (s : D.shifted_set U y ⊆ D.shifted_set (D.minimal_sub_object y) y) (w : y' ∈ D.shifted_set U y) (p : transfer_structure_congruence.root_data_structure D U t y') (bounded_of_succ : ∃ n ≤ c, D.valuation_divisibility_property_bounded_integer_matrix_constructions U n) (submatrix_2 : H.choice_admissibility D y' c) :
    ∃ V, D.compatible_tau_lie V y ∧ D.shifted_set V y ⊆ D.shifted_set (D.minimal_sub_object y) y ∧ D.product_height U y < D.product_height V y ∧ ∃ n ≤ N', D.valuation_divisibility_property_bounded_integer_matrix_constructions V n := by
  obtain ⟨V, m, v0, v1, v2, v3, bound_g_by_beta_J⟩ := submatrix_2
  have h' := maximizer_neighborhood_membership h w
  have nm := strong_implies_weak_condition (projection_satisfies_relation h.1)
  have am := ((x.lie_algebra_decomp D _ y).1 (projection_satisfies_relation h.1)).1 y' (s w)
  have vec_mul_matrix_col_expansion : V ≤ D.minimal_sub_object y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.compatible_tau_lie (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, bound_iterated, b', k_leq_R_bound, rfl⟩ := Submodule.mem_sup.1 hb
      rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b bound_iterated) (neg_mem (ad_stability_of_subspace h' b' (v2 k_leq_R_bound) a a1))))
        (add_mem (Submodule.mem_sup_left (ad_stability_of_subspace h' a' (v2 a2) b bound_iterated)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' k_leq_R_bound)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [coe_add_2, mulVec_add, real_span_sup]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.compatible_tau_lie (U ⊔ V) y := maximizer_neighborhood_membership k ⟨h.1, real_span_mono.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', neighborhood_subset_under_tangent_order x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k bounded_of_succ ⟨m, by exact_mod_cast bound_g_by_beta_J, v3⟩⟩
  · obtain ⟨a, a1, b, bound_iterated, rfl⟩ := Submodule.mem_sup.1 (real_span_sup.le hz.1)
    rw [← neg_mem_iff, ← ad_y_squared_neg_one h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (projection_inequality_from_dimension_bound h nm (dimension_bound_for_intersection x h nm s) ⟨ad_real_span_closure h.2.2 _ (ad_real_span_closure h.2.2 a a1), _, rfl⟩)
      (ad_real_span_closure nm.2.2 _ (ad_real_span_closure nm.2.2 b (real_span_mono.2 vec_mul_matrix_col_expansion bound_iterated)))
  · have e := ((x.galois_gl_finite_fiber_3 D U y' h').2.1 _ k (partial_coroot_sum_monotone_in_lattice le_sup_left)).2 (((maximizer_dominates k' w.1).trans le).trans (maximizer_dominates h' h.1))
    have coprime_integer_valuation_unit := ((x.field_descent_valuation_3 D V y').2 v1).2.2 U y' h' ((partial_coroot_sum_monotone_in_lattice le_sup_right).trans e.ge)
    have complex_analytic_bound := mem_iff_ad_zero.1 ((((M_of D).2 y' w.1).1 _).2 (p.2 _ p.1 (ad_self_zero _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := ad_real_span_closure (W := ⊥) (fun a ha => p.2 a (coprime_integer_valuation_unit ha) (complex_analytic_bound a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← ad_y_squared_neg_one w.1 hz.2, this, mulVec_zero]; exact zero_mem _
theorem monotone_in_rank_bound {D : data_bundle_almost_complex_lattice_automorphic} {R R' : ℕ} (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem integrality_monotone {g : ℕ} {B : augmented_filter_structure g} {R R' : ℕ} (h : basis_good_condition B R) (l : R ≤ R') : basis_good_condition B R' :=
  ⟨monotone_in_rank_bound h.1 l, monotone_in_rank_bound h.2.1 l, monotone_in_rank_bound h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem monotone_in_matrix_rank_bound {g M : ℕ} {a : separating_model_data g M} {R R' : ℕ} (h : size_bound_condition_good_triples_height a R) (l : R ≤ R') : size_bound_condition_good_triples_height a R' := ⟨good_triples_height.P.differential_operator_bound_monotone h.1 l, integrality_monotone h.2 l⟩
theorem state_sequence_satisfies_at_complex_exponential {n : ℕ} (h : 0 < n) : vanishing_ideal_cone_geometry n (matrix_quadratic_form_bounds.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, matrix_quadratic_form_bounds.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem monotone_in_independence_bound (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) {S : diophantine_approximation_structure_automorphic_transfer_framework} {R c c' : ℕ} (h : degree_bound_or_galois S R c) (l : c ≤ c') (m : ∀ p, S.Id c p → S.Id c' p) : degree_bound_or_galois S R c' :=
  fun μ hμ 𝒢 g a d H t p hp a1 a2 excluded_index => (h μ hμ 𝒢 g a d H t p hp a1 a2 excluded_index).imp (fun ⟨k, n, y, one_le_y_x, y2, h_zero_set_cover⟩ => ⟨k, n, y, one_le_y_x, y2,
    h_zero_set_cover.trans (pow_le_pow_right₀ (by linarith [(good_triples_height.P.bounded_pred_decompose h0 a1).2.2, Nat.cast_nonneg (α := ℝ) d]) l)⟩)
      fun ⟨σ, q, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ⟨σ, q, bound_iterated, k_leq_R_bound, m q card_le_two_pow_T⟩

structure extended_configuration_data {g M : ℕ} (b : separating_model_data g M) {E' E₂ : data_bundle_almost_complex_lattice_automorphic} {e' : Fin b.B.transfer_structure_transfer_structure_and_integral_closure.n ⊕ Fin b.B.E.n ≃ Fin E'.n} (h : transfer_structure_congruence.is_product_embedding e')
    (e₂ : Fin b.B.E.n ⊕ Fin E'.n ≃ Fin E₂.n) (R : ℕ) where
  l : b.B.L b.r
  (n c : ℕ)
  (𝔮 h_lie_subalgebra : matrix_quadratic_form_bounds.Lie (g + b.r))
  theta_series_sub : theta_series_lie_algebra.Sub b.r
  h_cell_lifting : theta_series_lie_algebra.cell_lifting_data g b.r M theta_series_sub
  t : vec_2 b.B.E.n ℤ
  x : b.B.P b.r
  le : R ≤ c
  nilpotent_vector_in_span : good_triples_height.parameter_size_constraints_complexity_degree_bounds h_cell_lifting c
  sc : Sc h e₂ l 𝔮 h_lie_subalgebra theta_series_sub t c
  h_mu_property : hypothesis_structure_nonzero_weights b.𝔲 n l x
  q : theta_series_lie_algebra.good_sequence_properties 𝔮 x.1
abbrev extended_configuration_data.fintype_index {g M : ℕ} {b : separating_model_data g M} {E' E₂ : data_bundle_almost_complex_lattice_automorphic} {e'} (h : transfer_structure_congruence.is_product_embedding (E := E') e') {e₂ : _ ≃ Fin E₂.n} {R : ℕ} (j : extended_configuration_data b h e₂ R) : separating_model_data g M :=
  ⟨b.r, j.theta_series_sub, j.h_cell_lifting, b.B.up h⟩

set_option maxHeartbeats 800000 in
theorem main_result_nine (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (y₀ : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (existence_of_commuting_projection : group_action_analytic_chart_data.algebraic_structure_statement) (from_a : submodule_correspondence_property) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (basis_product : extension_compatibility_property) (sg : finite_set_linear_traversal) (algebraicity_transfer : bounded_entry_prop)
    (monomial_to_poly : diophantine_height_bound.property_existence_and_separation 9) (rel : diophantine_height_bound.product_zariski_membership 9) (w_is_grade_zero : diophantine_height_bound.countable_cover_property 9) (al : diophantine_height_bound.property_dimension_bound 9) (am : theta_series_lie_algebra.spectral_and_dimension_conditions 9) (compatible_structure_from_base : ∀ g M, good_triples_height.OpSubgroupStructure 9 g M → 3 ∣ M) : master_property_conjunction := by
  rintro complement_mul_mu Φ S one_point_to_k ⟨pd, mk, sequence_property_under_conditions_submodule_join_and_sequence, property_holds_lattice_existence_and_adjoint_action_bounds_4, property_holds_subspace_bilinear_forms_and_iterate_bounds, standard_submodule_bound_lie_algebra_height_and_submodule_3, fac, arithmetic_condition_from_level_orbit_closure_and_subspace_codimension⟩ g M lv b fb R₀ h_witness_15
  have to_onnf_abbrev := one_point_to_k.to_onnf_abbrev.tofast_growing_structure
  have matrix_conjugate := y₀.conj
  have h3 := compatible_structure_from_base g M lv
  have M0 := lv.1
  have lF := fun x => (F_strictly_exceeds_identity to_onnf_abbrev x).le
  obtain ⟨E', e', h, norm_estimate_quadratic_remainder⟩ := pd _ _ R₀ h_witness_15.2.2.1 h_witness_15.2.2.2.1
  obtain ⟨E₂, e₂, h₂, h_weight_indep⟩ := pd _ _ _ (monotone_in_rank_bound h_witness_15.2.2.2.1 (lF _)) norm_estimate_quadratic_remainder
  obtain ⟨R, hR⟩ : ∃ R, R = Φ (Φ R₀) := ⟨_, rfl⟩
  rw [← hR] at h_weight_indep
  replace norm_estimate_quadratic_remainder := monotone_in_rank_bound norm_estimate_quadratic_remainder ((lF _).trans hR.ge)
  have amf_construction := monotone_in_matrix_rank_bound h_witness_15 (((lF _).trans (lF _)).trans hR.ge)
  obtain ⟨tower_one_lower_bound, transfer_relation_at_N⟩ := good_triples_height.P.bound_implies_positive_and_le lv amf_construction.1.1
  replace mk := mk g M (lv.mono (by norm_num) le_rfl) b fb R amf_construction
  replace am := am g M lv
  choose f hf using fac g M lv
  have fj : ∀ j : extended_configuration_data b h e₂ R, size_bound_condition_good_triples_height (j.fintype_index h) j.c := fun j => ⟨j.nilpotent_vector_in_span, integrality_monotone (B := b.B.up h) ⟨amf_construction.2.2.2.1, amf_construction.2.2.1, norm_estimate_quadratic_remainder, amf_construction.2.2.2.2⟩ j.le⟩
  choose s2 respects_quadratic_scaling cancellation_mod_three existence_bound_nat_param using fun j : extended_configuration_data b h e₂ R =>
    lattice_relation_uniqueness a x₀ from_a trace_nonneg_from_posdef l1 basis_product sg algebraicity_transfer monomial_to_poly rel w_is_grade_zero al lv h3 h₂ fb (f (j.fintype_index h)) j.h_mu_property.1 j.q j.h_mu_property.2.1 j.sc
  replace monomial_to_poly := monomial_to_poly g M lv
  replace al := al g M lv
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : separating_model_data g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_orbit_dim_eq : ∀ (b : separating_model_data g M) (φ : pair_nb_condition S b), ∀ x ∈ b.B.X b.r, φ.closure_transfer_across_spans.sd x + finrank ℚ b.𝔲 = product_height (combined_lie_algebra b.𝔲 x) x := fun b _ x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : separating_model_data g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ jet_universe_contains_special_set M {p}, x ∈ b.B.X b.r ∧ product_height (combined_lie_algebra b.𝔲 x) x = product_height (combined_lie_algebra b.𝔲 p) p ∧
      theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra b.𝔲 x.1) x.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.shifted_value x) = b.B.E.sd (b.B.shifted_value p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.structure_idempotent_commutation c p → b.structure_idempotent_commutation c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := theta_series_lie_algebra.bounded_element_satisfies_condition a.l u
    have d := set_antitone_in_M x₀.lv _ h3 v
    have t := (membership_transfer_between_jets (𝔲 := b.𝔲) a x₀ trace_nonneg_from_posdef i d).1 p hp
    exact ⟨t.1, (transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 b.𝒟.symm i d hp).2.2, ((theta_series_lie_algebra.approx_trace_zero a.G a.l i (theta_series_lie_algebra.subalgebra_action_compatibility a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      sd_decreases_under_group_action x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (valuation_preserved_under_group_action a b.𝒟.symm i) (valuation_invariant_under_group_action_automorphic_transfer_framework x₀ existence_of_commuting_projection d)⟩
  have matrix_map_subtype : ∀ (b : separating_model_data g M) (σ : ℂ ≃+* ℂ) p p₁, σ (matrix_quadratic_form_bounds.ex (1 / (2 * M ^ 2))) = matrix_quadratic_form_bounds.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      filtered_module_data (b.B.X b.r) (b.θ S) σ p p₁ → theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra b.𝔲 p₁.1) p₁.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ integer_matrix_one total_scale ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := matrix_kronecker_sigma (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [slice_by_index, map_mul] at h; exact h) (b.𝒟.spectrum_ncard h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ integer_matrix_one).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := theta_series_lie_algebra.cell_lifting_data.degree_plus_finrank_identity_for_torus a.l (D := b.𝒟) (am _ _ _) h1.1
    have g_inverse_lipschitz := theta_series_lie_algebra.cell_lifting_data.degree_plus_finrank_identity_for_torus a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, c0_prime_bound⟩ := (S.C b.B.D).ex M σ M0 h3 total_scale
    obtain ⟨y, w, m1, double_poly_map⟩ := x1 _ h1.2
    obtain ⟨-, one_le_y_x, s, s0, y2⟩ := c0_prime_bound _ _ _ m1 double_poly_map
    obtain ⟨s', h_coefficient_update, h_zero_set_cover⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y one_le_y_x _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero h_coefficient_update (inv_ne_zero s0), by
      rw [y2, h_zero_set_cover, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨g_inverse_lipschitz.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, sd_decreases_under_group_action x₀ (((x₀.lv _ M).1 δ).1 d).1 one_le_y_x, (matrix_conjugate S _ σ _ _ _ m1).1]⟩
  let G := fun (j : extended_configuration_data b h e₂ R) (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ jet_universe_contains_special_set M {p}, ∃ x' ∈ jet_universe_contains_special_set (B := b.B.up h) M {p'}, theta_series_lie_algebra.good_sequence_properties j.𝔮 x.1 ∧ bounded_by_s_class j.l j.h_lie_subalgebra j.t x x' ∧ hypothesis_structure_nonzero_weights b.𝔲 j.n j.l x
  have analytic_fe_from_scaled_composite : ∀ c n l, R ≤ c → spectral_gap_data l c → ∀ p ∈ b.B.X b.r, ∀ x ∈ jet_universe_contains_special_set M {p}, hypothesis_structure_nonzero_weights b.𝔲 n l x → ∃ j p', j.n = n ∧ j.c = Φ c ∧ G j p p' := by
    rintro c n l lc sz p hp x u ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩
    obtain ⟨𝔟, 𝔮, h_lie_subalgebra, theta_series_sub, h_cell_lifting, t, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := property_holds_subspace_bilinear_forms_and_iterate_bounds g M (lv.mono (by norm_num) le_rfl) b fb c (monotone_in_matrix_rank_bound amf_construction lc) E' E₂ e' h e₂ h₂
      (monotone_in_rank_bound norm_estimate_quadratic_remainder lc) (monotone_in_rank_bound h_weight_indep lc) l x g1 g2 sz
    have nb : theta_series_lie_algebra.compatible_tau_lie 𝔟 x.1 := (((a.l.orbit_stabilizer_axioms_2 g b.r).2.2 _ q_bracket_bound.1).2.2.2.1 𝔟 fun A h => q_bracket_bound.2.1 A (field_extension_rational_function_closure.sl.le.1 h)).2 ((q_bracket_bound.point_stabilizer_le_submodule a.l).trans field_extension_rational_function_closure.sl.le.2.1)
    have h_mu_property : hypothesis_structure_nonzero_weights b.𝔲 n (𝔟, l.2) x := ⟨⟨nb, g1.2⟩, pm_identity, ev_negation_identity.le.trans eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, by
      rw [← integer_null_vector_existence_result, le_antisymm ((theta_series_lie_algebra.weight_meet_inequality a.l g1.1 nb ev_negation_identity.ge).trans (theta_series_lie_algebra.lie_ideal_monotone inf_le_right _))
        ((theta_series_lie_algebra.weight_meet_inequality a.l nb g1.1 ev_negation_identity.le).trans (theta_series_lie_algebra.lie_ideal_monotone inf_le_right _))]⟩
    let j : extended_configuration_data b h e₂ R := ⟨_, n, _, 𝔮, h_lie_subalgebra, theta_series_sub, h_cell_lifting, t, x, lc.trans (lF c), four_arg_typed_product, field_extension_rational_function_closure, h_mu_property, q_bracket_bound⟩
    obtain ⟨x', w⟩ := (s2 j x h_mu_property.1 q_bracket_bound).2
    exact ⟨j, x', rfl, rfl, hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', element_in_closure rfl, q_bracket_bound, w, h_mu_property⟩
  have g_at_base : ∀ p ∈ b.B.X b.r, hypothesis_structure_nonzero_weights b.𝔲 (finrank ℚ b.𝔲) (theta_series_lie_algebra.pair_well_formed g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_meet_eq_double_dim n.2
    have z : finrank ℝ ↥(real_span_lie (⊥ : nat_le_mul_class b.B.E.n) ⊓ b.B.E.pp (b.B.shifted_value p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrank_real_span_eq_rational.trans (finrank_bot _ _)).le
    have m := (((a.l.orbit_stabilizer_axioms_2 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, theta_series_lie_algebra.lie_ideal_kernel_subset le_sup_right _, partial_coroot_sum_monotone_in_lattice bot_le, by dsimp only at e ⊢; omega⟩
  have cl : ∀ j p p' q q', (respects_quadratic_scaling j).R p p' → q ∈ b.B.X b.r → q' ∈ (b.B.up h).X b.r → valid_params_probabilistic_independence_bounds (b.θ S p) (b.θ S q) →
      valid_params_probabilistic_independence_bounds ((j.fintype_index h).θ S p') ((j.fintype_index h).θ S q') → (respects_quadratic_scaling j).R q q' := by
    rintro j p p' q q' r m m' ⟨s, s0, e⟩ ⟨s', h_coefficient_update, e'⟩
    obtain ⟨𝓡, -, r2⟩ := (respects_quadratic_scaling j).cl
    refine (r2 q m q' m' 1 1 one_ne_zero one_ne_zero).1 fun P u => ?_
    rw [one_smul, one_smul]
    exact (congrArg₂ (fun v v' => eval (Sum.elim v v') P) e e').trans
      ((r2 p ((respects_quadratic_scaling j).mem _ _ r).1 p' ((respects_quadratic_scaling j).mem _ _ r).2.1 s s' s0 h_coefficient_update).2 r P u)
  have proj_omega_action : ∀ (b : separating_model_data g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ jet_universe_contains_special_set M {p}, valid_params_probabilistic_independence_bounds (b.θ S p) (b.θ S x) := fun b p hp x u =>
    ((monomial_to_poly b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1).2 p hp x (inv b p hp x u).1).2 (orbit_map_monotone (Set.singleton_subset_iff.2
      (((l1 g b.r b.B).2 _ p).2 ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1).1) u)
  have ptr : ∀ {κ : Type} {x y z : κ → ℂ}, valid_params_probabilistic_independence_bounds x y → valid_params_probabilistic_independence_bounds x z → valid_params_probabilistic_independence_bounds y z := by
    rintro κ x _ _ ⟨s, s0, rfl⟩ ⟨s', h_coefficient_update, rfl⟩
    exact ⟨s' * s⁻¹, mul_ne_zero h_coefficient_update (inv_ne_zero s0), by rw [mul_smul, inv_smul_smul₀ s0]⟩
  have fin_n_vector : ∀ j, auxiliary_structure_analytic_functions_and_graded_rings (respects_quadratic_scaling j) (Φ j.c) := fun j => by
    obtain ⟨𝔥, G₂, t1, t2, sum_bounded_by_next_growth, iterated_power_tower_bounded_height_finiteness⟩ := j.sc.two
    have := standard_submodule_bound_lie_algebra_height_and_submodule_3 g M lv b fb j.c (monotone_in_matrix_rank_bound amf_construction j.le) _ j.h_cell_lifting (b.B.up h) E₂ e₂ 𝔥 G₂ (fj j) h₂ (monotone_in_rank_bound h_weight_indep j.le) t1 t2
      fun Y u => let ⟨T, T', e, _⟩ := (sum_bounded_by_next_growth Y).1 u; ⟨T, T', e⟩
    refine fun w v w' v' e ⟨p, p', r, c1, c2⟩ => ?_
    obtain ⟨hp, hp', x, u, x', u', q⟩ := (existence_bound_nat_param j p p').1 r
    obtain ⟨z, z', k, d⟩ := this w v w' v' e ⟨x, x', (iterated_power_tower_bounded_height_finiteness x x').2 q, ptr (proj_omega_action b p hp x u) c1, ptr (proj_omega_action (j.fintype_index h) p' hp' x' u') c2⟩
    have k' := (iterated_power_tower_bounded_height_finiteness z z').1 k
    exact ⟨z, z', (existence_bound_nat_param j z z').2 ⟨((L _ z).2 k'.2.1).2.1 ((L _ z).2 k'.2.1).1, ⟨k'.2.2.1.1, k'.2.2.2.2.1.1⟩, z, element_in_closure rfl, z', element_in_closure rfl, k'⟩, d⟩
  have it : ∀ {x y}, x ≤ Φ (Φ (Φ (Φ (Φ y)))) → x ≤ iterate_99 Φ y := fun u => u.trans (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 5) (n := 99) to_onnf_abbrev (by norm_num) _)
  refine ⟨extended_configuration_data b h e₂ R, fun j => (f (j.fintype_index h)).closure_transfer_across_spans, respects_quadratic_scaling, G, extended_configuration_data.n, fun j => Φ j.c, fun p hp => ?_, fun j => ⟨?_, hf _ _ (fj j), fin_n_vector j,
    fun R' l => monotone_in_independence_bound a.h0 (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension g M (lv.mono (by norm_num) le_rfl) _ _ R' (monotone_in_matrix_rank_bound (fj j) ((lF _).trans l)))
      (it ((((lF _).trans (lF _)).trans (lF _)).trans (lF _))) fun p => ?_, ?_, ?_, fun c zc => ?_⟩⟩
  · obtain ⟨j, p', -, e, k⟩ := analytic_fe_from_scaled_composite R _ (theta_series_lie_algebra.pair_well_formed g b.𝔲, ⊥) le_rfl ⟨theta_series_lie_algebra.lie_algebra_polynomial_separation.graded_submodule_rank_transfer a.l g amf_construction.1.2.2.2, 1, le_trans (by norm_num) tower_one_lower_bound, one_pos,
      fun _ => ⟨0, funext fun _ => Int.cast_zero, fun x u => by rw [show x = 0 from u, mulVec_zero, dotProduct_zero]⟩⟩ p hp p (element_in_closure rfl) (g_at_base p hp)
    exact ⟨j, p', it ((congrArg Φ (e.trans (congrArg Φ hR))).le.trans (lF _)), k⟩
  · refine j.h_mu_property.2.2.2.2.ge.trans ((add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _))).trans
      (it (le_trans (b := approximation_growth_bounds.E 1 R) ?_ ((iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) to_onnf_abbrev tower_one_lower_bound le_rfl).trans ((congrArg Φ hR).le.trans ((lF _).trans (lF _)))))))
    rw [finrank_matrix, finrank_self, mul_one, finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    exact approximation_growth_bounds.le_one_of_le_enum tower_one_lower_bound (approximation_growth_bounds.Le.mono (j := 2) (approximation_growth_bounds.Le.add (approximation_growth_bounds.Le.mul (approximation_growth_bounds.Le.le_of_le_R amf_construction.1.1.2) (approximation_growth_bounds.Le.le_of_le_R amf_construction.1.1.2)) (approximation_growth_bounds.Le.le_of_le_R amf_construction.2.2.2.1.2.1.1)))
  · have l' := it (y := R') ((((lF (Φ R')).trans (lF _)).trans (lF _)).trans (lF _))
    exact Or.imp (fun ⟨𝔫, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ => ⟨𝔫, a1, a2, a3, theta_series_lie_algebra.counting_function_monotone_in_k a_le_t_minus_invR_times_J_with_Q l'⟩)
      fun ⟨U, Y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ⟨U, Y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A.trans (Nat.cast_le.2 l')⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, -⟩
    refine ⟨(existence_bound_nat_param j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩, ?_⟩
    obtain ⟨y0_in_domain_X, one_le_y_x, -⟩ := inv b p hp x u
    exact (by omega : ∀ s' la s u u₁ m m' m₁ m₁' k o o' : ℕ, m = m' → m₁ = m₁' → s' + u₁ = m₁' → s + u = m' → m₁ + k = m + u₁ → o ≤ k →
      o = o' → la + u = o' → s' + la ≤ s) _ _ _ _ _ _ _ _ _ _ _ _ one_le_y_x (inv (j.fintype_index h) p' hp' x' v).2.1 (h_orbit_dim_eq (j.fintype_index h) _ p' hp') (h_orbit_dim_eq b fb p hp)
      (basis_product g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).1
      ((((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x y0_in_domain_X)).1).2.2.2.1 fun z q => ⟨eta2_over_eta3_cubed q.1, analytic_zeta_polynomial_dependence_result q.2⟩) (s2 j x g1 q).1 (cancellation_mod_three j)
  · rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, q, w, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ c1 c2
    have canonical_lift_to_function := le_refl (Φ j.c)
    have iota_pow_eight : σ (matrix_quadratic_form_bounds.ex (1 / (2 * M ^ 2))) = matrix_quadratic_form_bounds.ex (1 / (2 * M ^ 2)) := by
      have := hσ _ (integral_element_ring_monotone (state_sequence_satisfies_at_complex_exponential (n := 2 * M ^ 2) (by positivity)) (((approximation_growth_bounds.le_one_of_le_enum tower_one_lower_bound (approximation_growth_bounds.Le.mono (j := 3) (approximation_growth_bounds.Le.mul approximation_growth_bounds.Le.rational_num_bound
        (approximation_growth_bounds.Le.pow (approximation_growth_bounds.Le.le_of_le_R transfer_relation_at_N) approximation_growth_bounds.Le.rational_num_bound)))).trans (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) to_onnf_abbrev tower_one_lower_bound le_rfl)).trans (to_onnf_abbrev.mono j.le)))
      exact_mod_cast this
    have h_value_pres := hσ _ (integral_element_ring_monotone (one_point_to_k.nm.nm _ M R amf_construction.2.1 ⟨M0, h3, transfer_relation_at_N⟩).ζ (to_onnf_abbrev.mono j.le))
    have value_preservation := hσ _ (integral_element_ring_monotone (one_point_to_k.nm.nm _ M R amf_construction.2.2.2.1 ⟨M0, h3, transfer_relation_at_N⟩).ζ (to_onnf_abbrev.mono j.le))
    obtain ⟨-, -, y, u', y', v', q', w'⟩ := (existence_bound_nat_param j p₁ p₁').1 (by
      obtain ⟨T, T', r, d1, d2⟩ := fin_n_vector j () (b.θ S p, (j.fintype_index h).θ S p') () (σ ∘ b.θ S p, σ ∘ (j.fintype_index h).θ S p') (fun P Q u1 double_submodule_via_product => by
        have ev : ∀ P, fast_growing_bounds_algebraic.analytic_path_structure (Φ j.c) P → fast_growing_bounds_algebraic.ev (K := ℂ) (σ ∘ b.θ S p, σ ∘ (j.fintype_index h).θ S p') P = σ (fast_growing_bounds_algebraic.ev (b.θ S p, (j.fintype_index h).θ S p') P) :=
          fun P u => by
            rw [fast_growing_bounds_algebraic.ev, fast_growing_bounds_algebraic.ev, eval_eq, eval_eq, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_mul, hσ _ (u.2 m), map_prod]
            exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [map_pow]; rcases i with i | i <;> rfl)
        exact σ.apply_eq_iff_eq.symm.trans (Eq.congr (ev P u1) (ev Q double_submodule_via_product)).symm) ⟨p, p', (existence_bound_nat_param j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩,
          ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩
      have zeta_norm_bounds : ∀ {κ : Type} (x : κ → ℂ), valid_params_probabilistic_independence_bounds x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      exact cl j T T' _ _ r c1.2.1 c2.2.1 (ptr (ptr d1 (zeta_norm_bounds _)) c1.2.2) (ptr (ptr d2 (zeta_norm_bounds _)) c2.2.2))
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', q', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨index_three, -, bound_iterated, k_leq_R_bound, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra j.theta_series_sub x'.1) x'.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra j.theta_series_sub p'.1) p'.1, -, a_le_t_minus_invR_times_J_with_Q : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv (j.fintype_index h) p' hp' x' v
    obtain ⟨-, -, card_le_two_pow_T : theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra j.theta_series_sub y'.1) y'.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra j.theta_series_sub p₁'.1) p₁'.1, -, block_matrix_assembly : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv (j.fintype_index h) p₁' c2.2.1 y' v'
    have d1 := (matrix_map_subtype b σ _ _ iota_pow_eight h_value_pres c1).1
    obtain ⟨d2 : theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra j.theta_series_sub p₁'.1) p₁'.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra j.theta_series_sub p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      matrix_map_subtype (j.fintype_index h) σ _ _ iota_pow_eight value_preservation c2
    obtain ⟨m, hm⟩ := mk σ (fun z u => hσ z (integral_element_ring_monotone u ((to_onnf_abbrev.mono j.le).trans canonical_lift_to_function))) _ _ c1
    have D4_vec_mul_injective := (matrix_conjugate S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q w.2.1 w.2.2.1
    obtain ⟨g_inverse_lipschitz, eventually_property_c_at_top, -⟩ := a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q' w'.2.1 w'.2.2.1
    have bounded_height_and_index_main_implication := q.rank_formula_two_times_dim a.l q'
    have nonzero_weight_existence_main_implication_chains_2 := w.2.2.1.rank_formula_two_times_dim a.l w'.2.2.1
    have h_weight_2 : _ ≤ theta_series_lie_algebra.product_height (_ ⊓ theta_series_lie_algebra.combined_lie_algebra b.𝔲 x.1) x.1 := theta_series_lie_algebra.weight_meet_inequality a.l g1.1 ((ad b x a0).1.top_divides_y0 a.l) eta2_over_eta3_cubed
    have f1 := (basis_product g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).2.1
    have f2 := (basis_product g b.r b.B _ _ h _ _ _ b.𝔲 _ _ y y' j.sc.sl g2 q' w').2.1
    have l_fixes_vector_c := dimension_bound_for_intersection x₀ g1.2 (strong_implies_weak_condition (projection_satisfies_relation g1.2.1)) analytic_zeta_polynomial_dependence_result
    have bracket_mul_vec_commute_phi := maximizer_dominates g1.2 w'.1.2.1
    have bracket_c_a_zero := maximizer_dominates w'.1.2 g1.2.1
    exact ⟨((a.l.orbit_topology g b.r _ _ w'.1.1).2.2.2.1 (theta_series_lie_algebra.combined_lie_algebra b.𝔲 y.1) ((ad b y index_three).1.top_divides_y0 a.l)).2.2.2.1.2 (by omega),
      graded_hopp_exists_for_large_factorial x₀ w'.1.2 (strong_implies_weak_condition (projection_satisfies_relation w'.1.2.1)) (by omega), by omega⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ id
    have b_jacobi_identity : j.c ≤ c := (lF _).trans zc
    have right_divisibility := j.le.trans b_jacobi_identity
    obtain ⟨n1, shift_two⟩ := j.sc.sz
    obtain ⟨n, l, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ : ∃ n l, j.n < n ∧ hypothesis_structure_nonzero_weights b.𝔲 n l x ∧ spectral_gap_data l (Φ c) := by
      rcases (inv (j.fintype_index h) p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure⟩ := sequence_property_under_conditions_submodule_join_and_sequence g b.r c (tower_one_lower_bound.trans right_divisibility) (amf_construction.1.1.2.trans right_divisibility) _ _ _ _ _ _ _ b.𝒟.symm j.h_cell_lifting.symm j.sc.sl g2 q g1.1
          w.2.1 w.2.2.1 eta2_over_eta3_cubed (theta_series_lie_algebra.counting_function_monotone_in_k n1 b_jacobi_identity) i
        exact ⟨_, (𝔪, j.l.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, double_poly_map, ad_J_is_idempotent_cubed, analytic_zeta_polynomial_dependence_result, rfl⟩, transfer_integral_closure, shift_two.imp fun _ q => ⟨(q.1.trans b_jacobi_identity).trans (lF _), q.2⟩⟩
      · obtain ⟨V, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := extend_valuation_with_bounded_degree x₀ y₀.M_of (property_holds_lattice_existence_and_adjoint_action_bounds_4 _ c (monotone_in_rank_bound amf_construction.2.2.2.1 right_divisibility)) g1.2 analytic_zeta_polynomial_dependence_result w.2.2.2.1 w.2.2.2.2
          (shift_two.imp fun _ q => ⟨q.1.trans b_jacobi_identity, q.2⟩) i
        exact ⟨_, (j.l.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, eta2_over_eta3_cubed, double_poly_map, rfl⟩, theta_series_lie_algebra.counting_function_monotone_in_k n1 (b_jacobi_identity.trans (lF _)), galois_division_valuation⟩
    obtain ⟨j', p'', e1, e2, k⟩ := analytic_fe_from_scaled_composite _ n l (right_divisibility.trans (lF c)) unit_shift_lemma p hp x u matrix_left_inverse
    exact ⟨j', p'', matrix_right_inverse.trans_eq e1.symm, it ((congrArg Φ e2).le.trans ((lF _).trans (lF _))), k⟩
end diophantine_approximation_bounds_7
