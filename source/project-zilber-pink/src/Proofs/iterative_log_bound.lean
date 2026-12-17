import Proofs.log_ratio_bound
import Proofs.bounded_field_degree_2
import Proofs.algebraic_pair_fixed_field
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling dvd_map)
theorem log_bound_via_exponent_constraints (combined_param h_convergence_2 c₀ : ℕ) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds combined_param).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds h_convergence_2).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds c₀))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun d => ∀ (X : ℝ) (r N B : ℕ), 2 ≤ X → ((B + 2 : ℕ) : ℝ) ≤ X → 0 < r → 0 < N → 0 < c₀ →
    Real.log r ≤ X ^ combined_param → N ≤ (B + 2) ^ h_convergence_2 → Le X (Real.log (r * N * c₀ : ℕ)) d :=
  ⟨_, fun X r N B hX hB height_zero_real n0 c0 hr hN => ((Le.add (i := combined_param) ⟨hX, Real.log_natCast_nonneg r, hr⟩
    ((Le.p_is_nonunit (i := 1) ⟨hX, Nat.cast_nonneg _, by rwa [pow_one]⟩ h_convergence_2).q_nonneg hN)).add (Le.c hX c₀)).of_exists_and_bound (Real.log_natCast_nonneg _) (by
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_self (N.cast_nonneg (α := ℝ)), Real.log_le_self (c₀.cast_nonneg (α := ℝ))])⟩
theorem iterative_log_bound (r₀ h_convergence_2 main_classification_result linear_bound_coefficient cS : ℕ) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds r₀).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds h_convergence_2).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds main_classification_result).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds linear_bound_coefficient).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds cS))))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun d => ∀ (Z : ℝ) (p B N m N' : ℕ), Le Z p 1 → Le Z (B + 2 : ℕ) 1 → N ≤ (B + 2) ^ h_convergence_2 →
    m ≤ p ^ linear_bound_coefficient → (N' : ℝ) ≤ (N * p + Real.log (((r₀ * N) ^ (r₀ * N * p) ^ main_classification_result) ^ m : ℕ)) ^ cS → Le Z N' d :=
  ⟨_, fun Z p B N m N' hp hB hN hm h =>
    have n := (hB.p_is_nonunit h_convergence_2).q_nonneg hN
    have a := (Le.c hp.1 r₀).trace_JAJA n
    (((n.mul hp).add (((((a.trace_JAJA hp).p_is_nonunit main_classification_result).trace_JAJA ((hp.p_is_nonunit linear_bound_coefficient).q_nonneg hm)).trace_JAJA a).of_exists_and_bound (Real.log_natCast_nonneg _)
      (by rw [← pow_mul]; exact log_pow_le_mul _ _))).pow cS).of_exists_and_bound N'.cast_nonneg h⟩
theorem complex_iterative_bound (d₀ h_convergence_2 cN countable_polynomial cH discriminant_coeff c_in_o sigma_embedding_s_component c nat_matrix_to_real inverse_jacobian_column : ℕ) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds d₀).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds h_convergence_2).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds cN).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds countable_polynomial).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds cH).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds discriminant_coeff).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds c_in_o).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds sigma_embedding_s_component).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds c).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds nat_matrix_to_real).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds inverse_jacobian_column))))))))))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun d => ∀ (Z : ℝ) (p B N N' b f : ℕ), 1 < p → Le Z p 1 → Le Z (B + 2 : ℕ) 1 →
    N ≤ (B + 2) ^ h_convergence_2 → Le Z N' d₀ → p ^ b ≤ (N' * p) ^ cN → f ≤ p ^ countable_polynomial → ∀ n, n = countable_polynomial * (b + 1) → ∀ N₀,
    N₀ = p ^ (2 * n) * N' * p ^ (2 * n) → Le Z ((discriminant_coeff * countable_polynomial * ((2 * n * p + 2) ^ cH + 1) * p ^ (n + 1)) ^ c_in_o + N₀ +
      (N₀ + 2) ^ sigma_embedding_s_component * p ^ c + ((N₀ + 2) ^ sigma_embedding_s_component + (c + 1) * (f * nat_matrix_to_real)) + (N * p) ^ inverse_jacobian_column : ℕ) d :=
  ⟨_, fun Z p B N N' b f h1 hp hB hN h' hb hf n e N₀ e' =>
    have k := Le.c hp.1
    have sum_of_coefficients : Le Z (p ^ n : ℕ) _ := (((((h'.trace_JAJA hp).p_is_nonunit cN).q_nonneg hb).trace_JAJA hp).p_is_nonunit countable_polynomial).q_nonneg (by rw [e, ← pow_succ, ← pow_mul, mul_comm])
    have p2 : Le Z (p ^ (2 * n) : ℕ) _ := (sum_of_coefficients.p_is_nonunit 2).q_nonneg (by rw [← pow_mul, mul_comm])
    have n0 : Le Z N₀ _ := ((p2.trace_JAJA h').trace_JAJA p2).q_nonneg e'.le
    have d := (n0.le_add_dup (k 2)).p_is_nonunit sigma_embedding_s_component
    ((((((((k discriminant_coeff).trace_JAJA (k countable_polynomial)).trace_JAJA ((((((k 2).trace_JAJA (sum_of_coefficients.q_nonneg (Nat.lt_pow_self h1).le)).trace_JAJA hp).le_add_dup (k 2)).p_is_nonunit cH).le_add_dup (k 1))).trace_JAJA
      ((sum_of_coefficients.trace_JAJA hp).q_nonneg (pow_succ p n).le)).p_is_nonunit c_in_o).le_add_dup n0).le_add_dup (d.trace_JAJA (hp.p_is_nonunit c))).le_add_dup
      (d.le_add_dup ((k (c + 1)).trace_JAJA (((hp.p_is_nonunit countable_polynomial).q_nonneg hf).trace_JAJA (k nat_matrix_to_real))))).le_add_dup ((((hB.p_is_nonunit h_convergence_2).q_nonneg hN).trace_JAJA hp).p_is_nonunit inverse_jacobian_column)⟩
theorem main_conclusion_2_instance : main_conclusion_2 := by
  rintro S ⟨env, rec, root, height_bound_from_derivations_weight_support_and_adic_conditions, grp, red, property_downward, base, rat, main_result_78, positive_definite_preserved_by, tor, pass, main_existence_with_rank, theta, -, den, ord, -, to_function⟩ main_result_from_four_hypotheses hb main_hypotheses_conjunction_holds_q_submodule_and_formal_series drop_prefix_x small
    Z_satisfies_relation opaque_growth_bound_propagation vector_x D ite_choice eventually_bounded_equiv r₀ hr h2
  obtain ⟨g, c1, ζ, integer_matrix_one, env⟩ := env D ite_choice
  obtain ⟨nat_matrix_to_real, ζ', hR, total_scale, rec⟩ := rec D ite_choice
  obtain ⟨c_k_in_T, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, power_p_minus_one_in_closure, four_vector_interleave⟩ := algebraic_pair_fixed_field_existence integer_matrix_one total_scale
  obtain ⟨discriminant_coeff, hY, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions D _ g ite_choice
  obtain ⟨c2, -, grp⟩ := grp D _ g ite_choice
  obtain ⟨abs_le_one_cases, h3, property_downward⟩ := property_downward D _ g ite_choice
  obtain ⟨main_result_step_three, -, base⟩ := base D _ g ite_choice
  obtain ⟨linear_bound_coefficient, -, rat⟩ := rat D _ g ite_choice
  obtain ⟨main_result_final, -, main_result_78⟩ := main_result_78 D _ g ite_choice
  obtain ⟨main_classification_result, -, positive_definite_preserved_by⟩ := positive_definite_preserved_by D _ g ite_choice
  obtain ⟨secondary_classification_result, -, tor⟩ := tor g.toapprox_condition_A
  obtain ⟨countable_polynomial, hP, pass⟩ := pass D _ g ite_choice
  obtain ⟨combined_symplectic_specialization_result, -, main_existence_with_rank⟩ := main_existence_with_rank D _ g ite_choice
  obtain ⟨c_in_o, -, ord⟩ := ord D _ g ite_choice
  obtain ⟨weight_bound_via_dp_holds, -, red⟩ := red D _ g ite_choice
  obtain ⟨parameter_growth_conditions_hold, -, main_hypotheses_conjunction_holds_q_submodule_and_formal_series⟩ := main_hypotheses_conjunction_holds_q_submodule_and_formal_series D _ g ite_choice
  obtain ⟨h_pow_le_22, -, drop_prefix_x⟩ := drop_prefix_x D _ g ite_choice
  obtain ⟨cS, -, small⟩ := small vector_x D _ g ite_choice
  obtain ⟨cN, -, Z_satisfies_relation⟩ := Z_satisfies_relation D _ g ite_choice
  obtain ⟨inverse_jacobian_column, -, opaque_growth_bound_propagation⟩ := opaque_growth_bound_propagation D _ g ite_choice
  obtain ⟨combined_param, main_result_from_four_hypotheses⟩ := main_result_from_four_hypotheses D ite_choice eventually_bounded_equiv g z power_p_minus_one_in_closure
  obtain ⟨cH, hb⟩ := hb D ite_choice eventually_bounded_equiv
  obtain ⟨h_convergence_2, theta⟩ := theta D
  obtain ⟨sigma_embedding_s_component, den⟩ := den D
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = c1 + nat_matrix_to_real + discriminant_coeff + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + secondary_classification_result + countable_polynomial + combined_symplectic_specialization_result + c_in_o + weight_bound_via_dp_holds + parameter_growth_conditions_hold + h_pow_le_22 + cS + cN + inverse_jacobian_column +
    cH + r₀ := ⟨_, rfl⟩
  have := fast_growing_bounds_algebraic.Y.shift_le_x.relation_monotone_zero_level hc0.le
  obtain ⟨d1, bound_iterated⟩ := log_bound_via_exponent_constraints combined_param h_convergence_2 c0.factorial
  obtain ⟨d2, k_leq_R_bound⟩ := iterative_log_bound r₀ h_convergence_2 main_classification_result linear_bound_coefficient cS
  obtain ⟨d3, card_le_two_pow_T⟩ := complex_iterative_bound d2 h_convergence_2 cN countable_polynomial cH discriminant_coeff c_in_o sigma_embedding_s_component (c_k_in_T * (countable_polynomial * nat_matrix_to_real)) nat_matrix_to_real inverse_jacobian_column
  refine ⟨c_k_in_T * (countable_polynomial * nat_matrix_to_real), d1 + combined_param + d3, by positivity, fun y k hη U t B submatrix_2 integrable_fderiv_smul ho gen entrywise_differentiability_quadratic_form_factorization hB => ?_⟩
  intro X
  have hX : ((B + 2 : ℕ) : ℝ) ≤ X := by
    push_cast
    linarith [ho.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]
  have hX2 : 2 ≤ X := le_trans (by exact_mod_cast Nat.le_add_left 2 B) hX
  have opaque_satisfies_relation_at_tau := commutes_with_span gen.1.2.2 fun a h => adjoint_pair_vanishing_symmetry (gen.2.2.1 a h)
  obtain ⟨θ, N, hN, coefficient_true_branch⟩ := theta y gen.1.1 t B hB opaque_satisfies_relation_at_tau
  obtain ⟨r, k₁, product_sum_eval, height_zero_real, conditional_vector_map, left_right_mul, fr, height_data_distance, main_result_from_four_hypotheses⟩ := main_result_from_four_hypotheses y k hη U t B integrable_fderiv_smul ho gen entrywise_differentiability_quadratic_form_factorization hB
  refine ⟨r * N * c0.factorial, k₁, product_sum_eval, Nat.mul_pos (Nat.mul_pos height_zero_real coefficient_true_branch.1.1) c0.factorial_pos,
    (bound_iterated X r N B hX2 hX height_zero_real coefficient_true_branch.1.1 c0.factorial_pos left_right_mul hN).up (by omega), fr.trans (Nat.mul_le_mul_right _ (by omega)),
    fun q a b => ((height_data_distance q a b).mul_right _).mul_right _, fun p v u cp nd derive_transcendence_axioms_from_chain mk cg t_is_divisible_by_p => ?_⟩
  haveI := Fact.mk v.hp.1
  have hc : c0 < p := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left _)
  have h_computable_add : N.Coprime p := (v.hp.1.coprime_iff_not_dvd.2 fun h => nd ((h.mul_left _).mul_right _)).symm
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (four_vector_interleave _ (derive_transcendence_axioms_from_chain z conditional_vector_map)).1
  replace grp := grp p e eg (by omega)
  replace property_downward := (property_downward p e eg (by omega)).2
  replace main_existence_with_rank := main_existence_with_rank p e eg (by omega)
  replace red := red p e eg (by omega)
  replace drop_prefix_x := fun γ => drop_prefix_x p e eg (by omega) r₀ U t y u γ θ N
  have G : lie_subalgebra_carrier_condition e := fun a h => ⟨(property_downward a (grp.2.1 h)).1, ((grp.1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : right_divisibility e (3 * r₀) nat_matrix_to_real c_k_in_T := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (four_vector_interleave _ (derive_transcendence_axioms_from_chain z conditional_vector_map)).2, root p⟩
  obtain ⟨Y, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions p e eg (by omega)
  replace pass := pass p e eg (by omega) _ Y height_bound_from_derivations_weight_support_and_adic_conditions
  obtain ⟨good, main_result_from_four_hypotheses⟩ := main_result_from_four_hypotheses p e eg (fun h => nd ((h.mul_right _).mul_right _)) derive_transcendence_axioms_from_chain
  obtain ⟨E₀, b₀, γ, lie_subalgebra_from_embedding, bs₀⟩ := base p e eg (by omega) y u good mk
  obtain ⟨E, b, Λ, bs, ap⟩ := main_result_from_four_hypotheses _ b₀ γ rfl bs₀
  have hγ := approximation_subgroup_membership_from_level3 (e := e) bs.2.2.2.1
  obtain ⟨-, rat, rational_inner_product_under_cubic_eigenvalue⟩ := rat p e eg (by omega) _ b γ bs
  have at_5 := main_result_78 p e eg (by omega) _ b γ bs
  have cm : ∀ {η j η' j'}, good_tuple_structure_polynomial_representation_and_determinant_solvers _ η j → good_tuple_structure_polynomial_representation_and_determinant_solvers _ η' j' → η * η' = η' * η → j * j' = j' * j := fun a a' h =>
    ((rat _ _ ((rat _ _ a).1 _ _ a').1).1 _ _ ((rat _ _ a').1 _ _ a).1).2.1 h
  have commute_semiconj_map := galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1 (G γ hγ).1 (divisibility_implies_fixed_point_mod_p e.v.hp.1 (by omega) lie_subalgebra_from_embedding (to_function D _ _ y u mk t opaque_satisfies_relation_at_tau))
  have θy : matrix_degree_bounded.transpose_2 θ y = y := fixed_point_eigenvalue_one gen.1.2.2 fun a h => pow_one θ ▸ ((coefficient_true_branch.2.2 1 one_pos).2 a).2 (gen.2.2.1 a h)
  have ring_hom_eval : semiconj_map p θ ∈ transfer_structure_congruence D p := ⟨N, θ, 1, coefficient_true_branch.1, (Matrix.mul_one _).symm, fun M _ _ => ⟨1, one_mem _, equiv_iff_valuation.2 fun q => by
    rw [show int_vec_to_rat (1 : gl_int D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, map_preserves_one_p_adic_valuation_galois_2]; exact integral_zero_diff (norm_nonneg _)⟩⟩
  have r1 : approximable_by_witness (⟨y, 1, E⟩ : triplet_structure e) ⟨y, 1, E⟩ := by
    obtain ⟨_, -, -, -, -, _, _, a, -⟩ := bs.2.1
    exact (red.1 _ a.2.1).1
  have mul_preservation_data : ∀ i : ℕ, approximable_by_witness (⟨y, 1, E⟩ : triplet_structure e) ⟨y, 1 * semiconj_map p θ ^ i, E⟩ := fun i => by
    obtain ⟨-, -, β, -, e1, -⟩ := id coefficient_true_branch.1
    induction i with
    | zero => rwa [pow_zero, Matrix.mul_one]
    | succ i ih => exact (((red.2.1 _ _).2 ih).2.1 ⟨y, _, E * matrix_degree_bounded.le_pow_base_bound β⟩ (.inr ⟨N, h_computable_add, θ, coefficient_true_branch.1, θy.symm, by simp [pow_succ'],
        by rw [Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, e1, one_integral_extension_automorphism, Matrix.mul_one]⟩)).param_matrix E
  obtain ⟨kappa_elem, h_sigma_mem_w⟩ := rational_inner_product_under_cubic_eigenvalue _ (property_downward _ ring_hom_eval).2 (mul_preservation_data abs_le_one_cases)
  obtain ⟨-, -, -, h_aeval, h_m_theta_bound, -, h_scaled_height⟩ := (rat _ _ h_sigma_mem_w).2 (Commute.pow_left commute_semiconj_map.symm abs_le_one_cases)
  rw [← pow_mul] at h_scaled_height
  obtain ⟨η, h_eta_ne_one, choose_property_2, h_eta_4, eta_lt_quarter, h_last_12, eta_eq_tau_inv_pow, i, h_choice_cardinality⟩ := (positive_definite_preserved_by p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk lie_subalgebra_from_embedding submatrix_2
    cg).2 t θ N h_computable_add coefficient_true_branch opaque_satisfies_relation_at_tau t_is_divisible_by_p
  obtain ⟨j, sj⟩ := rational_inner_product_under_cubic_eigenvalue η h_eta_ne_one choose_property_2
  obtain ⟨-, -, -, m, hm, hm', pp⟩ := (rat η j sj).2 h_eta_4
  have ηθ : η ^ m * semiconj_map p θ ^ (abs_le_one_cases * h_aeval) = _ * _ := Commute.pow_pow (galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1 (G η h_eta_ne_one).1 h_last_12) _ _
  have u0 := (rat _ _ pp.1).2 pp.2.1
  have rat_bound := (rat _ _ h_scaled_height.1).2 h_scaled_height.2.1
  classical
  obtain ⟨ϱ, t1, t2, sum_bounded_by_next_growth⟩ := tor p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A eg) (by omega) b {j ^ m, kappa_elem ^ h_aeval} (element_in_G_and_condition bs.2.2.2.2.2).1 at_5.1
    bs.2.2.1 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨u0.1, at_5.2 _ _ pp, u0.2.1, u0.2.2.1, ⟨trivial, cm pp.1 h_scaled_height.1 ηθ⟩, pp.2.2⟩,
        rat_bound.1, at_5.2 _ _ h_scaled_height, rat_bound.2.1, rat_bound.2.2.1, ⟨cm h_scaled_height.1 pp.1 ηθ.symm, trivial⟩, h_scaled_height.2.2⟩)
  have opaque_implication_3 := sum_bounded_by_next_growth _ (Finset.mem_insert_self _ _)
  have implies_four_properties := sum_bounded_by_next_growth _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨B₀, hB₀⟩ := bounded_by_power_of_p (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, embed_to_r_vector⟩ := pass ⊤ _ b γ ϱ B₀ bs (element_in_G_and_condition bs.2.2.2.2.2).2 t1 t2 hB₀
  obtain ⟨c, x, h, a1, a2⟩ := embed_to_r_vector.unit
  have twist_unit := (G.action_preserves_membership (approximation_subgroup_membership_from_level3 embed_to_r_vector.on.1)).1
  obtain ⟨𝔱, δ₀, d₀, mt, i0, c₀, kappa_injective, e0, -, f_i_nonzero, -, ta, main_existence_result_2⟩ := main_existence_with_rank Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (embed_to_r_vector.fix _ _ pp opaque_implication_3) (eta_lt_quarter.pow hm)
  obtain ⟨δ', i', -, e'⟩ := embed_to_r_vector.integral_element_existence_p_adic_valuation_galois_2 R (by omega) mt
  obtain ⟨θ', h_theta_4⟩ := exists_beta_commutation (embed_to_r_vector.fix _ _ h_scaled_height implies_four_properties) twist_unit (ta _ h_scaled_height.1.1 ηθ.symm)
  obtain ⟨tg, -, unit_l_adic_element⟩ := drop_prefix_x γ Z.a 𝔱 Z.y δ' _ hr.out h2 (by omega) gen mk lie_subalgebra_from_embedding cg t_is_divisible_by_p coefficient_true_branch embed_to_r_vector.on.1 mt (ta γ hγ pp.2.1.symm)
    (Nat.mul_pos embed_to_r_vector.frob.1 hR) i' e' ⟨_, θ', Nat.mul_pos h3 h_m_theta_bound, h_theta_4⟩
  have n0 := (eta_eq_tau_inv_pow.pow m).1
  obtain ⟨η₁, j₁, q, N', p1, a₁, n1, s1, g1, sp⟩ := small p e eg (by omega) _ b γ θ N Z.a 𝔱 δ₀ _ (i * m) bs h_computable_add coefficient_true_branch.1 θy commute_semiconj_map.symm tg i0
    f_i_nonzero n0 (cauchy_seq_rat_is_int twist_unit (modular_set_implies_condition embed_to_r_vector.on.1) c₀ (condition_implies_p_adic_valuation_galois_2 kappa_injective) e0 (eta_eq_tau_inv_pow.pow m)) (by
      obtain ⟨l, hl⟩ : ((r₀ * N) ^ i) ^ m ∣ (((r₀ * N) ^ (r₀ * N * p) ^ main_classification_result) ^ m) ^ (i * m) := by
        rw [← pow_mul]
        exact pow_dvd_pow_of_dvd ((dvd_pow_self _ (pow_pos (Nat.mul_pos (Nat.mul_pos hr.out.pos coefficient_true_branch.1.1) e.v.hp.1.pos) _).ne').trans
          (dvd_pow_self _ hm.ne')) _
      have := is_clearable_by_scaling.mul (unit_integral_matrix_power twist_unit (modular_set_implies_condition embed_to_r_vector.on.1) c₀ (condition_implies_p_adic_valuation_galois_2 kappa_injective) e0 (h_choice_cardinality.pow m)) (k := l)
        (Nat.pos_of_mul_pos_left (hl ▸ pow_pos n0 _))
      rwa [mul_comm, ← hl] at this)
  have u1 := (rat _ _ p1.1).2 p1.2.1
  have implies_conjunction_of_properties := (main_existence_result_2 ϱ t1 opaque_implication_3).2 j₁ p1.1.2.1 u1.2.1 (cm p1.1 pp.1 ((tg.2.2 _ p1.1.1).2 _ pp.1.1 a₁ (ta _ pp.1.1 rfl)))
  obtain ⟨h_analytic_decomp, δ₁, d₁, m1, i_two_ge_one, c₁, matrix_right_inverse, e1, e2, -, -, -, w_rank_result⟩ := main_existence_with_rank Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (embed_to_r_vector.fix _ _ p1 implies_conjunction_of_properties) g1
  obtain ⟨wn, bound_3, roundtrip, t8⟩ := main_hypotheses_conjunction_holds_q_submodule_and_formal_series p e eg (by omega) U t Λ _ b γ η₁ j₁ ϱ gen ap bs p1 (unit_l_adic_element _ p1.1.1 a₁).1 (unit_l_adic_element _ p1.1.1 a₁).2 t1 t2 implies_conjunction_of_properties
    (w_rank_result ϱ t1 implies_conjunction_of_properties).1
  obtain ⟨target_witness, B₁, t9, t10, hB₁, hB₂⟩ := Z_satisfies_relation p e eg (by omega) Λ bound_3 j₁ u1.1 Z.E δ₁ Z.y N' roundtrip (t8 _ implies_conjunction_of_properties)
    (w_rank_result bound_3 (top_weakening roundtrip) (t8 _ implies_conjunction_of_properties)).1 (by
      rw [Matrix.rank, LinearMap.range_eq_top.2 (a1.exists_tau_matching_JQ a2.1), finrank_top, Module.finrank_fin_fun]) e2 m1.1.1
    (p_power_coprime_condition matrix_right_inverse (unit_integral_matrix_power twist_unit (modular_set_implies_condition embed_to_r_vector.on.1) c₁ (condition_implies_p_adic_valuation_galois_2 matrix_right_inverse) e1 n1)) (fixed_point_eigenvalue_one m1.1.2.2 i_two_ge_one.2.2)
  have h_lift_indep : semiconj_map p θ ^ (abs_le_one_cases * h_aeval) * η₁ = _ * _ := Commute.pow_left ((tg.2.2 _ p1.1.1).1.2 a₁).2.symm _
  clear w_rank_result e2 e1 matrix_right_inverse c₁ i_two_ge_one m1 unit_l_adic_element tg h_theta_4 e' i' main_existence_result_2 ta f_i_nonzero e0 kappa_injective c₀ i0 mt twist_unit a1 a2 a₁ embed_to_r_vector
  obtain ⟨f, h₁, Q, Z, Δ, embed_to_r_vector⟩ := pass Λ _ b γ target_witness B₁ bs (element_in_G_and_condition wn).2 t9 (t10 _ (t8 _ t2)) hB₂
  obtain ⟨c, x, h, a1, a2⟩ := embed_to_r_vector.unit
  have twist_unit := (G.action_preserves_membership (approximation_subgroup_membership_from_level3 embed_to_r_vector.on.1)).1
  obtain ⟨𝔱, δ₂, d₂, mt, inv_gamma_mul_eq_one, c₂, matrix_left_inverse, e0, -, -, rk, ta, -⟩ := main_existence_with_rank Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (embed_to_r_vector.fix _ _ p1 (t10 _ (t8 _ implies_conjunction_of_properties))) g1
  obtain ⟨θ', h_closure_ops, theta_equiv⟩ := exists_beta_commutation (embed_to_r_vector.fix _ _ h_scaled_height (t10 _ (t8 _ implies_four_properties))) twist_unit (ta _ h_scaled_height.1.1 h_lift_indep)
  obtain ⟨x, hx, w, w', E', kw, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y U t Λ _ b γ target_witness _ f h₁ Q Z Δ _ hY hP height_bound_from_derivations_weight_support_and_adic_conditions gen ap bs wn embed_to_r_vector
    (hb p e.v _ (by omega))
  obtain ⟨α, β, a, b', g_inverse_lipschitz, eventually_property_c_at_top, dα, idempotent_commutes_with_a, bounded_height_and_index_main_implication, choice_cubic_bound, mt', chain_tails_property, δ, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := embed_to_r_vector.opaque_composition_claim R G (by omega) hR bs.2.2.2.1 mt
    (ta γ hγ p1.2.1.symm) mv (countable_polynomial * nat_matrix_to_real)
  have tr : ∀ {z η}, semiconj_map p z * Z.a = Z.a * η → semiconj_map p (β * z * α) * w'⁻¹ = w'⁻¹ * η := fun h => by
    rw [map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2, Matrix.mul_assoc, ← idempotent_commutes_with_a, Matrix.mul_assoc, h, idempotent_commutes_with_a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_preserves_multiplication_p_adic_valuation_galois_2, g_inverse_lipschitz,
      map_preserves_one_p_adic_valuation_galois_2, Matrix.one_mul]
  have nonzero_weight_existence_main_implication_chains_2 : w'⁻¹⁻¹ = w' := inv_eq_right_inv bounded_height_and_index_main_implication
  have tγ := (chain_tails_property γ).1 (ta γ hγ p1.2.1.symm)
  have i0 := inv_gamma_mul_eq_one.map a b' g_inverse_lipschitz eventually_property_c_at_top
  have n0 := is_clearable_by_scaling.integral_mul_p_adic_valuation_galois_2_2 (is_clearable_by_scaling.integral_mul_p_adic_valuation_galois_2_2 (is_clearable_by_scaling.action_preserves_membership dα g_inverse_lipschitz) (unit_integral_matrix_power twist_unit (modular_set_implies_condition embed_to_r_vector.on.1) c₂ (condition_implies_p_adic_valuation_galois_2 matrix_left_inverse) e0 n1)) dα
  have derivation_expansion : D.n ≤ (minpoly ℚ (β * δ₂ * α)).natDegree - 1 + Module.finrank ℚ (𝔱.map β.mulVecLin) := by
    have h4 := minpoly_degree_bound_p_adic_valuation_galois_2 bounded_height_and_index_main_implication (tr e0) q
    have h5 := Submodule.finrank_map_le α.mulVecLin (𝔱.map β.mulVecLin)
    rw [← Submodule.map_comp, ← mulVecLin_mul, eventually_property_c_at_top, mulVecLin_one, Submodule.map_id] at h5
    exact rk.trans (Nat.add_le_add (sp.trans (Nat.sub_le_sub_right h4 1)) h5)
  have bounded_of_succ := fun δ N' i => den _ x _ δ _ N' mt' i0 i n0 derivation_expansion
  have hF := Nat.mul_pos embed_to_r_vector.frob.1 hR
  obtain ⟨tg, trans_basis_subset, -⟩ := drop_prefix_x γ w'⁻¹ _ x (δ ^ (f * nat_matrix_to_real)) (c_k_in_T * (countable_polynomial * nat_matrix_to_real) * (f * nat_matrix_to_real)) hr.out h2 (by omega) gen mk lie_subalgebra_from_embedding cg t_is_divisible_by_p coefficient_true_branch
    ((grp.1 _ (.inr ⟨3, rfl⟩)).2 _ kw).2.1 mt' (fun z h => by rw [nonzero_weight_existence_main_implication_chains_2, ← mulVec_mulVec, tγ z h, mulVec_mulVec, bounded_height_and_index_main_implication, one_mulVec])
    (by positivity) (g2.pow _) (by
      rw [← Matrix.one_mul (semiconj_map p _), ← bounded_height_and_index_main_implication, Matrix.mul_assoc _ w', analytic_zeta_polynomial_dependence_result, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 bounded_height_and_index_main_implication,
        Matrix.mul_one]) ⟨_, _, Nat.mul_pos h3 h_m_theta_bound, h_closure_ops.map a b' g_inverse_lipschitz eventually_property_c_at_top, tr theta_equiv⟩
  rw [nonzero_weight_existence_main_implication_chains_2] at trans_basis_subset
  obtain ⟨⟨s1', iterated_ack_right_bound⟩, s2⟩ := opaque_growth_bound_propagation p e eg (by omega) _ b γ u t θ N w w' _ U x bs mk lie_subalgebra_from_embedding h_computable_add coefficient_true_branch opaque_satisfies_relation_at_tau lw tg hx trans_basis_subset fun M l => (st M l).1.2
  have one_point_weighted_sum_probabilistic_independence_bounds : 2 ≤ X + p := le_add_of_le_of_nonneg hX2 p.cast_nonneg
  have lp : Le (X + p) p 1 := ⟨one_point_weighted_sum_probabilistic_independence_bounds, p.cast_nonneg, by rw [pow_one]; linarith⟩
  have h_lin_indep_8 : Le (X + p) (B + 2 : ℕ) 1 := ⟨one_point_weighted_sum_probabilistic_independence_bounds, Nat.cast_nonneg _, by rw [pow_one]; exact le_add_of_le_of_nonneg hX p.cast_nonneg⟩
  refine ⟨_, _, x, w, _, _, δ, main_result_p_adic_valuation_galois_2_4
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ lie_subalgebra_from_embedding lw (G.action_preserves_membership hγ).1 (fun q => (modular_set_implies_condition bs.2.2.2.1 q).2) bounded_height_and_index_main_implication choice_cubic_bound mt' tγ i0 n0
    (bounded_of_succ _ 1 i0).2.1 ⟨(bounded_of_succ _ 1 i0).1, derivation_expansion⟩ (fun δ N' i => (bounded_of_succ δ N' i).2.2) g2 eta2_over_eta3_cubed hF analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ ?_⟩) ?_ ?_ ?_, ?_,
    (card_le_two_pow_T _ p B N N' B₁ f e.v.hp.1.one_lt lp h_lin_indep_8 hN (k_leq_R_bound _ p B N m N' lp h_lin_indep_8 hN hm' s1) hB₁ embed_to_r_vector.frob.2.1 _ rfl _ rfl).up (by omega),
    ⟨s1', fun N g a b c d f => (iterated_ack_right_bound N g a b c d f).trans (Nat.cast_le.2 (Nat.le_add_left _ _))⟩, s2⟩
  iterate 4 omega
  rw [mul_comm c_k_in_T]
  exact ((mul_dvd_mul_right embed_to_r_vector.frob.2.2.1 nat_matrix_to_real).trans (binomial_coefficient_divisibility hR)).trans ((dvd_mul_right _ _).trans (binomial_coefficient_divisibility hT))
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
