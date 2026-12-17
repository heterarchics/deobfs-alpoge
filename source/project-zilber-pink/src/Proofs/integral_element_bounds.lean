import Proofs.derivations_approximation_bounds
import Proofs.derivative_height_bounds_2
import Proofs.analytic_poly_lift
import Proofs.nullstellensatz_rational_function
import Proofs.zero_locus_transfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.integral_element_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H Matrix MvPolynomial
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties Indep)
open geometric_nullstellensatz_condition (good_tuple_structure_polynomial_representation_and_determinant_solvers AuxiliaryDataStructure det_delta_matrix)
attribute [local irreducible] A

theorem analytic_function_constant_on_lifts (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) (p1 : matrix_quadratic_form_bounds.F.poly_q) (s1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) (cancellation_mod_three : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.gaussian_sum_period_domain) (sec : def_covering_existence) (submonoid_element_is_nonsingular : rational_function_representation_zariski_closure_and_analytic_foundations) (ib : integral_dependence_bounded_ratio) (shifted_finsupp_construction : main_theorem_implication_independence_tower) :
    main_implication_chain_independence_tower := by
  intro neg_j_times_tau hn eq sp fin_n_vector combine_tori ad_orthogonality monomial_inverse_map s κ _ η I R b n pre ι _ J k _ y n' hI ⟨c₀, hc₀⟩ ⟨h, Ξ, m, i, e, C, le, g_at_base, H, H0⟩ hy ind hk
  classical
  obtain ⟨δ, S⟩ := geometric_nullstellensatz_condition.auxiliary_data_exists η I pre.1
  have norm_at_infty := (infl_s_le_iterate pre.1).trans n
  obtain ⟨E, hE⟩ : ∃ E, E = 3 ^ i * e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * E * s + s + 1 := ⟨_, rfl⟩
  have nm := rational_num_bound b le norm_at_infty hE ht
  have B : ∀ j, growth_param_conditions (A j R) := fun j => delta_pow_lower_bound b (bound_A_monotone j R)
  have twisted_section : ∀ i j k, i + j ≤ k → A i (A j R) ≤ A k R := fun i j k h => (tower_additivity i j R).trans_le (ackermann_level_ordering h R)
  obtain ⟨supported_by_K_only, fr⟩ := monomial_inverse_map ℂ κ s (A 1 R) δ η I (B 1) (n.trans (bound_A_monotone 1 R)) S (pre.mono (bound_A_monotone 1 R)).2 (t * i + 1) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = AuxiliaryDataStructure δ (Set.range η ∪ Set.range η⁻¹) (t * i + 1) := ⟨_, rfl⟩
  rw [← hL, ← tower_law_A] at supported_by_K_only fr
  have : Fintype L := (hL ▸ S.iterate_set_finite _).fintype
  replace supported_by_K_only : ∀ j, 2 ≤ j → Fintype.card L ≤ A j R := fun j l => (Nat.card_eq_fintype_card.ge.trans supported_by_K_only).trans (ackermann_level_ordering l R)
  let π : κ → L := fun c => ⟨η c, hL.ge (geometric_nullstellensatz_condition.mono (Nat.zero_le _) (.inl ⟨c, rfl⟩))⟩
  let ξ : L → ℂ := fun a => RingHom.id ℂ a
  choose fa fb f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi using fun q : L => fr q q.2
  have graph_subalgebra : main_hypothesis_bundle_derivation_property_equivalence (A 8 R) ξ (π ∘ I) := ⟨pre.1, fun q => (eq s κ η I _ (B 3) (n.trans (bound_A_monotone _ _)) (pre.mono (bound_A_monotone _ _)) q
    (rank_le_dim (K.single_generator_satisfies_condition (B 2) (n.trans (bound_A_monotone _ _)) (preserved_under_complex_map (f1 q)) (preserved_under_complex_map (f2 q)) ((eval_mvpolynomial_in_subalgebra _ _).trans_ne (l_fixes_vector_c q))
      (by rw [eval_mvpolynomial_in_subalgebra, eval_mvpolynomial_in_subalgebra]; exact bracket_mul_vec_commute_phi q)) (twisted_section 1 2 3 le_rfl))).mono (twisted_section _ 3 8 (by omega))⟩
  obtain ⟨g, f, g1, nz, imaginary_part_pairing⟩ := geometric_nullstellensatz_condition.auxiliary_analytic_bound (RingHom.id ℂ) π (I := I) (η := η) sec S hL.ge (fun c => .inl ⟨c, rfl⟩) graph_subalgebra.ext_galois_basis rfl g_at_base H H0
  rw [← hE] at imaginary_part_pairing
  have u0 : (π (J c₀)).1 = 1 := hc₀
  obtain ⟨a₀, a0, b₀, index_three, to_onnf_abbrev, hz⟩ := geometric_nullstellensatz_condition.auxiliary_approximation_bound_polynomial_representation_and_determinant_solvers (RingHom.id ℂ) p1 submonoid_element_is_nonsingular ib S hL.ge (fun c => π (J c)) u0 (by positivity) g1 nz imaginary_part_pairing
  have pr := (p1 L algebraic_closure_Q_in_C ξ).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have not_dvd_eight := ackermann_level_ordering (show 1 ≤ 8 by omega) R
  have field_descent_valuation_3 := ackermann_level_ordering (show 8 ≤ 10 by omega) R
  obtain ⟨a₁, b₁, d1, d2, bound_iterated, e1⟩ := fin_n_vector s L ξ _ _ (B 8) (supported_by_K_only 8 (by omega)) graph_subalgebra a₀ b₀ (|C| ^ t) index_three fun y hy u => (to_onnf_abbrev y hy u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (by positivity))
  let G : Set L × L × L × L → MvPolynomial L ℂ := fun u => X u.2.1 ^ t * X u.2.2.1 ^ E * X u.2.2.2 ^ (m * t + E)
  obtain ⟨a₂, b₂, p2, two_pow_le_ack_three, shift_two, hQ⟩ := combine_tori s L ξ _ _ (B 10) (supported_by_K_only 10 (by omega)) (graph_subalgebra.mono field_descent_valuation_3) {u // ∃ Q, lifting_data_pade_approximation_main ξ (a₁ * G u) b₁ u.1 Q} a₁ b₁
    (fun u => G u.1) (fun u => u.1.1) ((restrict_upper (B 9) (supported_by_K_only 9 (by omega))).trans (twisted_section 1 9 10 le_rfl)) (d1.trans (twisted_section _ 8 10 (by omega)))
    (d2.trans (twisted_section _ 8 10 (by omega))) (fun c => (pr.mem_or_mem c).elim (fun c => (pr.mem_or_mem (by
      have := add_mem e1 (Ideal.mul_mem_right b₀ _ c)
      rwa [sub_add_cancel] at this)).elim a0 bound_iterated) bound_iterated) fun u => ⟨monomial_integral_element_bounds (B 10) s1 _ _ _ (by omega), u.2⟩
  have h_sixty_pow_bound := twisted_section 40 10 60 (by omega)
  replace p2 := mv_poly_pred_monotone p2 h_sixty_pow_bound
  replace two_pow_le_ack_three := mv_poly_pred_monotone two_pow_le_ack_three h_sixty_pow_bound
  have nat_literal_bound : ∀ {P : MvPolynomial L ℂ}, analytic_path_structure (A 60 R) P → eval ξ P = 0 → P ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C ξ := fun p u =>
    Ideal.subset_span ⟨fun m => algebraic_in_algebraic_closure (p.2 m), u⟩
  choose Q q_bracket_bound pm_identity ev_negation_identity using graph_subalgebra.2
  have iterated_covering_nonvanishing : ∀ j ≤ 63, Indep ((fun j => (y j : ℂ)) ∘ I) (A 7 (A j R)) := fun j l => independence_equiv_under_embedding.1 (indep_antitone ind (twisted_section 7 j 70 (by omega)))
  obtain ⟨y', -, e', u1⟩ := (pre.mono (bound_A_monotone 2 R)).ext eq (B 2) (n.trans (bound_A_monotone _ _)) (P := fun q : L => map (algebraMap ℤ ℂ) (fb q))
    (fun q => ⟨preserved_under_complex_map (f2 q), (eval_mvpolynomial_in_subalgebra _ _).trans_ne (l_fixes_vector_c q)⟩) sp (supported_by_K_only 2 le_rfl) id rfl hy (iterated_covering_nonvanishing 2 (by omega))
  obtain rfl : y' = fun j => (y j : ℂ) := e'
  have h_matrix_data_trans := (four_R_le_A1R (B 59)).trans (twisted_section 1 59 60 le_rfl)
  have matrix_section_data := (four_R_le_A1R (B 65)).trans (twisted_section 1 65 66 le_rfl)
  obtain ⟨x, hx, ex, coordinate_condition_implies_unit_variable⟩ := (graph_subalgebra.mono (ackermann_level_ordering (show 8 ≤ 60 by omega) R)).ext eq (B 60) (supported_by_K_only 60 (by omega))
    (P := fun o : Option (Option L) => o.elim a₂ fun o => o.elim b₂ fun q =>
      map (algebraMap ℤ ℂ) (rename (fun o : Option _ => o.elim q (π ∘ I)) (pderiv none (Q q))))
    (Option.rec ⟨p2, fun u => shift_two (Ideal.mul_mem_right _ _ (nat_literal_bound p2 u))⟩ (Option.rec ⟨two_pow_le_ack_three, fun u => shift_two (Ideal.mul_mem_left _ _ (nat_literal_bound two_pow_le_ack_three u))⟩
      fun q => ⟨mv_poly_pred_monotone (pderiv_rename_2 (B 8) s1 cancellation_mod_three (q_bracket_bound q) _ _) (twisted_section 1 8 60 (by omega)), ((eval_mvpolynomial_in_subalgebra _ _).trans (option_eval_split ξ q _)).trans_ne (ev_negation_identity q)⟩)) sp
    (by have := supported_by_K_only 59 (by omega); have := K.P.iterate_R_ge_two (B 59) (k := 2); rw [Fintype.card_option, Fintype.card_option]; omega)
    π rfl hy (iterated_covering_nonvanishing 60 (by omega))
  have bounded_eigenvector_unit_properties : ∀ q, x q ∈ k := fun q => by
    have := vanishing_on_algebraic_independent_set hx (X q * rename π (fb q) - rename π (fa q)) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]; exact sub_eq_zero.2 (bracket_mul_vec_commute_phi q))
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, ex, sub_eq_zero] at this
    rw [eq_div_of_mul_eq ((eval_mvpolynomial_in_subalgebra _ _).symm.trans_ne (u1 q)) this, ← conditional_vector_map, ← conditional_vector_map]
    exact div_mem (Subtype.prop _) (Subtype.prop _)
  obtain ⟨Y, rfl⟩ : ∃ Y : L → k, x = fun q => (Y q : ℂ) := ⟨fun q => ⟨_, bounded_eigenvector_unit_properties q⟩, rfl⟩
  obtain rfl : y = Y ∘ π := funext fun c => Subtype.ext (congrFun ex c).symm
  obtain ⟨z, hz'⟩ : ∃ z : k, (z : ℂ) = eval (fun q => (Y q : ℂ)) a₂ / eval (fun q => (Y q : ℂ)) b₂ :=
    ⟨⟨_, div_mem (eval_mem (fun i _ => hk _ (p2.2 i)) bounded_eigenvector_unit_properties) (eval_mem (fun i _ => hk _ (two_pow_le_ack_three.2 i)) bounded_eigenvector_unit_properties)⟩, rfl⟩
  refine (top h0 (shifted_finsupp_construction neg_j_times_tau hn) (I := π ∘ I) (a := m * t + E) (m := A 1 (A 60 R)) S hL.ge (fun c => π (J c)) u0 hx
    (fun a => (hI a).imp fun c => congrArg π) (fun q => ⟨int_poly_pred_monotone (q_bracket_bound q) (ackermann_level_ordering (show 8 ≤ 66 by omega) R), pm_identity q, fun c => coordinate_condition_implies_unit_variable (some (some q))
      ((eval_mvpolynomial_in_subalgebra _ _).trans ((conditional_vector_map Y _).symm.trans (congrArg Subtype.val ((option_eval_split Y q _).trans c))))⟩)
    (mul_ne_zero (Nat.cast_ne_zero.2 (A 60 R).factorial_ne_zero) (show z ≠ 0 from fun c => div_ne_zero (coordinate_condition_implies_unit_variable none) (coordinate_condition_implies_unit_variable (some none))
      (hz'.symm.trans (congrArg Subtype.val c)))) ht (B 66) (by
        have := supported_by_K_only 65 (by omega); have := twisted_section 1 60 65 (by omega); have := bound_A_monotone 65 R; have := ackermann_level_ordering (show 1 ≤ 65 by omega) R; omega)
    (indep_antitone ind (twisted_section 4 66 70 le_rfl)) fun v τ t0 boolean_component_weight x' x₁ c p q o hp hq => ?_).trans_eq (by rw [tower_additivity])
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := hQ ⟨(_, π (J c), p, q), (hz _ x' x₁ c p q o hp hq).imp fun _ => transpose_2 pr index_three (by
    convert Ideal.mul_mem_right (G (∅, π (J c), p, q)) _ e1 using 1
    simp only [G]; ring)⟩
  have := w_of_EE_identity.2 _ hx (show eval _ b₂ ≠ 0 from coordinate_condition_implies_unit_variable (some none))
  simp only [G, map_mul, map_pow, eval_X] at this
  rw [mul_div_right_comm, ← hz'] at this
  rw [mul_assoc]
  refine ad_orthogonality k {q | v (Y q) ≤ 1} _ W v τ (fun q => Y q.1) _ (B 60) ((Fintype.card_subtype_le _).trans (supported_by_K_only 60 (by omega))) hk w_of_EE_identity.1 (w_of_WEx_identity.trans h_sixty_pow_bound)
    (fun i => mv_poly_pred_monotone (W_cubed_zero i) h_sixty_pow_bound) t0 boolean_component_weight (fun q => q.2) ?_
  push_cast
  exact this
theorem main_result_reduced_hypotheses_integral_element_bounds (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) (p1 : matrix_quadratic_form_bounds.F.poly_q) (s1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) (cancellation_mod_three : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.gaussian_sum_period_domain) : main_implication_chain_independence_tower :=
  analytic_function_constant_on_lifts h0 p1 s1 cancellation_mod_three almost_complex_lattice_automorphic.Z.A.main_result almost_complex_lattice_automorphic.Z.A.rational_function_representation_main almost_complex_lattice_automorphic.Z.A.transfer_integral_dependence_bounded_ratio derivative_height_bounds.neighborhood_property_conclusion
end fast_growing_bounds_algebraic.Z.integral_element_bounds
