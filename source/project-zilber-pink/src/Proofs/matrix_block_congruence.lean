import Proofs.matrix_approximation_density
import Proofs.block_diag_reindex_2
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.G
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series (base_scale_factor L separable_element symplectic_family_condition projective_three_points general_block_matrix ad_cubed_eq_ad operator_trace_invariance block_matrix_type cast_vec_int_to_rat construct_H_from_e map_ofReal_formula lifting_with_ring_hom three_way_index_sum_type zmod_matrix_equiv_iff congruence_iff_mod_reduction lattice_polarization_property equiv_iff_symplectic_conj theta_function_properties_trace_identities_and_valuation_bounds shift_le_out matrix_offdiag_left matrix_offdiag_right wittrig_evaluation_condition_instance)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : triplet_structure (g + r)} {u : ℕ → matrix_over (g + r) ℤ}
variable {B : Submodule ℚ (is_product_function g r ℚ)} {L₀ 𝔲 : Sub r}

theorem evaluation_commutes_with_morphism_matrix_block_congruence (c : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ) :
    cancellation_mod_three (le_pow_base_bound (submodule_of_sub c a v S)) = torus_fourier_theta_series.lie_adjugation_intertwining (J (Fin g) ℤ) c (le_pow_base_bound a) (le_pow_base_bound v) (le_pow_base_bound S) := by
  have : cancellation_mod_three (submodule_of_sub c a v S) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) := by rw [submodule_of_sub, fromBlocks_2, bottom_right_submatrix_reindex_inverse]
  refine (congrArg le_pow_base_bound this).trans ?_
  rw [torus_fourier_theta_series.lie_adjugation_intertwining, ← map_q_J_eq_int_J]
  ext (i | i | i) (j | j | j) <;> simp [le_pow_base_bound, mul_apply, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]
theorem pointwise_convergence_implies_convergence {X : ℕ → matrix_over (g + r) ℂ} (h : shift_le_out fun K => cancellation_mod_three (X K)) : shift_le_out X := by
  have := h.submatrix_2 (fun i _ => (g_inverse_lipschitz g r).symm i) fun _ j => (g_inverse_lipschitz g r).symm j
  simp only [cancellation_mod_three, submatrix_apply, Equiv.apply_symm_apply] at this; exact this
theorem convergence_of_composed_sequence (c : ℚ) {a : ℕ → matrix_over g ℚ} {v : ℕ → is_product_function g r ℚ} {S : ℕ → neighborhood_structure r ℚ} (h1 : shift_le_out fun K => le_pow_base_bound (a K))
    (h2 : shift_le_out fun K => le_pow_base_bound (v K)) (h3 : shift_le_out fun K => le_pow_base_bound (S K)) : shift_le_out fun K => le_pow_base_bound (submodule_of_sub c (a K) (v K) (S K)) := by
  have := (torus_fourier_theta_series.bounded_affine_transformation h1 h2 (h2.T.mul (torus_fourier_theta_series.inverse_integer_matrix_bounded fun _ => J (Fin g) ℤ)).neg_2 h3).add
    (map_q_matrix_real_entries (fromBlocks 0 0 0 (fromBlocks ((-c - 1) • 1) 0 0 ((c - 1) • 1))))
  refine pointwise_convergence_implies_convergence ((congrArg shift_le_out (funext fun K => ?_)).mpr this)
  rw [evaluation_commutes_with_morphism_matrix_block_congruence, torus_fourier_theta_series.lie_adjugation_intertwining]
  generalize -((le_pow_base_bound (v K))ᵀ * map_ofReal_formula (J (Fin g) ℤ)) = q
  ext (i | i | i) (j | j | j) <;> simp [general_block_matrix, le_pow_base_bound, one_apply, apply_ite (Rat.cast : ℚ → ℂ)] <;> split_ifs <;> simp
theorem ring_interchange_identity {R : Type} [Ring R] {P E A G E' d : R} (h : G * E' = A * G) :
    P * E - A * P = (P - G * d) * E - A * (P - G * d) + G * (d * E - E' * d) := by
  rw [mul_sub G, ← mul_assoc G E', h]; noncomm_ring
theorem unit_factor_two (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (field_descent_valuation_3 : field_descent_valuation) (main_hypotheses_implication_lie_lattice_entry_bounds : gaussian_sum_period_domain.derivation_commutator_bounds) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (hF : pushout_property)
    (bound_iterated : germ_valuation_axioms) (m : compatible_isomorphism_structure σ T T' u) (s : approx_condition_A 𝔲 T B L₀) : ∃ β B', stabilizes_low_vectors β ∧ delta_i (mobius_transform_matrix_quadratic_form_bounds β T') = delta_i T' ∧ approx_condition_A 𝔲 (mobius_transform_matrix_quadratic_form_bounds β T') B' L₀ ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ expressible_by_small_shifted_circuit (fun K => le_pow_base_bound β * map_ofReal_formula (u K)) (index_type_constructor (mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) B L₀))
        (index_type_constructor (mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T')) B' L₀)) := by
  obtain ⟨b₀, c₀, B', 𝒯, b, c, d, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result, hd_one_one, h12⟩ := torus_fourier_theta_series.unit_factor_two (lattice_polarization_property l1 m.pure.src)
    (lattice_polarization_property l1 m.pure.tgt) (of_mem_x hF m.pure.src) (of_mem_x hF m.pure.tgt) (max_bound_bounded_arithmetic_instances_3_2 bound_iterated m) ((ad_J_is_idempotent_cubed g r).1 _ m.src).2.1
    ((ad_J_is_idempotent_cubed g r).1 _ m.tgt).2.1 (by rw [torus_fourier_theta_series.scalar_extension_of_symplectic_form]; exact ((l1 g).1 _ m.pure.src).2.2.1) torus_fourier_theta_series.intEmbed_symplectic_form.symm s.1.2.1 s.1.2.2.2
    (fun x hx => by
      have := ((choice_cp_log_q_bound g).2.2.2.2 _ m.pure.src).1.2.2
      generalize cast_to_complex (delta_i T) = Y at this
      induction this using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact Submodule.subset_span ⟨_, s.1.2.2.1 y hy x hx, torus_fourier_theta_series.rat_matrix_det_mul _ _⟩
      | zero => rw [Matrix.zero_mul]; exact zero_mem _
      | add x y _ _ p q => rw [Matrix.add_mul]; exact add_mem p q
      | smul t x _ p => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ p) s.2.2.1 s.2.2.2
  obtain ⟨-, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := spiece_action_decomposition choice_q_H_pi_bound ad_J_is_idempotent_cubed m.tgt (one_mem _) b₀ h1
  rw [((choice_q_H_pi_bound g).2.2.1 _).1] at a2
  rw [one_integral_extension_automorphism, Matrix.one_mul] at a3 a_le_t_minus_invR_times_J_with_Q
  have t' : principal_element_conditions (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T')) B' L₀ := ⟨((choice_cp_log_q_bound g).2.2.2.2 _ m.pure.tgt).1.2.1, s.1.2.1,
    fun a ha => h4 a (centralizer_commutation_on_set choice_cp_log_q_bound m.pure.tgt h3 a ha), h5⟩
  refine ⟨_, B', unitary_element_property double_poly_map b₀ h1, a2, ⟨a2.symm ▸ t', s.2.1, ?_, a_le_t_minus_invR_times_J_with_Q.symm ▸ h7⟩, h2, fun A hA => ?_⟩
  · rw [map_r_matrix_injective (a3.trans (show _ = real_cast_bound_at_level (abs_ev T' + map_to_real_x b₀) by ext; simp [real_cast_bound_at_level, map_to_real_x, le_pow_base_bound]))]; exact reduction_coordinate_height_dichotomy
  obtain ⟨t, a, ha, x, hx, S, hS, rfl⟩ := (mk_set_decomposition m1 s.1).1 hA
  obtain ⟨a', p1, p2, two_pow_le_ack_three⟩ := centralizer_span_relation choice_cp_log_q_bound field_descent_valuation_3 main_hypotheses_implication_lie_lattice_entry_bounds matrix_conjugate m.pure a ha
  obtain ⟨x', k, q_bracket_bound, pm_identity, ev_negation_identity⟩ := h12 x hx
  have c1 := fun K => pointwise_galois_descent double_poly_map (b K) (c K) t (t'.1 _ (derived_set_subset_original (p1 K))) (x' K) ((k K : ℚ) • S)
  have c2 : ∀ K, six_zero_instance 1 (b K) (c K) * six_zero_instance 1 (-b K) (-c K) = 1 := fun K => by
    rw [(((double_poly_map g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((double_poly_map g r).1 ℚ).2.1]; simp [make_tuple]
  have n1 : ∀ {a b : Type} (X : Matrix a b ℚ), le_pow_base_bound (-X) = -le_pow_base_bound X := fun X => by ext; simp [le_pow_base_bound]
  have f_preserves_bound : ∀ {b : ℕ → is_product_function g r ℚ} {c : ℕ → neighborhood_structure r ℚ}, (shift_le_out fun K => le_pow_base_bound (b K)) → (shift_le_out fun K => le_pow_base_bound (c K)) →
      shift_le_out fun K => le_pow_base_bound (six_zero_instance 1 (b K) (c K)) := fun p q => pointwise_convergence_implies_convergence (by simp only [map_q_spiece_compatible]; exact torus_fourier_theta_series.bounded_matrix_product_preserves_boundedness (map_q_matrix_real_entries 1) p q)
  have A_j_is_valid_bound := ((f_preserves_bound h_sub_ne_zero eval_sum_result).mul (convergence_of_composed_sequence t p2 pm_identity (S := fun K => (k K : ℚ) • S)
    (by simp only [map_q_matrix_smul, Rat.cast_intCast]; exact (map_q_matrix_real_entries S).pred2_smul_int k))).mul
      (f_preserves_bound (b := fun K => -b K) (c := fun K => -c K) (by simp only [n1]; exact h_sub_ne_zero.neg_2) (by simp only [n1]; exact eval_sum_result.neg_2))
  simp only [← mul_integral_extension_automorphism_4, c1] at A_j_is_valid_bound
  simp only [mul_assoc, c2, mul_one] at A_j_is_valid_bound
  have ad_orthogonality := fun K => t'.2.2.1 _ (derived_set_subset_original (p1 K)) _ (z_sub_x_ne_zero K).1
  refine ⟨_, fun K => (mk_set_decomposition m1 t').2 ⟨t, _, p1 K, _, add_mem (sub_mem (q_bracket_bound K) (ad_orthogonality K)) (B'.smul_mem t (z_sub_x_ne_zero K).1), _,
    add_mem (sub_mem (add_mem (L₀.smul_mem _ hS) (t'.2.2.2 _ (z_sub_x_ne_zero K).1 _ (q_bracket_bound K)))
      (L₀.smul_mem _ (t'.2.2.2 _ (z_sub_x_ne_zero K).1 _ (ad_orthogonality K))))
      (L₀.smul_mem _ (z_sub_x_ne_zero K).2), rfl⟩, A_j_is_valid_bound, ?_⟩
  have A_succ2_E1 : theta_function_properties_trace_identities_and_valuation_bounds fun K => le_pow_base_bound (six_zero_instance 1 b₀ c₀) * map_ofReal_formula (u K) - le_pow_base_bound (six_zero_instance 1 (b K) (c K)) * reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (map_ofReal_formula (d K)) :=
    sequence_property_lift (hd_one_one.congr fun K _ => (preserves_bilinear _ _ _ _).trans (by
      rw [map_q_spiece_compatible, map_q_spiece_compatible, bottom_right_submatrix_reindex_inverse, one_integral_extension_automorphism]; rfl))
  have E2 : theta_function_properties_trace_identities_and_valuation_bounds fun K => reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (map_ofReal_formula (d K)) * le_pow_base_bound (submodule_of_sub t a x S) -
      le_pow_base_bound (submodule_of_sub t (a' K) (x' K) ((k K : ℚ) • S)) * reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (map_ofReal_formula (d K)) :=
    sequence_property_lift ((ev_negation_identity t (le_pow_base_bound a) (fun K => le_pow_base_bound (a' K)) (le_pow_base_bound S) (by simp only [← top_left_block_equals_original]; exact two_pow_le_ack_three)).congr fun K _ =>
      (preserves_bilinear _ _ _ _).trans (by rw [evaluation_commutes_with_morphism_matrix_block_congruence, evaluation_commutes_with_morphism_matrix_block_congruence, bottom_right_submatrix_reindex_inverse, map_q_matrix_smul, Rat.cast_intCast]; rfl))
  refine (((A_succ2_E1.mul (map_q_matrix_real_entries (submodule_of_sub t a x S))).sub_2 (A_j_is_valid_bound.pred_mul_right A_succ2_E1)).add ((f_preserves_bound h_sub_ne_zero eval_sum_result).pred_mul_right E2)).congr fun K _ => ?_
  have := congrArg le_pow_base_bound (c1 K)
  rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4] at this
  exact ring_interchange_identity this
theorem main_result_matrix_block_congruence (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (field_descent_valuation_3 : field_descent_valuation) (action_preserves_subspace_and_rank : axiom_equivariance) (g1 : self_referential_minimal_divisor) (main_hypotheses_implication_lie_lattice_entry_bounds : gaussian_sum_period_domain.derivation_commutator_bounds) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (m1 : seminorm_axioms)
    (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (hF : pushout_property) (bound_iterated : germ_valuation_axioms) (ga : approximation_extension_property_theta_series_lie_algebra) (g2 : composition_compatibility_prop_theta_series_lie_algebra)
    (eta2_over_eta3_cubed : relation_algebraic_properties_prop) : invariant_preservation_under_sigma := by
  intro g r
  have main : ∀ σ (T T' : triplet_structure (g + r)) u (𝔲 : Sub r), compatible_isomorphism_structure σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
      product_height (combined_lie_algebra 𝔲 T') T' ≤ product_height (combined_lie_algebra 𝔲 T) T ∧ (product_height (combined_lie_algebra 𝔲 T) T ≤ product_height (combined_lie_algebra 𝔲 T') T' →
        expressible_by_small_shifted_circuit (fun K => map_ofReal_formula (u K)) (index_type_constructor (combined_lie_algebra 𝔲 T)) (index_type_constructor (combined_lie_algebra 𝔲 T'))) := fun σ T T' u 𝔲 m hu => by
    have mv : ∀ {α X}, stabilizes_low_vectors α → X ∈ extended_siegel_domain g r → mobius_transform_matrix_quadratic_form_bounds α X ∈ extended_siegel_domain g r ∧ product_height (combined_lie_algebra 𝔲 (mobius_transform_matrix_quadratic_form_bounds α X)) (mobius_transform_matrix_quadratic_form_bounds α X) = product_height (combined_lie_algebra 𝔲 X) X ∧
        (∀ A ∈ index_type_constructor (combined_lie_algebra 𝔲 X), α * A * α⁻¹ ∈ index_type_constructor (combined_lie_algebra 𝔲 (mobius_transform_matrix_quadratic_form_bounds α X))) ∧
        ∀ A ∈ index_type_constructor (combined_lie_algebra 𝔲 (mobius_transform_matrix_quadratic_form_bounds α X)), α⁻¹ * A * α ∈ index_type_constructor (combined_lie_algebra 𝔲 X) := fun {α X} p q => by
      obtain ⟨c0, -, c1, c2⟩ := galois_analytic_div g r α p
      have a := ((galois_division_valuation g r X q).2.2.2 α p).1
      have i := nonsing_inv_nonsing_inv α (SymplecticGroup.symplectic_det p.1)
      refine ⟨a, ((c2 _ _ (c1 𝔲 X q)).2.2 X q).2.2.2, fun A h => (c2 _ _ (c1 𝔲 X q)).2.1 A h
        (((transfer_integral_closure g r).2.2 X q).2.2.2.2.2 𝔲 hu).1.2.1, fun A h => ?_⟩
      have := ((galois_analytic_div g r _ c0).2.2.2 _ (combined_lie_algebra 𝔲 X) fun Y => by
        rw [c1 𝔲 X q, i, ← mul_assoc, ← mul_assoc, (invertible_implies_two_sided_inv p).2, one_mul, mul_assoc, (invertible_implies_two_sided_inv p).2, mul_one]).2.1 A h
        (((transfer_integral_closure g r).2.2 _ a).2.2.2.2.2 𝔲 hu).1.2.1
      rwa [i] at this
    obtain ⟨b, c, hc, w⟩ := (stabilizer_axioms g r T m.src).1
    have pα := unitary_element_property double_poly_map b hc
    obtain ⟨a1, a2, a3, -⟩ := mv pα m.src
    obtain ⟨M, hM, G⟩ := g1 g
    obtain ⟨τ', u₀, m₀, -⟩ := G M hM dvd_rfl σ _ a1.2
    obtain ⟨T₁, u₁, m₁, -⟩ := ga g r σ _ τ' u₀ a1 m₀ 1 one_pos
    obtain ⟨β, pβ, span_of_algebra_map_image, rfl⟩ := g2 g r σ _ _ _ _ _ _ pα m m₁
    obtain ⟨B, L₀, s, e⟩ := degree_threshold_bound choice_cp_log_q_bound m1 transfer_integral_closure stabilizer_axioms a1 hu w
    obtain ⟨γ, B', h_gamma_sub_delta, t1, s', t2, sum_bounded_by_next_growth⟩ := unit_factor_two l1 choice_q_H_pi_bound choice_cp_log_q_bound field_descent_valuation_3 main_hypotheses_implication_lie_lattice_entry_bounds matrix_conjugate m1 double_poly_map ad_J_is_idempotent_cubed hF bound_iterated m₁ s
    obtain ⟨-, c2, -, main_result_step_three⟩ := mv pβ m.tgt
    obtain ⟨d1, d2, -, D4_vec_mul_injective⟩ := mv h_gamma_sub_delta m₁.tgt
    obtain ⟨f1, f2⟩ := dimension_bound_with_compatible_triple choice_cp_log_q_bound m1 transfer_integral_closure stabilizer_axioms d1 s'
    have l_fixes_vector_c := (dimension_bound_with_compatible_triple choice_cp_log_q_bound m1 transfer_integral_closure stabilizer_axioms a1 s).2
    have bracket_mul_vec_commute_phi := (congrArg sd t1).trans (matrix_conjugate g σ _ _ _ m₁.pure).1
    have bracket_c_a_zero : product_height (combined_lie_algebra 𝔲 _) (mobius_transform_matrix_quadratic_form_bounds γ (mobius_transform_matrix_quadratic_form_bounds β T')) ≤ product_height _ _ := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono f1))
    rw [← e] at l_fixes_vector_c sum_bounded_by_next_growth
    refine ⟨by omega, fun h => ?_⟩
    rw [← t1, ← int_valuation choice_q_H_pi_bound choice_cp_log_q_bound action_preserves_subspace_and_rank m1 double_poly_map ad_J_is_idempotent_cubed transfer_integral_closure galois_analytic_div stabilizer_axioms d1 hu s' (by omega)] at sum_bounded_by_next_growth
    exact ofReal_transpose (invertible_implies_two_sided_inv pα).1 (invertible_implies_two_sided_inv pβ).1 (error_bound_from_relation span_of_algebra_map_image) (ofReal_transpose (α := 1) (α' := 1) (one_mul 1) (invertible_implies_two_sided_inv h_gamma_sub_delta).1
      (fun N _ => ⟨1, one_pos, fun K _ _ => ⟨0, by simp [one_integral_extension_automorphism, lifting_with_ring_hom]⟩⟩) sum_bounded_by_next_growth (fun A h => by simpa using h) D4_vec_mul_injective) a3 main_result_step_three
  intro σ T T' u 𝔲 m hu
  obtain ⟨w, m', hw⟩ := ((eta2_over_eta3_cubed g r).1 σ T T' u m).1
  have a := (main _ _ _ _ 𝔲 m' hu).1
  exact ⟨le_antisymm (main _ _ _ _ 𝔲 m hu).1 a, equiv_of_gen_map m.galois_equivariant_pair_implies_approx_sequence hw ((main _ _ _ _ 𝔲 m hu).2 a)⟩

end theta_series_lie_algebra.G
