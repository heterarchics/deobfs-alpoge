import Proofs.galois_descent_iterated_bounds_3
import Proofs.fixing_subgroup_galois

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Module NumberField almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open frobenius_lift_framework (rule_entry OpSubgroupStructure matrix_reduction_relation)
open scoped IntermediateField
theorem _root_.fast_growing_bounds_algebraic.galois_descent_iterated_bounds.prime_in_base_ring (f1 : bilinear_form_shift_operator.solve_linear_system) (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (opaque_implication_3 : diophantine_approximation_and_covering) (t1 : ring_homomorphism_properties) (unit_l_adic_element : relation_preservation_under_U)
    (poly_size_bound : central_element_commutation_transfer_structure_congruence) (S : zeta_measure_structure) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.proportional_to_algebraic S := by
  rintro D U₀ D' h_u0_property normalized_valuation_ratio_diophantine_approximation_and_valuation n c_i_in_E nat_seq_to_real_seq f_preserves_bound engel_subalgebra_maximality iso ⟨c, _, core⟩ ⟨countable_polynomial, _, padic_embedding_into_complex⟩
  haveI : NumberField (⊥ : vector_field_and_frame_conditions) := ⟨⟩
  have : (NumberField.discr (⊥ : vector_field_and_frame_conditions)).natAbs ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := by
    rw [discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℂ), discr_rat]; exact le_trans (by decide) f_preserves_bound
  obtain ⟨c₁, _, bound_iterated⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.polynomial_growth_bound_galois_descent_iterated_bounds (f := fun W => (3 * (W + (NumberField.discr (⊥ : vector_field_and_frame_conditions)).natAbs)) ^ countable_polynomial) (b := fast_growing_bounds_algebraic.A 5 normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (by repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.add | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.mul | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.pow) (by beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  obtain ⟨c₂, _, k_leq_R_bound⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.polynomial_growth_bound_galois_descent_iterated_bounds (f := fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ countable_polynomial) (b := fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (by repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.add | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.mul | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.pow) (by beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  obtain ⟨c₃, _, card_le_two_pow_T⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.polynomial_growth_bound_galois_descent_iterated_bounds (f := fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂) (b := fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (by repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.add | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.mul | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.pow) (by beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  obtain ⟨c₄, _, block_matrix_assembly⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.polynomial_growth_bound_galois_descent_iterated_bounds (f := fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃) (b := fast_growing_bounds_algebraic.A 40 normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (by repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.add | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.mul | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.pow) (by beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  refine ⟨2 * c₄, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun y hy y' hy' k η U U' t B β e e' ψ i_two_ge_one h1 inv_gamma_mul_eq_one h2 gp ex bounded_of_succ iterated_power_tower_bounded_height_finiteness span_of_algebra_map_image => ?_⟩
  specialize padic_embedding_into_complex y hy y' hy' k η U U' t B β e e' ψ i_two_ge_one h1 inv_gamma_mul_eq_one h2 gp ex bounded_of_succ iterated_power_tower_bounded_height_finiteness span_of_algebra_map_image
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have c0_prime_bound : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at padic_embedding_into_complex ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at padic_embedding_into_complex x0 c0_prime_bound
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ countable_polynomial → a ≤ (3 * W') ^ countable_polynomial := fun d r W W' a w_of_EE_identity w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) countable_polynomial).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : nat_le_mul_class D.n} {σ u}, (∀ a ∈ V, spectral_sl2_analytic D z a) → (S.C D).is_Galois_equivariant_pair σ z z u → scalar_congruence_on_submodule V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ scaled_integrality ψ q N := fun W r w_of_EE_identity w_of_WEx_identity height_zero_real minimum_exponential_sum_implies_zero_derivative => by
    obtain ⟨W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max, extended_weight_root_height_bounds_3⟩ := x0 W w_of_EE_identity
    obtain ⟨p, v, E₁, P, p1, p2, two_pow_le_ack_three⟩ := padic_embedding_into_complex ⊥ r (by simp) height_zero_real
    replace p2 := (extract_witness_from_existential_bounded_field_degree_framework _ r W _ (p + E₁) w_of_EE_identity le_self_add le_add_self (w_of_WEx_identity.trans le_self_add) (by exact_mod_cast p2)).trans (bound_iterated W h_val_eq_max)
    obtain ⟨K, _, matrix_right_inverse, matrix_left_inverse⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.energy_minus_max_def.1, gp.energy_minus_max_def.2.imp fun _ u => ⟨u.1.trans W_Ex_zero_if_EE_eigen, u.2⟩⟩, gp.linear_form_in_ideal.1,
      fun i => (gp.linear_form_in_ideal.2.1 i).trans (Int.ofNat_le.2 W_Ex_zero_if_EE_eigen), gp.linear_form_in_ideal.2.2⟩ ex (bounded_of_succ.imp fun _ u => ⟨u.1.trans W_Ex_zero_if_EE_eigen, u.2⟩) iterated_power_tower_bounded_height_finiteness
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, q_bracket_bound, pm_identity, ev_negation_identity, -⟩ := two_pow_le_ack_three 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right minimum_exponential_sum_implies_zero_derivative).symm⟩
    have unit_shift_lemma := (matrix_left_inverse p E₁ x 𝔱 δ v.hp.1 q_bracket_bound pm_identity ev_negation_identity).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition⟩ := padic_embedding_into_complex K (r * p) (matrix_right_inverse.trans n.le_succ) (Nat.mul_pos height_zero_real v.hp.1.pos)
    replace ad_H_is_diagonalizable := (extract_witness_from_existential_bounded_field_degree_framework _ _ W _ (p' + E₂) w_of_EE_identity le_add_self (unit_shift_lemma.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul w_of_WEx_identity
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast ad_H_is_diagonalizable)).trans (k_leq_R_bound W h_val_eq_max)
    have abs_le_one_cases := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 pow_four_le_two_pow).coprime_mul_right_right
    have ne : p ≠ p' := fun e => pow_four_le_two_pow (e ▸ dvd_mul_left p r)
    have coordinate_cell := isLeast_csInf (s := {N | scaled_integrality ψ (p * p') N}) (matrix_approximation_existence field_descent_valuation_3 gp.energy_minus_max_def.1.1 ex.1 iterated_power_tower_bounded_height_finiteness _)
    generalize sInf {N | scaled_integrality ψ (p * p') N} = N at coordinate_cell
    obtain ⟨M₀, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := coprime_cube_multiple_existence (abs_le_one_cases.coprime_dvd_right minimum_exponential_sum_implies_zero_derivative) (N ^ c)
    obtain ⟨x, 𝔱, δ, q_bracket_bound, pm_identity, ev_negation_identity, -, four_arg_typed_product, -⟩ := two_pow_le_ack_three M₀ ⟨m1, double_poly_map, ad_J_is_idempotent_cubed.coprime_mul_right_right⟩
    obtain ⟨x', hecke_witness, δ', -, field_extension_rational_function_closure, pointwise_has_witness, h_mono_bound_4, -, bounded_solvability⟩ := hecke_Hv_satisfies_condition M₀ ⟨m1, double_poly_map, ad_J_is_idempotent_cubed.coprime_mul_left_right⟩
    replace pm_identity := pm_identity.le (E' := E₁ + E₂) le_self_add
    replace field_extension_rational_function_closure := field_extension_rational_function_closure.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, abs_le_one_cases, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans ad_H_is_diagonalizable))) (card_le_two_pow_T W h_val_eq_max), coordinate_cell.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := (matrix_left_inverse p _ x 𝔱 δ v.hp.1 q_bracket_bound pm_identity
      (ev_negation_identity.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' hecke_witness δ' N v'.hp.1 ne (abs_le_one_cases.coprime_dvd_right minimum_exponential_sum_implies_zero_derivative) field_extension_rational_function_closure
        (pointwise_has_witness.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) h_mono_bound_4 coordinate_cell
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have one_le_y_x : ∀ a i, a ≤ Y ^ i → i ≤ 2 * nat_seq_to_real_seq + 4 → (a : ℝ) ≤ Y ^ (2 * nat_seq_to_real_seq + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x h_analytic_decomp δ}, toroidal_decomposition_data D y U t (E₁ + E₂) x h_analytic_decomp δ → h_analytic_decomp = 𝔱 ∨ h_analytic_decomp = hecke_witness → ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (nat_seq_to_real_seq + 1) ∧ ∀ k'' : vector_field_and_frame_conditions, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * nat_seq_to_real_seq + 4) →
          complex_structure_data S M 𝒢 k'' (Y ^ (2 * nat_seq_to_real_seq + 4)) x := fun T o => by
      obtain ⟨N', n1, shift_two⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 shift_two T.tor.1.1 (T.lift_map_ring_equiv_compat galois_gl_finite_fiber_3)
      have a_le_t_minus_invR_times_J_with_Q := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) nat_seq_to_real_seq
      obtain ⟨k', ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := theorem_combining_ld_tb S f1 lv c2 m0 opaque_implication_3 poly_size_bound a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => esymm_small_valuation_identity_gaussian_sum_period_domain _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (fixed_point_implies_relation_simple_lie_algebra_realization T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (fixed_point_implies_relation_simple_lie_algebra_realization T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', ackermann_bound_by_A, iterate_ack_four_le_ack_six.trans (Nat.mul_le_mul_right Y (a2.trans a_le_t_minus_invR_times_J_with_Q)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast one_le_y_x _ _ a_le_t_minus_invR_times_J_with_Q (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp pm_identity (.inl rfl)
    obtain ⟨k₂, _, a3, a_le_t_minus_invR_times_J_with_Q⟩ := sp field_extension_rational_function_closure (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 opaque_implication_3 poly_size_bound inv_gamma_mul_eq_one
    obtain ⟨k₃, _, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := theorem_combining_ld_tb S f1 lv c2 m0 opaque_implication_3 poly_size_bound i_two_ge_one h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => esymm_small_valuation_identity_gaussian_sum_period_domain _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨unit_l_adic_element D _ _ _ _ U (m g) gp.energy_minus_max_def.1.1, fx (fun a u => gp.linear_form_in_ideal.1.2 a u.1 ((ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 u.2))) (m g),
        span_of_algebra_map_image _ _ _ (fixing_subgroup_membership.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := one_le_y_x _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (ackermann_bound_by_A.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have iterated_ackermann_bound_galois_descent_iterated_bounds := one_le_y_x Y 1 (pow_one Y).ge (by omega)
    have a_9_le_g_r := galois_division_valuation M analytic_zeta_polynomial_dependence_result g1.2.2.1.1 eta2_over_eta3_cubed
    obtain ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero, G_property_6, ι, Y', G_property_7, g_satisfies_property_8, g_satisfies_property_9⟩ := g1
    have := engel_subalgebra_maximality D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi.trans iterated_ackermann_bound_galois_descent_iterated_bounds, bracket_c_a_zero.trans iterated_ackermann_bound_galois_descent_iterated_bounds, G_property_6.trans iterated_ackermann_bound_galois_descent_iterated_bounds, ι, Y', G_property_7,
      g_satisfies_property_8.trans iterated_ackermann_bound_galois_descent_iterated_bounds, g_satisfies_property_9⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (iterate_ack_four_le_ack_six _ _ inferInstance le_sup_right
        (extended_weight_root_height_bounds_3.trans (one_le_y_x W 1 (by rw [pow_one]; omega) (by omega))) a7) (a_le_t_minus_invR_times_J_with_Q _ inferInstance (le_sup_right.trans le_sup_left) a7) ne eta2_over_eta3_cubed
      (by exact_mod_cast one_le_y_x (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (triangle_inequality_gsm four_arg_typed_product le_self_add a_9_le_g_r)
      (triangle_inequality_gsm bounded_solvability le_add_self a_9_le_g_r) main_hypotheses_implication_lie_lattice_entry_bounds secondary_hypotheses_implication
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) existence_bound_lie_auxiliary.not_ge
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans c0_prime_bound)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (c0_prime_bound.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, q_bracket_bound, pm_identity, ev_negation_identity, j, four_arg_typed_product⟩ := pair W 3 w_of_EE_identity w_of_WEx_identity three_pos dvd_rfl
  obtain ⟨q', N', field_extension_rational_function_closure, pointwise_has_witness, h_mono_bound_4, j', bounded_solvability⟩ := pair (3 * W ^ c₃ + W) (3 * q) (w_of_EE_identity.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at q_bracket_bound)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (field_extension_rational_function_closure.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos ev_negation_identity h_mono_bound_4, 0, fun i l => ?_⟩, ?_⟩
  · convert ((bounded_solvability i l).smul (a * N)).add ((four_arg_typed_product i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg W_cubed_zero c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans pm_identity) (le_self_add.trans pointwise_has_witness)).trans (block_matrix_assembly W (by omega))
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
