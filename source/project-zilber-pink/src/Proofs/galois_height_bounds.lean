import Proofs.equidistribution_height_bound
import Proofs.diophantine_height_bound
import Proofs.automorphic_transfer_hypotheses_3

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
open Matrix Module almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition inner_derivation_mod flat_instance_indexed_norm_entropy_fiber quotient_ker_one_minus_sigma_mod_range)
open p_adic_density_averaging (sum_bounded_by_pow pow_le_pow_of_le_pow)

open IntermediateField in
theorem galois_fixes_number_field_elements : algebraic_integer_galois_stability_diophantine_height_equidistribution_3 := fun ζ hζ => by
  have := adjoin.finiteDimensional hζ.isIntegral
  have : NumberField ℚ⟮ζ⟯ := NumberField.of_module_finite ℚ _
  obtain ⟨N, triangular_action_conditions, h⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.uniformizer_structure.galois_fixes_number_field_elements ℚ⟮ζ⟯
  exact ⟨N, triangular_action_conditions, fun O σ a => (((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq).imp_right fun e =>
    h O σ e a _ (mem_adjoin_simple_self _ _)⟩

theorem universal_implication_from_multiple_structured_hypotheses (wt : flat_instance_indexed_norm_entropy_fiber) (h0 : quotient_ker_one_minus_sigma_mod_range) (f1 : bilinear_form_shift_operator.solve_linear_system) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (M_of : step_2_commutator_property) : prop_e_universal_implication := by
  intro re monomial_inverse_map matrix_conjugate m0 hK pt t1 t2 sum_bounded_by_next_growth opaque_implication_3 _ _ mk_indexed_function inverse_determinant_scalar S max_distance sz D
  obtain ⟨κ, R, hR, sum_of_coefficients⟩ := linear_form_in_ideal re monomial_inverse_map m0 pt t1 t2 sum_bounded_by_next_growth (S.C D)
  obtain ⟨c₁, max_distance⟩ := max_distance D
  obtain ⟨W, la⟩ := last_active_index wt h0 f1 galois_fixes_number_field_elements matrix_conjugate m0 hK mk_indexed_function inverse_determinant_scalar sz D
  have key : ∀ j a : ℕ, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : vector_field_and_frame_conditions) [NumberField k₀] [NumberField k],
      (S.C D).monotone_predicate_le k₀ y → k₀ ≤ k → (S.C D).monotone_predicate_le k y' → ∀ b (N : ℕ), D.stewart_theorem_identity b y → b ≤ D.minimal_sub_object y → D.valuation_divisibility_property_bounded_integer_matrix_constructions b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (vec_2 D.n ℚ) < finrank ℚ b + j → sc_reaches_class D (A ^ c) y y' ∨
        p_adic_condition k (inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 y)) (scaling_factor_existence ((S.C D).θ 3 y'))) (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), fun A A2 y hy y' k₀ k _ _ i₀ ceil_t_pow i' b N tb lb fourier_transform_sum_b_identity hN hj => ?_⟩
      obtain ⟨x, w, t, p, Q, box_theta_transform, hQ⟩ := sum_of_coefficients y hy b N tb fourier_transform_sum_b_identity
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases submatrix_2 : H.choice_admissibility D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, trans_basis_subset, h_extended_model, entrywise_differentiability_quadratic_form_factorization, hN'⟩ := submatrix_2
        obtain ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := approximate_function le_H_plus_one_times_pi field_descent_valuation_3 M_of tb lb w p trans_basis_subset h_extended_model ne fourier_transform_sum_b_identity entrywise_differentiability_quadratic_form_factorization
        refine (ih A A2 y hy y' k₀ k i₀ ceil_t_pow i' _ _ s1 s2 existence_bound_nat_param ?_ (by have := Submodule.finrank_lt_finrank_of_lt cancellation_mod_three; omega)).imp
          (fun ⟨V, M, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ⟨V, M, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q.trans (pow_le_pow_right₀ A1 (by omega)), ackermann_bound_by_A⟩)
          fun h => wt_monotone h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have h_spec_map_eq : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ ceil_t_pow i' (((field_descent_valuation_3 D b y).2 tb).1 x w)
        (bounded_lattice_approximation.equivalence_of_members w.2 ▸ bounded_lattice_approximation.y_in tb.1.1) hQ (fun x' E _ ξ h h' => (max_distance _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left submatrix_2)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, fourier_transform_sum_b_identity, hN.trans (pow_le_pow_right₀ A1 (by omega)), bounded_lattice_approximation.equivalence_of_members w.2 ▸ h⟩)
          fun h => wt_monotone h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ sum_bounded_by_pow A2 (le_trans (by exact_mod_cast box_theta_transform) (pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := h_spec_map_eq A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (h_spec_map_eq _ p2) (by gcongr) (by positivity) (by positivity)) (sum_bounded_by_pow p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (pow_le_pow_of_le_pow (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, key⟩ := key (finrank ℚ (vec_2 D.n ℚ) + 1) 0
  refine ⟨c, fun A A2 y y' k₀ k _ _ i₀ ceil_t_pow i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (opaque_implication_3 D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ ceil_t_pow i' ⊥ 1 ⟨bounded_lattice_approximation.trivial_submodule_point_properties i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(theta3_eq_iff_orbit i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := count_lt_r_times_card_bound lv action_preserves_subspace_and_rank (inv_mem hγ) h
  rwa [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one] at this

theorem global_height_bound_from_main_hypotheses_bundle (a : main_hypotheses_bundle_automorphic_transfer_framework_3) : global_height_bound_automorphic_transfer_framework := global_height_bound_from_element a.G.f.subfield_automorphism_ext
theorem universal_implication_with_extra_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (f1 : bilinear_form_shift_operator.solve_linear_system) : prop_e_universal_implication := universal_implication_from_multiple_structured_hypotheses a.wt a.h0 f1 x.lv x.le_H_plus_one_times_pi x.field_descent_valuation_3 x.action_preserves_subspace_and_rank y.M_of
end automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
