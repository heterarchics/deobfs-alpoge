import Proofs.denominator_integral_matrix
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n : Type} {D : ℕ} {α β : Matrix m n ℚ}
theorem membership_char_q_scaled : is_clearable_by_scaling D α ↔ 0 < D ∧ ∀ i j, ∃ z : ℤ, (z : ℚ) = D * α i j :=
  ⟨fun ⟨a, A, e⟩ => ⟨a, fun i j => ⟨A i j, congrFun (congrFun e i) j⟩⟩, fun ⟨a, h⟩ => by
    choose A e using h
    exact ⟨a, of A, Matrix.ext e⟩⟩
theorem is_clearable_by_scaling.neg_2 (h : is_clearable_by_scaling D α) : is_clearable_by_scaling D (-α) := membership_char_q_scaled.2 ⟨h.1, fun i j => ((membership_char_q_scaled.1 h).2 i j).elim fun z e =>
  ⟨-z, by simp [e]⟩⟩
theorem is_clearable_by_scaling.transpose_2 (h : is_clearable_by_scaling D α) : is_clearable_by_scaling D αᵀ := membership_char_q_scaled.2 ⟨h.1, fun i j => (membership_char_q_scaled.1 h).2 j i⟩
theorem is_clearable_by_scaling.sub_2 (h : is_clearable_by_scaling D α) (h' : is_clearable_by_scaling D β) : is_clearable_by_scaling D (α - β) := membership_char_q_scaled.2 ⟨h.1, fun i j => ((membership_char_q_scaled.1 h).2 i j).elim fun z e =>
  ((membership_char_q_scaled.1 h').2 i j).elim fun z' e' => ⟨z - z', by simp [e, e', mul_sub]⟩⟩
theorem is_clearable_by_scaling.bounded_div_instance (h : is_clearable_by_scaling D α) {q : ℕ} (q0 : 0 < q) : is_clearable_by_scaling (q * D) ((q : ℚ)⁻¹ • α) :=
  ⟨Nat.mul_pos q0 h.1, h.2.imp fun A e => by
    rw [e, smul_smul, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 q0.ne'), one_mul]⟩
theorem is_clearable_by_scaling.divisibility_lift_from_elements (h : is_clearable_by_scaling D α) {D' : ℕ} (p : 0 < D') (d : D ∣ D') : is_clearable_by_scaling D' α := by
  obtain ⟨c, rfl⟩ := d
  exact h.up (Nat.pos_of_mul_pos_left p)
theorem denominator_clearing_zero_matrix (h : 0 < D) : is_clearable_by_scaling D (0 : Matrix m n ℚ) := membership_char_q_scaled.2 ⟨h, fun _ _ => ⟨0, by simp⟩⟩
theorem denominator_clearing_identity_matrix [DecidableEq n] (h : 0 < D) : is_clearable_by_scaling D (1 : Matrix n n ℚ) :=
  membership_char_q_scaled.2 ⟨h, fun i j => ⟨if i = j then D else 0, by simp [one_apply]⟩⟩
end
theorem denominator_clearing_ones_matrix : is_clearable_by_scaling 1 (J (Fin g) ℚ) := map_J (Fin g) (Int.castRingHom ℚ) ▸ is_clearable_by_scaling.int _
theorem denominator_clearing_block_matrix {D : ℕ} {γ : matrix_over g ℚ} {b : theta_series_lie_algebra.is_product_function g r ℚ} {c : neighborhood_structure r ℚ} (h1 : is_clearable_by_scaling D γ) (h2 : is_clearable_by_scaling D b) (h3 : is_clearable_by_scaling D c) :
    is_clearable_by_scaling (2 * D * D) (six_zero_instance γ b c) := by
  have p : 0 < 2 * D * D := by have := h1.1; positivity
  have a1 := (membership_char_q_scaled.1 (h1.divisibility_lift_from_elements p (dvd_mul_left _ _))).2
  have a2 := (membership_char_q_scaled.1 (h2.divisibility_lift_from_elements p (dvd_mul_left _ _))).2
  have a3 := (membership_char_q_scaled.1 (((h2.transpose_2.mul denominator_clearing_ones_matrix).mul h1).neg_2.divisibility_lift_from_elements p ⟨2, by ring⟩)).2
  have a_le_t_minus_invR_times_J_with_Q := (membership_char_q_scaled.1 ((h3.divisibility_lift_from_elements p (dvd_mul_left _ _)).sub_2 ((((h2.transpose_2.mul denominator_clearing_ones_matrix).mul h2).bounded_div_instance two_pos).divisibility_lift_from_elements p ⟨1, by ring⟩))).2
  have ackermann_bound_by_A := (membership_char_q_scaled.1 (denominator_clearing_identity_matrix (n := Fin r) p)).2
  refine membership_char_q_scaled.2 ⟨p, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective x
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective y
  rw [six_zero_instance, fromBlocks_decomp]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [a1 x y, ⟨0, by simp⟩, a2 x y, a3 x y, ackermann_bound_by_A x y, a_le_t_minus_invR_times_J_with_Q x y, ⟨0, by simp⟩, ⟨0, by simp⟩, ackermann_bound_by_A x y]

section
variable (E : Ext) {γ : matrix_over g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : theta_series_lie_algebra.is_product_function g r ℚ) {c : neighborhood_structure r ℚ} (hc : c.IsSymm)
include E hγ hc
theorem block_matrix_property : stabilizes_low_vectors (six_zero_instance γ b c) := (((E.weight_div_mul_left.2.1 g r).1 ℚ).1 _).2 ⟨γ, hγ, b, c, hc, rfl⟩
theorem spiece_action_decomposition {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T ∈ extended_siegel_domain g r ∧
    delta_i (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T) = mobius_transform_matrix_quadratic_form_bounds γ (delta_i T) ∧ abs_ev (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T) = toR γ * abs_ev T + map_to_real_x b ∧
    at_5 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T) = at_5 T + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * abs_ev T)) := by
  obtain ⟨m1, -, ad_J_is_idempotent_cubed, -⟩ := E.weight_div_mul_left
  obtain ⟨e, s, -⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  have x := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T) _ s).2.2.2.2 γ hγ b c hc
  rw [e] at x
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ (((E.fr.hL2 g).2.2.2 γ hγ).2 (delta_i T) hT.2).1 (toR γ * abs_ev T + map_to_real_x b) _
    (s.add (((hc.map (Rat.cast : ℚ → ℝ)).add (((m1 g r).1 ℝ 0 0 0 0 0 (map_to_real_x b) (toR γ * abs_ev T) 0 0).2.2.2.1.smul
      (2 : ℝ)⁻¹)).map ofReal))
  rw [x]
  exact ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩
theorem conjugation_transform_law (t : ℚ) {a : matrix_over g ℚ} (ha : anti_commutes_with_J a) (v : theta_series_lie_algebra.is_product_function g r ℚ) (S : neighborhood_structure r ℚ) :
    six_zero_instance γ b c * submodule_of_sub t a v S * (six_zero_instance γ b c)⁻¹ = submodule_of_sub t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
      (S + make_tuple b (γ * v) - (2 : ℚ)⁻¹ • make_tuple b (γ * a * γ⁻¹ * b) + (2 * t) • c) := by
  rw [(((E.weight_div_mul_left.2.1 g r).1 ℚ).2.2 γ hγ b c).2.2 t a v S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (block_matrix_property E hγ b hc).1)]
end
end theta_series_lie_algebra.derivation_eval_structure
