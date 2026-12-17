import Proofs.block_matrix_lattice_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D hermitian_complex_structure Std commutant_of_J)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem ext_orthogonal_bound (m1 : seminorm_axioms) (T : triplet_structure (g + r)) : combined_lie_algebra ⊥ T = theta_series_lie_algebra.minimal_sub_object T := sup_eq_left.2 fun A hA => by
  obtain ⟨_, rfl, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
  have := ((m1 g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simp only [one_smul, add_zero, mul_zero, add_eq_left] at this
  exact this ▸ zero_mem _

theorem conjugation_preserves_property_lie_algebra_height_and_submodule (double_poly_map : symplectic_embedding_axioms) (v : theta_series_lie_algebra.is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (h : s.IsSymm) : stabilizes_low_vectors (six_zero_instance 1 v s) :=
  (((double_poly_map g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, h, rfl⟩

theorem conjugation_shift_formula (double_poly_map : symplectic_embedding_axioms) (v : theta_series_lie_algebra.is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (h : s.IsSymm) (t : ℚ) {a} (w S) (ha : anti_commutes_with_J a) :
    six_zero_instance 1 v s * submodule_of_sub t a w S * (six_zero_instance 1 v s)⁻¹ = submodule_of_sub t a (w - a * v + t • v) (S + make_tuple v w - (2 : ℚ)⁻¹ • make_tuple v (a * v) + (2 * t) • s) := by
  rw [(((double_poly_map g r).1 ℚ).2.2 1 (one_mem _) v s).2.2 t a w S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (conjugation_preserves_property_lie_algebra_height_and_submodule double_poly_map v h).1)]
  simp

theorem transformed_element_invariants (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (choice_q_H_pi_bound : symplectic_action_axiom) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) (v : theta_series_lie_algebra.is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (hs : s.IsSymm)
    (hT : mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v s) T ∈ extended_siegel_domain g r) : delta_i (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v s) T) = delta_i T ∧ abs_ev (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v s) T) = abs_ev T + map_to_real_x v ∧
      at_5 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v s) T) = Q_a_le_J T v + real_cast_bound_at_level (map_to_real_x s) := by
  obtain ⟨a1, a2, -⟩ := (ad_J_is_idempotent_cubed g r).1 T h
  have e := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T) h.2 (abs_ev T) _ a2).2.2.2.2 1 (one_mem _) v s hs
  rw [show scaled_y0 _ (abs_ev T) (at_5 T) = T from a1, ((choice_q_H_pi_bound g).2.2.1 _).1, show toR (1 : matrix_over g ℚ) = 1 from map_one bilinear_form_shift_operator.rat_matrix_to_real_matrix,
    Matrix.one_mul, show at_5 T + real_cast_bound_at_level _ = Q_a_le_J T v + real_cast_bound_at_level (map_to_real_x s) by
      rw [Q_a_le_J, add_assoc, add_comm (map_to_real_x s)]
      exact congrArg _ (Matrix.map_add _ ofReal_add _ _)] at e
  have := (ad_J_is_idempotent_cubed g r).2.1 (delta_i T) h.2 (abs_ev T + map_to_real_x v) (Q_a_le_J T v + real_cast_bound_at_level (map_to_real_x s)) ((a2.add (IsSymm.map (IsSymm.smul (by
    simp [IsSymm, make_tuple, Matrix.mul_assoc, sub_eq_neg_add, add_comm]) _) _)).add ((hs.map _).map _))
  rw [e]
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem ext_element_satisfies_normalizer_membership (x : Ext) : normalizer_membership_condition := by
  obtain ⟨f, -, -, ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms⟩, -⟩ := x
  intro g r T hT v₀ U s₀ L mU left_mul_end
  have matrix_conjugate : ∀ T ∈ extended_siegel_domain g r, ∀ v s, s.IsSymm → mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v s) T ∈ extended_siegel_domain g r ∧
      compatible_data (six_zero_instance 1 v s) (theta_series_lie_algebra.minimal_sub_object T) (theta_series_lie_algebra.minimal_sub_object (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v s) T)) := fun T h v s hs =>
    ⟨((galois_division_valuation g r T h).2.2.2 _ (conjugation_preserves_property_lie_algebra_height_and_submodule double_poly_map v hs)).1, by simpa only [ext_orthogonal_bound m1] using (galois_analytic_div g r _ (conjugation_preserves_property_lie_algebra_height_and_submodule double_poly_map v hs)).2.2.1 ⊥ T h⟩
  obtain ⟨h0, c0⟩ := matrix_conjugate T hT v₀ s₀ left_mul_end.1
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := transformed_element_invariants ad_J_is_idempotent_cubed f.hL2 hT v₀ left_mul_end.1 h0
  generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₀ s₀) T = T₀ at h0 c0 e1 e2 g_inverse_lipschitz
  have am := ((f.analytic_coord_subalg g).2.2.2.2 (delta_i T) hT.2).1
  have three_way_shifted_sum : principal_element_conditions (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) U L := ⟨am.2.1, left_mul_end.2.1, mU.1, left_mul_end.2.2.1⟩
  refine le_antisymm (((transfer_integral_closure g r).2.2 T₀ h0).2.1 _ ((((stabilizer_axioms g r T₀ h0).2.1 _ _ _ three_way_shifted_sum).1.2
    ⟨e1 ▸ am, e2 ▸ mU.2.1, g_inverse_lipschitz ▸ left_mul_end.2.2.2.1⟩).2.2)) ?_ ▸ c0
  obtain ⟨v₁, s₁, witt_trunc_lift, hw⟩ := (stabilizer_axioms g r T₀ h0).1
  obtain ⟨h1, c1⟩ := matrix_conjugate T₀ h0 v₁ s₁ witt_trunc_lift
  obtain ⟨d1, d2, d3⟩ := transformed_element_invariants ad_J_is_idempotent_cubed f.hL2 h0 v₁ witt_trunc_lift h1
  generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₁ s₁) T₀ = T₁ at h1 c1 d1 d2 d3 hw
  have a1 := ((transfer_integral_closure g r).2.2 T₁ h1).1
  obtain ⟨t1, -, q_bracket_bound, -⟩ := (stabilizer_axioms g r T₁ h1).2.2.1 _ a1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace q_bracket_bound := q_bracket_bound hw
  rw [(stabilizer_axioms g r T₁ h1).2.2.2 hw, d1, e1] at t1 q_bracket_bound
  generalize poly_q_is (theta_series_lie_algebra.minimal_sub_object T₁) = U₁ at t1 q_bracket_bound
  generalize p_ne_two_jet_integral_uniqueness (theta_series_lie_algebra.minimal_sub_object T₁) = L₁ at t1 q_bracket_bound
  rw [q_bracket_bound] at a1 c1
  obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := ((stabilizer_axioms g r T₁ h1).2.1 _ _ _ t1).1.1 a1
  rw [d2, e2] at bound_iterated
  have h_extended_model : U ≤ U₁ := submodule_containment_from_galois_action f (τ := delta_i T) hT.2 mU t1.2.2.1 (v₁ := v₀ + v₁) (by
    rwa [show map_to_real_x (v₀ + v₁) = map_to_real_x v₀ + map_to_real_x v₁ from Matrix.map_add _ Rat.cast_add _ _, ← add_assoc])
  have u0 := Submodule.span_mono (Set.image_mono h_extended_model) mU.2.1
  have u1 : v₁ ∈ U₁ := extension_rational_is_identity (K := ℝ) ((Submodule.add_mem_iff_right _ u0).1 bound_iterated)
  rw [d3, Q_a_le_J, add_right_comm, Submodule.add_mem_iff_left _ (real_to_complex_span_preservation_lie_algebra_height_and_submodule (Submodule.smul_mem _ _
    (determinant_pair_in_span (t1.2.2.2 _ u1) (e2 ▸ u0)))), g_inverse_lipschitz] at k_leq_R_bound
  have lL : L ≤ L₁ := submodule_containment_from_symmetric_pairing left_mul_end t1.2.1 (fun w hw w' hw' => t1.2.2.2 _ (h_extended_model hw) _ (h_extended_model hw')) (s₁ := s₀ + s₁) (by
    rwa [show real_cast_bound_at_level (map_to_real_x (s₀ + s₁)) = real_cast_bound_at_level (map_to_real_x s₀) + real_cast_bound_at_level (map_to_real_x s₁) from Matrix.map_add _ (Rat.cast_add (α := ℂ)) _ _, ← add_assoc])
  have double_submodule_via_product : s₁ ∈ L₁ := extension_rational_is_identity (K := ℂ) ((Submodule.add_mem_iff_right _
    (Submodule.span_mono (Set.image_mono lL) left_mul_end.2.2.2.1)).1 k_leq_R_bound)
  intro A hA
  obtain ⟨c, -, a, ha, w, hw, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ three_way_shifted_sum).1 A).1 hA
  rw [c1, conjugation_shift_formula double_poly_map _ witt_trunc_lift _ _ _ (three_way_shifted_sum.1 a ha)]
  exact (((m1 g r).2.2.2 _ _ _ _ t1).1 _).2 ⟨c, by simp, a, ha, _, add_mem (sub_mem (h_extended_model hw) (t1.2.2.1 a ha _ u1))
    (U₁.smul_mem _ u1), _, add_mem (sub_mem (add_mem (lL hS) (t1.2.2.2 _ u1 _ (h_extended_model hw)))
      (L₁.smul_mem _ (t1.2.2.2 _ u1 _ (t1.2.2.1 a ha _ u1)))) (L₁.smul_mem _ double_submodule_via_product), rfl⟩

end theta_series_lie_algebra.lie_algebra_height_and_submodule
