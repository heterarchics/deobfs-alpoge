import Proofs.theta_decomposition_existence
set_option autoImplicit false

open CategoryTheory theta_abelian_variety_heights.P.complex_analytic_structure in
theorem theta_abelian_variety_heights.P.tor (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (mod : theta_abelian_variety_heights.exists_reduction_family) (implies_4 : theta_abelian_variety_heights.torus_fourier_theta_series) (vr : theta_abelian_variety_heights.equivalence_of_conditions) (preliminaries_imply_period_matrix_exists : theta_abelian_variety_heights.period_matrix_exists) (fin : theta_abelian_variety_heights.exists_torsion_bound) (main_result_3_2 : theta_abelian_variety_heights.good_height_property) : theta_abelian_variety_heights.dimension_one_membership := by
  intro co ι T D _ _ _ k R β x ξ τ M proper_subgroup_existence
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, c, θ, h, Λ, u, H, ϑ, f⟩ := theta_abelian_variety_heights.P.matrix_constraint_torus.G_base_variable mod implies_4 vr preliminaries_imply_period_matrix_exists M (IsAlgClosed.lift (R := ℚ) (S := theta_abelian_variety_heights.Q) (M := ℂ)).toRingHom
  have d : A.dim ≤ R := pair_of_fin2 ((fin _ _ _ _ _ _ _ _ _ f).2.ge.trans (proper_subgroup_existence.2 2 two_pos))
  have t := (co R _ k ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ le_rfl d d).2.2.2.2.1.2
  simp only [isOfFinOrder_iff_pow_eq_one] at t
  have r : 2 ≤ R := by have := M.le; omega
  have a : ack 6 (R + 9) ≤ theta_abelian_variety_heights.iterated_power_tower_bounded_height_finiteness 8 (ack 6 (theta_abelian_variety_heights.iterated_power_tower_bounded_height_finiteness 9 R)) :=
    (ack_le_ack le_rfl ((Nat.add_le_add_left (by omega) R).trans (growack_function_properties_holds.2.1 9 R))).trans ((Nat.le_add_right _ _).trans (growack_function_properties_holds.2.1 8 _))
  exact ((fiber_card (θ.toAddMonoidHom.comp (theta_abelian_variety_heights.up A)) (θ.injective.comp (main_result_3_2 k A _ c).2.1) h).trans t).trans (Nat.cast_le.2
    (le_of_le_default ((r.trans (Nat.le_add_right R 9)).trans (lt_ack_right 6 _).le) ((growack_function_properties_holds.2.2.1 8 _ _ a).trans (growack_function_properties_holds.2.2.2.2.2 6 R (by omega) r).2) Module.finrank_pos))
