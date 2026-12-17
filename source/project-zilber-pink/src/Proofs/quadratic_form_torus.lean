import Proofs.lie_weight_membership_transfer
import Proofs.bounded_field_degree_2
import Proofs.iterative_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.L Filter Topology almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
open frobenius_lift_framework (complex_structure_matrix trace_JAJA OpSubgroupStructure map_int_to_rat)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ}
section
variable {s : approx_condition_A} {E E' : period_domain_seminorm_axiom_bundle s D} {q : sq_matrix s.s.N ℂ} {Z : vec_2 s.s.N ℂ} {y : vec_2 D.n ℝ}
end
theorem main_theorem_level_4_from_quadratic_form_and_torus (pd : matrix_entries_are_polynomials_of_degree_le) (to_onnf_abbrev : direct_sum_submodule_correspondence) (lp : direct_sum_preserves_structure) (p_lifts_to_ring : all_decomposable) (field_descent_valuation_3 : F.field_descent_valuation) : main_theorem_level_4 := fun ln fiber_norm_scaling analytic_eval_hom pos li D C g ite_choice => by
  obtain ⟨c₁, h, pos⟩ := pos D C g ite_choice
  obtain ⟨c₂, -, li⟩ := li D C g ite_choice
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have max_bound_bounded_arithmetic_instances_3_2 := ((p2 _ _ (((p2 U h l).2 _ (relation_weakening (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have h_d'_prop := ((p2 _ _ (((p2 U' h' l').2 _ (relation_weakening (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := factor_out_power (j := 1) s
  obtain ⟨Z', s', z⟩ := factor_out_power (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)) z
  subst e1
  have embed_to_r_vector := (p2 U h l).1 M k y E a
  have g_inverse_lipschitz : h⁻¹ * E' * le_pow_base_bound α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have eventually_property_c_at_top : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := lie_and_weight_conditions_from_membership (q := h'⁻¹ * h) (transfer_q_submodule_and_formal_series embed_to_r_vector b g_inverse_lipschitz) (by rw [eventually_property_c_at_top]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := nilpotent_implies_relation ln embed_to_r_vector s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : structure_factorization_bound e.toapprox_condition_A (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => transpose_2 α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (analytic_path_structure e.toapprox_condition_A · · (transpose_2 α (w z))) eventually_property_c_at_top (mulVec_smul _ z Z)).mp (membership_scaling_by_lie_element (membership_transfer_under_scaling u b g_inverse_lipschitz) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, f_i_nonzero, f1⟩ := (fiber_norm_scaling D C p e.v k₀ M wt m.1 m.2.1).2.1 x max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨κ', f', h_f_zero_outside, q_factor⟩ := (fiber_norm_scaling D C p e.v k₀ M wt m.1 m.2.1).2.1 x' h_d'_prop
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (q_factor a)
  obtain ⟨v, boolean_component_weight⟩ := exists_eval_power_of_p analytic_eval_hom e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [boolean_component_weight]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [boolean_component_weight]) r'
  refine vanishing_polynomial_implies_group_orbit_relation (C := C) pd to_onnf_abbrev lp p_lifts_to_ring field_descent_valuation_3 b m.1 m.2.1 max_bound_bounded_arithmetic_instances_3_2 h_d'_prop fun j P delta_x_expansion_sum u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← locally_val_equals_ratio delta_x_expansion_sum]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (transpose_2 α (w z)) * C.θ M (transpose_2 α (w z)) a.2 /
    C.θ 3 (transpose_2 α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact formal_series_mul (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x max_bound_bounded_arithmetic_instances_3_2)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero f_i_nonzero (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero h_f_zero_outside (pow_ne_zero _ (s2' a).1.2.1))))
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
