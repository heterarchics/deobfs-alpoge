import Proofs.ackermann_height_bound
set_option autoImplicit false

open bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds theta_abelian_variety_heights.P.module_height_ackermann_bounds
open scoped ENNReal NNReal Classical

theorem theta_abelian_variety_heights.P.dual_main_result_2 (height_logheight_formula_instance : theta_abelian_variety_heights.height_bound_dual_implication) (am : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_matrix_condition) (units_map_matrix : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_theta_function_lattice) (sh : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_action_pairing) (coordinate_cell : bounded_height_framework_2.gaussian_theta_transformations.Dual.isometry_and_asymptotics) (al : bounded_height_framework_2.gaussian_theta_transformations.Dual.germ_adjoin_finite_dim)
    (a_anticommutes_with_b : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_field_transfer) (sl : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_valuation_bounds) (cl : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_map_properties) (cp : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_height_comparison) (relation_compose : bounded_height_framework_2.gaussian_theta_transformations.Dual.adjoin_map_transfer) (drop_prefix_x : bounded_height_framework_2.gaussian_theta_transformations.Dual.polynomial_ideal_vanishing)
    (galois_topology_filter : bounded_height_framework_2.gaussian_theta_transformations.Dual.witt_vector_poly_eval) (tag_of : theta_abelian_variety_heights.P.module_height_ackermann_bounds.chain_threshold_structure) : theta_abelian_variety_heights.omega_property_condition := by
  obtain ⟨R, M₂, C₂, sum_is_type_fn, hR⟩ := tag_of
  intro K _ A m c s g_at_base H derivation_ideal_power ω reg
  obtain ⟨cross_ratio_field, is_valuation_weight_element, reduction_structure_residue_map_module_structure, obtain_divisibility⟩ := hR A.dim
  have sc_iterate_predicate : ((C₂ (8 * A.dim) (R A.dim) + 1 : ℕ) : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_le.2 (sigma_tendsto_at_top g_at_base obtain_divisibility)
  clear obtain_divisibility hR
  generalize ack 31 A.dim = B at sc_iterate_predicate ⊢
  have nb := height_logheight_formula_instance _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum _ H cross_ratio_field is_valuation_weight_element derivation_ideal_power
  letI : Algebra dual_algebraic_closure_Q ℂ := s.e.toAlgebra
  have g1 : 0 < A.dim := Nat.pos_of_ne_zero g_at_base
  have pt_second_component : is_admissible_theta s.X.Ω := am _ _ _ s.ε _ s.X.ex_mem_degree_sum
  have scaled_height : is_admissible_theta s.W := am _ _ _ s.ε _ s.ex_mem_degree_sum
  obtain ⟨n, u, n0, hu, hk⟩ := units_map_matrix K s.M A s.ε _ s.X s.π s.un.sc_iterate_predicate
  obtain ⟨T, hT⟩ := sh _ s.l s.X.Ω s.W s.π.ker s.φ u.ker s.X.ex_mem_degree_sum.sg s.un.sg s.un.iso s.un.mvpoly_eq_sum_monomials_from_support s.shear_map hu.low hk
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, d, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg, pair_five_eq_inv, d0, bounded_isotropic_set_cardinality, ackermann_7_realization⟩ := galois_topology_filter _ n _ cross_ratio_field K A _ _ u s.W T g1 n0 is_valuation_weight_element pt_second_component scaled_height hu hT
  obtain ⟨L, _, _, b, y, F', _, _, ρ, ψ', t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion, relation_implies_algebraicity_lie_lattice_entry_bounds, -⟩ := drop_prefix_x _ _ cross_ratio_field s.W is_valuation_weight_element scaled_height Ψ x' pair_three_eq_mul (Nat.mul_pos (by omega) g1) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ', rfl⟩ := relation_implies_algebraicity_lie_lattice_entry_bounds (Finset.mem_insert_self _ _)
  choose z hz using fun j => relation_implies_algebraicity_lie_lattice_entry_bounds (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ j)))
  obtain rfl : ψ' ∘ z = x₁ := funext hz
  obtain ⟨⟨m', rfl, e⟩, -⟩ := (al L _ _).2 φ' z ((a_anticommutes_with_b L _ Ψ b ψ' height_decrease_and_nor_bound_conclusion _ φ' z).1.2 pair_four_eq_neg.1) fun h => pair_four_eq_neg.2.1 (by rw [h, map_zero])
  obtain rfl : (fun j => (m'.coord j).1) = z := funext e
  have a' := (galois_sum_norm_bound al a_anticommutes_with_b height_decrease_and_nor_bound_conclusion m').2
  have r' : m'.analytic_extension_into_cone := fun σ => by
    obtain ⟨τ, rfl⟩ := (sl L b).2.2.1 σ
    rw [← a']
    exact pair_four_eq_neg.2.2 τ
  have pointwise_subset_of_family_eq := (sum_is_type_fn _).2 _ cross_ratio_field reduction_structure_residue_map_module_structure s.W scaled_height.1 L _ y t1 t2 bound_on_bind_one_pow_height_bound_parameters F' ρ symplectic_action_implies_matrix_en m' r' (relation_compose L _ Ψ b ψ' height_decrease_and_nor_bound_conclusion _ m' pair_five_eq_inv)
  have hb := nb L _ y t1
  have h0 : 0 ≤ 2 * Height.logHeight y / Module.finrank ℚ L := div_nonneg (mul_nonneg zero_le_two (Height.logHeight_nonneg y)) (Nat.cast_nonneg _)
  obtain ⟨h_theta_bound_5, h_theta_bound_2⟩ := galois_sum_norm_bound al a_anticommutes_with_b nat_index_eq ω
  have n1 : ψ ω.coeff ≠ 0 := (map_ne_zero ψ).2 (linear_bound_13b_plus_1 ω)
  obtain ⟨f, integer_valued_index_function⟩ := (pair_two_eq_add.2.2 _ _).1 ⟨h_theta_bound_5, n1, fun σ => by rw [h_theta_bound_2]; exact reg _⟩
  have rat_seq_from_element := fun σ => (h_theta_bound_2 σ).symm.trans ((pair_two_eq_add.2.2 _ _).2 f h_theta_bound_5 n1 integer_valued_index_function σ)
  have pair_zero_eq_eq : f ≠ 0 := fun h => (reg _).1.ne' ((rat_seq_from_element s.e).trans (by rw [h]; simp))
  refine mono ?_ (cp K _ F _ ψ nat_index_eq L _ Ψ b ψ' height_decrease_and_nor_bound_conclusion _ _ 8 ω m' (f ^ 8 * d) _ (by omega) (mul_ne_zero (pow_ne_zero _ pair_zero_eq_eq) d0) reg r'
    (relation_compose K _ F _ ψ nat_index_eq _ ω (cl.1 F F (AlgHom.id _ _) _ φ₀ x₀ _ _ f pair_two_eq_add.2.1 integer_valued_index_function)) (fun p => ?_) (fun σ => ?_) pointwise_subset_of_family_eq)
  · push_cast at sc_iterate_predicate ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (C₂ (8 * A.dim) (R A.dim))]
  · have e1 : dual_supremum_level p (ψ ω.coeff) (fun j => ψ (ω.coord j)) = p.v f * dual_supremum_level p φ₀ x₀ :=
      Eq.trans (by simp only [dual_supremum_level, integer_valued_index_function]) ((coordinate_cell F F p _ φ₀ x₀).1 f pair_zero_eq_eq)
    rw [e1, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_assoc]
    exact mul_le_mul' le_rfl (bounded_isotropic_set_cardinality p)
  · rw [rat_seq_from_element, ← a', map_mul, map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_pow, mul_assoc, pow_right_comm]
    exact mul_le_mul' le_rfl (ackermann_7_realization σ)
