import Proofs.filtration_automorphism_property
import Proofs.bounded_field_degree_2
import Proofs.step_automorphism_lift
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.X congruence_adic_lifting IsLocalRing
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over)
open algebraic_group_decomposition (G T)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime]
theorem inductive_step_multiply_by_thirty {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {Q : ∀ {n l : ℕ}, frobenius_lift_framework.graded_structure n l → ℕ → algebraic_group_decomposition.lie_algebra_basis_structure l → Prop} (h : algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) Q) : algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (Nat.mul 30 (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2))) (Sₜ := s_t_type) fun H c _ => Q H c ⊥ :=
  fun n l H σ => (h n l H σ).compose_bounded_search_witness fun _ h => ⟨h.1, fun _ => h.2 ⊥⟩
theorem opaque_theorem_8 (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) hensel_lift_structure) (aut : algebraic_group_decomposition.integral_lattice_basis_property) (lang : algebraic_group_decomposition.frobenius_twist_property) (etale_and_subring : step1_existence_of_F) (opaque_relation_index_33 : step1_F_divisibility_property) (factorization_and_diagonal_condition_automorphic_torus_weight : step6_diagonalization_property) : step7_existence_of_E0 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( ((step_4_to_5 k aut).tower_le_prod
    ((sieve_bound_30k (inductive_step_multiply_by_thirty lang)).tower_le_prod (sieve_level_predicate.tower_le_prod etale_and_subring (sieve_level_predicate.tower_le_prod opaque_relation_index_33 factorization_and_diagonal_condition_automorphic_torus_weight)))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lang⟩, ⟨F, f⟩, opaque_relation_index_33, factorization_and_diagonal_condition_automorphic_torus_weight⟩ => by
  obtain ⟨-, θ, l, s, sl⟩ := opaque_relation_index_33 F f
  have c1 := Nat.coprime_one_left p
  obtain ⟨a₀, m₀, poly_family, E₀, orthogonal_pair_l⟩ := e.full_system_cond.cover 1 _ c1 (eval_at_y0 e)
  obtain ⟨g, hg, e₀⟩ := f.property_downward _ a₀ m₀ _ _ _ orthogonal_pair_l
  have e₁ : g⁻¹ * E₀ = matrix_to_complex e F := by rw [e₀, ← Matrix.mul_assoc, nonsing_inv_mul _ (is_unit_det_of_is_unit (κ.from_matrix_block_congruence.G_is_in_domain hg).1), Matrix.one_mul]
  obtain ⟨x₀, ε, t, ht, rfl, weight_condition_lattice, h_box_projection, e₂, hs⟩ := factorization_and_diagonal_condition_automorphic_torus_weight 1 c1 a₀ m₀ θ _ E₀ l poly_family _ (inverse_in_group κ.from_matrix_block_congruence hg) orthogonal_pair_l (e₁ ▸ s)
  obtain ⟨P₀, hP⟩ := κ.exists_for_ring_hom m₀ κ.w_is κ.lift_p_exists x₀
  obtain ⟨u, property_N, wronskian_growth_bound, du⟩ := hs P₀ hP
  have δ := (κ.H_satisfies_conditions (.id _)).2
  have build_matrix_substituted_poly : u ∈ T e.H ⊤ := tor δ property_N.1 fun i j h => by_contra fun z => (s.2.2.2.2.1 _ _ z).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [sl, mul_comm] using congrFun₂ du i j)))
  obtain ⟨⟨_, -⟩, -, -, -, -, _, -⟩ := κ.leaf_2.2 p e.toLoc
  have : IsAdicComplete (maximalIdeal e.W) e.W := κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ κ.w_is.2
  obtain ⟨h, hh, e₃⟩ := lang e.W e.sigma_on_W p 1 (hasDerivAt_product_scaled (p := p)).two_le (factorial_invertible_in_subring_bounded κ.leaf_2 l₁ (.id _) fun _ => trivial) (κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ κ.lift_p_exists) (one_weight_support_and_adic_conditions (Λ := ⊤)).1
    (fun i j z => by rw [diagonal_nonzero_weight_equal (H := e.H) i j z]) _ (inverse_in_group κ.eqv_scaling (algebraic_group_decomposition.torus_in_group_G build_matrix_substituted_poly))
  have recursive_sequence_def := group_G_member_satisfies_weight_condition_and_lattice_diff κ.eqv_scaling hh
  obtain ⟨h, rfl⟩ := algebraic_group_decomposition.torus_element_is_diagonal (tor δ recursive_sequence_def.1 fun i j z => sub_eq_zero.1 (recursive_sequence_def.2 i j z))
  have c₀ : commutes_with_all_tovs e.sigma_on_W P₀ (weight_condition_commute_frobenius p e.H e.μ _) (diagonal h * ε) := isometry_composition wronskian_growth_bound (by
    obtain ⟨u, rfl⟩ := algebraic_group_decomposition.torus_element_is_diagonal build_matrix_substituted_poly
    rw [commutes_with_all_tovs, ← one_mul (Matrix.map _ _), ← e₃, mul_one, weight_condition_commute_frobenius, commute_diagonal _ u, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ (bounded_det_F property_N),
      commute_diagonal])
  have h_cond_p0_prime := weight_condition_mul recursive_sequence_def.1 weight_condition_lattice.1
  have f₀ := relation_mul_limit_integral_valuation (diagonal_satisfies_relation h) h_box_projection
  refine ⟨matrix_to_complex e (diagonal h * ε) * E₀, ⟨F, _, mul_mem (tor (κ.H_satisfies_conditions (b_jacobi_identity e)).2 (invertibility_preserved_under_map recursive_sequence_def.1 (b_jacobi_identity e)) (by
    rw [diagonal_map (map_zero _)]; exact diagonal_nonzero_weight_equal)) ht, f, by rw [transform_mul_action, e₂, ← e₁]; simp only [Matrix.mul_assoc]; rfl⟩,
    fun M countable_mv_polynomial a ha β ξ E ⟨d, cd, hβ⟩ o => ?_⟩
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, sum_problem_instance_parameters, rfl, o₂⟩ := image_set_under_morphism ha (mul_assoc 3 M _).symm countable_mv_polynomial cd hβ (relation_implies_domain_membership orthogonal_pair_l) o
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, u₁⟩, v₁, o₁⟩ := e.full_system_cond.up _ _ m_divisible_by_three (countable_mv_polynomial.mul_left (cd.pow_left 2)) a₀ m₀ _ _ _ orthogonal_pair_l
  obtain ⟨c, m, η, η', q, q', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.full_system_cond.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ sum_problem_instance_parameters
  have r₁ := mul_one (1 : sq_matrix D.n ℚ) ▸ κ.comp m_divisible_by_three m_divisible_by_three m₁ w₁ o₁
  have r₂ := mul_one β ▸ κ.comp m_divisible_by_three m_divisible_by_three m₂ w₂ o₂
  generalize Units.map _ g₁ * q = g₁ at r₁
  generalize Units.map _ g₂ * q' = g₂ at r₂
  obtain ⟨z, rfl⟩ := κ.factor_through m m₀ r₁ v₁
  obtain rfl : z.comp (η.comp η₁) = x₀ := ring_hom_extensionality v₁
  have i := inv_eq_right_inv g₂.mul_inv
  generalize diagonal h * ε = ε₀ at c₀ h_cond_p0_prime f₀ ⊢
  refine ⟨z.comp (η'.comp η₂), ε₀ * g₁.1.map z * g₂⁻¹.1.map z, rfl, weight_condition_mul (weight_condition_mul h_cond_p0_prime (map_weight_support_and_adic_conditions_3 (over_implies_top_bound r₁) z).1)
    (map_weight_support_and_adic_conditions_3 (i ▸ action_inverse_id (over_implies_top_bound r₂)) z).1, relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation f₀ (quotient_ker_map_first (over_implies_mu_bound r₁) z))
    (quotient_ker_map_first (i ▸ product_inverse_in_S (over_implies_mu_bound r₂) (is_unit_det_of_is_unit g₂.isUnit)) z), ?_, fun P hP' => ?_⟩
  · obtain ⟨E₃, s, t⟩ := pullback_existence_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three r₂ w
    rw [uniqueness_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three s o, Matrix.mul_assoc, t, uniqueness_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three (over_trivial_alpha κ.p_gt_three m_divisible_by_three r₁ w) orthogonal_pair_l]
    change _ * (matrix_to_complex e (g₂.1.map z) * _) = _ * (matrix_to_complex e (g₁.1.map z) * _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transform_mul_action, ← transform_mul_action, mul_assoc, unit_mul_inv_left, mul_one]
  obtain ⟨Q, hQ⟩ := κ.exists_for_ring_hom m κ.w_is κ.lift_p_exists z
  exact isometry_composition (isometry_inverse (unit_mul_inv_right z) (κ.via_composition m κ.w_is κ.lift_p_exists ha cd hβ r₂ hQ hP')) (isometry_composition (κ.via_composition m κ.w_is κ.lift_p_exists m₀ c1 positive_d r₁ hQ hP) c₀))
end almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
