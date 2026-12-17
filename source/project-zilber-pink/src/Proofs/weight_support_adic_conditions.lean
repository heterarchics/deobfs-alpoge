import Proofs.opaque_hypothesis_conclusion
import Proofs.bounded_field_degree_2
import Proofs.relation_transport_factorization
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix X MvPowerSeries
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)
set_option maxHeartbeats 1000000 in
theorem implies_weight_support_and_adic_conditions (unit_shift_lemma : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 10)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e => main_inductive_structure_p_adic_valuation_galois_2 e → good_point_structure_sieve_and_relation_foundation e) (local_ring_membership_result : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) local_ring_group_membership_condition) (combine_tori : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) valuation_subring) (coherence_axiom_holds : strong_equivalence_and_integral_property) (fixed_point_neighborhood_convergence : hensel_lifting_etale) (frobenius_lift_existence_and_uniqueness : lifting_property_level_4_top) : level_15_uniform_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.uniform_property_quantifier_p_adic_valuation_galois_2.up (
  (unit_shift_lemma.tower_le_prod (local_ring_membership_result.tower_le_prod (combine_tori.tower_le_prod (sieve_level_predicate.tower_le_prod coherence_axiom_holds (sieve_bound_loc_30k frobenius_lift_existence_and_uniqueness))))).mono fun {_ _ p _} e ⟨J, local_ring_membership_result, combine_tori, coherence_axiom_holds, _, frobenius_lift_existence_and_uniqueness⟩ r ok N 𝔞 P partial_sum_mul_element m M c a ha x E₀ o => by
  replace J := J ok
  obtain ⟨pr, w, -⟩ := J.trivial_implication_to r N 𝔞
  obtain ⟨x₀, k₀, e0, O, F₀⟩ := J.existence_of_decomposition_group_congruence_and_maximal_ideal partial_sum_mul_element w m c ha o
  obtain rfl := ring_hom_injective_via_comp e0
  obtain ⟨⟨f, k⟩, ⟨F, rfl, rfl⟩, -⟩ := J.bounded_iff_threshold ha (r := r) pr.wn.1 F₀
  obtain ⟨matrix_right_inverse, matrix_left_inverse, G₁, ⟨φ₀, l₀, b⟩, q⟩ := characterization_of_G_property.1 F
  obtain ⟨_, _, _, -, -, -, -, -, n, n'⟩ := 𝔞.ok
  have a0 := map_weight_support_and_adic_conditions_3 matrix_right_inverse constantCoeff
  have g_at_base : k.map constantCoeff ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := combine_tori _ a0.1 (by
    obtain ⟨k₁, -, -, mul_height_exp_bound_algebraic_dependence_transfer_3, c₃, z, t, -⟩ := partial_sum_mul_element
    obtain ⟨E₁, o₁, e₁⟩ := implies_existence_sieve_and_relation_foundation J.p_gt_three t m
    obtain ⟨E₂, o₂, e₂⟩ := O
    obtain ⟨g, entropy_bound_m, rfl⟩ := e.full_system_cond.property_downward _ _ a ha c₃ t.1 _ _ _ _ _ _ o₂ o₁
    refine J.right_division_in_group (e.w.V.subtype.comp e.ι) (group_map_ring_hom_preserves_membership e.K.subtype iterate_R_ge_two (fun _ _ => trivial) w.1) ?_
    exact (degree_bound_smul _ _ _).symm.trans (lift_factorization_existence o₂ (e₂.symm.trans (e₁.trans (Matrix.mul_assoc _ _ _).symm))) ▸
      mul_mem (group_map_ring_hom_preserves_membership e.K.subtype iterate_R_ge_two (fun _ _ => trivial) mul_height_exp_bound_algebraic_dependence_transfer_3) entropy_bound_m)
  have g1 : k ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
    rw [← nonsing_inv_mul_cancel_right _ k (bounded_det_F (map_weight_support_and_adic_conditions_3 a0 C))]
    refine mul_mem (local_ring_membership_result _ C _ (bounded_mul_F matrix_right_inverse (action_inverse_id (map_weight_support_and_adic_conditions_3 a0 C))) fun i j u => ?_) (group_map_ring_hom_preserves_membership (A' := ⊤) (C : e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (J.iterated_power_tower_bounded_height_finiteness (.id _)) (fun _ _ => trivial) g_at_base)
    have : (k * ((k.map constantCoeff).map C)⁻¹ - 1).map constantCoeff = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← inv_map_ring_hom (bounded_det_F a0), Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero]
      exact mul_nonsing_inv _ (bounded_det_F a0)
    exact not_isUnit_zero ((congrArg IsUnit (congrFun₂ this i j)).mp (u.map constantCoeff))
  have := (J.leaf_2.2 p e.toLoc).2.2.2.2.2.1
  have unit_submodule_one : lift_compatibility_condition e a r.φ _ _ := ⟨φ₀, l₀, hasse_deriv_transport_ring_hom b r.ι r.nat_poly_bound_growth_bound_predicates.2.1⟩
  obtain ⟨a', ha', κ, splitting_field_prop, x', g, G₂, fin_sum_inclusion, component_x, s, ⟨φ₁, l₁, b'⟩, q'⟩ := ok.existence_of_theta _ (c.pow_left 2) a ha _ _ _ (local_ring_lift_condition r) _ r.ρ N _ _ (𝔞.G'.map r.ι)
    ((𝔞.Γ * k).map r.ι) r.res.1 r.res.2.1 (J.probability_x ha o (J.prime_span_is_prime r.local_ring_lift_condition.1) reflexivity_of_relation) (fun v => (r.res.2.2.2 _).2 ⟨f v, by simp⟩) unit_submodule_one
    (is_unit_transfer_under_evaluation (wt_mu_dot_product_bound _) r.local_ring_lift_condition.1 (phi_galois_ring_map_compat q r.ι r.nat_poly_bound_growth_bound_predicates.2.1) (J.implies_group_congruence_and_maximal_ideal_3 ha r.local_ring_lift_condition.1 r.local_ring_lift_condition.2.1 unit_submodule_one) (bounded_det_F (map_weight_support_and_adic_conditions_3 matrix_right_inverse _)) (quotient_ker_map_first matrix_left_inverse _)
      (by rw [evaluation_commutes_with_map_sieve_and_relation_foundation]; exact unit_of_not_dvd_O n)) (map_preservation_p_adic_approximation_main_3 pr.wn.2 _) (by rw [evaluation_commutes_with_map_sieve_and_relation_foundation]; exact unit_of_not_dvd_O n')
    (ring_hom_map_sieve_and_relation_foundation (additive_sieve_and_relation_foundation (J.congruence_pair_from_group_element local_ring_membership_result (J.membership_in_top coherence_axiom_holds partial_sum_mul_element)).1 (unit_two_implies_congruence_zero (J.iterated_power_tower_bounded_height_finiteness C) g1)) _) (phi_galois_ring_map_compat (sandwich_mul_distrib q pr.mapped_G_satisfies_condition) r.ι r.nat_poly_bound_growth_bound_predicates.2.1)
  rw [← exponent_q_P, ← matrix_construction_map_ring_hom r.nat_poly_bound_growth_bound_predicates.2.1, construction_scales_with_coset q] at s
  rw [← map_pow_commutes_with_ring_hom r.nat_poly_bound_growth_bound_predicates.2.1] at q'
  obtain ⟨al, h_is_algebraic_6⟩ := ok.alg _ (c.pow_left 2) a ha _ _ _ (local_ring_lift_condition r) N a' ha' κ _ _ _ (strong_implies_weak_valuation_condition r.local_ring_lift_condition.1 s)
  have := galois_root_adjoin.affine_set r
  have le : (r.ι.comp f).range ⊔ (r.ι.comp C).range ≤ r.ι.range := sup_le (fun _ ⟨_, e⟩ => ⟨_, e⟩) fun _ ⟨_, e⟩ => ⟨_, e⟩
  have up : ∀ v, IsAlgebraic ↥((r.ι.comp f).range ⊔ (r.ι.comp C).range) v → IsAlgebraic r.ι.range v := fun v h =>
    h.ringHom_of_comp_eq (Subring.inclusion le) (RingHom.id r.O)
      (Subring.inclusion_injective _) rfl
  obtain ⟨Γ', hΓ⟩ := (additive_weight_support_and_adic_conditions ((J.h_mu_property J.pS).pair_doubling_exponent pr).up (zero_case_weight_support_and_adic_conditions matrix_right_inverse)).2.1
  obtain ⟨f', k', F', t⟩ := frobenius_lift_existence_and_uniqueness r _ _ _ x' G₂ _ g (modulus_exponent_shifted.lift_trivial_congruence e ha' l₁) (fixed_point_neighborhood_convergence p _ _ a'.t ⟨a'.list_to_fin_function, a'.exists_compl_x⟩ a'.etale_and_subring) fin_sum_inclusion (fun i => up _ (al i))
    (fun i j => IsAlgebraic.of_smul (y := (p : r.ι.range) ^ (2 * (2 * N + 0))) (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ fun z =>
      r.local_ring_lift_condition.1.1.ne_zero (congrArg Subtype.val z))) (by
      have e1 : (g * (exponent_q_P r.φ₁ 𝔞.G 𝔞.Γ N * k).map r.ι * Γ'.map r.ι) i j = (p : r.O) ^ (2 * (2 * N + 0)) * g i j := by
        rw [mul_assoc, ← Matrix.map_mul, hΓ]
        simp [mul_apply, one_apply, apply_ite r.ι, mul_comm]
      exact (congrArg (IsAlgebraic r.ι.range) e1).mp (sum_mem fun l _ => mul_mem (up _ (h_is_algebraic_6 i l)) (isAlgebraic_algebraMap (⟨_, Γ' l j, rfl⟩ : r.ι.range)) :
        ∑ l, _ * r.ι (Γ' l j) ∈ Subalgebra.algebraicClosure r.ι.range r.O))) component_x
    (map_preservation_p_adic_approximation_main_3 pr.wn.2 _) b' q'
  have span_of_algebra_map_image : composed_joint_approximation a a' r N κ f f' (k'⁻¹ * exponent_q_P r.φ₁ 𝔞.G 𝔞.Γ N * k) := ⟨x', _, good_matrix_ideal_congruence t, by
    rwa [mul_assoc, ← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det_F F'.1)]⟩
  obtain ⟨d, i, I, π, R⟩ := J.gamma_existence_2 r N 𝔞
  obtain ⟨z, Y, lifting_with_ring_hom, -, -, tr⟩ := R.valuation_pair_lex_order _ (c.pow_left 2) a ha a' ha' κ f f' k k' _ _ span_of_algebra_map_image F ⟨φ₁, l₁, F'⟩
  obtain ⟨t₀, ev, boolean_component_weight⟩ := R.ex
  obtain ⟨α, y, -, -, _, E', -, o', -⟩ := tr t₀ ev boolean_component_weight
  obtain ⟨y', E'', h_compat_residue⟩ := a'.ex _ (e.ι.comp (constantCoeff.comp f')) _ _ o' fun v h =>
    (DFunLike.congr_fun (R.ev t₀ ev boolean_component_weight).2.1 _).symm.trans (congrArg ev ((congrArg i (J.lift_to_step_function ha' h).symm).trans (J.ring_hom_agreement_on_vanishing_elements ha' R.pd lifting_with_ring_hom h)))
  exact ⟨a', _, ⟨y', κ * P.a, _⟩, ha, ha', m, K.modular_set_mul_closed splitting_field_prop m, f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨⟨φ₁, l₁, F'⟩, E'', h_compat_residue, rfl⟩, by
    rwa [mul_assoc, K.right_inverse_in_units_set J.p_gt_three m.1, mul_one]⟩)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
