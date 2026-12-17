import Proofs.property_transfer_ring_hom
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.lifting_approximation_properties
import Proofs.uniform_property_levels
import Proofs.frobenius_lift_compatibility
import Proofs.tower_positive_condition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open Lie (is_good_transform)
open frobenius_lift_framework (graded_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over renaming_disjoint_prop)
open Ideal (mem_span_singleton)
open almost_complex_lattice_automorphic.weight_decomposition_data (flat_mul_right)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {α β : sq_matrix D.n ℚ} {L L' N : ℕ}
  {a a' c : partition_data e L} {b : partition_data e L'} {κ κ' : sq_matrix D.n (contraction_like_map p)} {y y' : vec_2 D.n ℝ} {U V : p_ring e} {γ : gl_int D.n}
def unit_preservation_property_level5 : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, p_adic_complete_regular p A → Lift p φ →
  matrix_degree_bounded.Lift a ψ → lift_compatibility_condition e a φ x G → IsUnit (restricted_submatrix_determinant e.H e.μ G) → IsUnit (restricted_submatrix_determinant e.H e.μ ((e.Φ a ψ).map x))
theorem unit_preservation_holds (ty : hensel_lift_step2) (matrix_map_K_to_C : lift_consistency_property) : unit_preservation_property_level5 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 ty)) <| inductive_step_combine_two matrix_map_K_to_C <| base_case_30_times_one fun D C p _ e _ h3 _ matrix_map_K_to_C _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((matrix_map_K_to_C L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((matrix_map_K_to_C L a m).2 ψ l').1 A _ _ _ _ (almost_complex_lattice_automorphic.weight_decomposition_data.prime_span_self_condition hasDerivAt_product_scaled (by omega) pa) (almost_complex_lattice_automorphic.weight_decomposition_data.lift_ring_homomorphism_compat l l')).2 Y t).2.1
  refine isUnit_of_isUnit_mod_p_pow pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← map_commutes_with_special_element, ← map_commutes_with_special_element, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (project_onto_lie_g p A)) = (1 : sq_matrix _ A).map (Ideal.Quotient.mk (project_onto_lie_g p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl)
def unit_lift_isomorphism_property_level8 : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e _ => uniform_over_coprime e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, pair_nb_condition a N a' κ U x x' Γ → main_structure_valuation_subgroup_factorization a a' x x' Γ ∧
  ∀ φ, matrix_degree_bounded.Lift a' φ → IsUnit (restricted_submatrix_determinant e.H e.μ ((e.Φ a' φ).map x'))
theorem unit_lift_isomorphism_holds (w : loc_global_hypotheses) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (h : unit_preservation_property_level5) (matrix_map_K_to_C : lift_consistency_property) (fb : teichmuller_lift_step2) (cn : existence_and_uniqueness_of_lifts) (cm : compatibility_of_lifts_under_morphism_pade_approximation_main) (scaling_factor_existence : step7_existence_of_E0) : unit_lift_isomorphism_property_level8 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two h <| inductive_step_combine_two matrix_map_K_to_C <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 fb)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 cn)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 cm)) <| inductive_step_combine_two scaling_factor_existence <|
    base_case_30_times_one fun D C p _ e _ h3 _ ⟨E₀, scaling_factor_existence⟩ _ cm _ cn _ fb _ matrix_map_K_to_C _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := matrix_map_K_to_C _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := matrix_map_K_to_C _ a' m'
  obtain ⟨-, nat_poly_bound_growth_bound_predicates, -, card_le_g, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have h_out_component := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.sigma_on_W U (option_degree_weight w _) card_le_g
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, iterate_three_eq_compose, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', eta2_over_eta3_cubed, -⟩, analytic_zeta_polynomial_dependence_result⟩ := fb _ _ _ h_out_component U.S I.c.φ x' U.pad I.ok.1.pad.2
  have bounded_of_succ : U.is_clearable_by_scaling {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ strict_weight_vanishing e.H e.μ (G'.map z)} := F.bounded_of_succ.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, g_inverse_lipschitz, ⟨a1, a2, a3⟩, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := double_coset_image scaling_factor_existence c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => inclusion_map_injective_pade_approximation_main _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => inclusion_map_injective_pade_approximation_main _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.sigma_on_W (z.comp I.x) nat_poly_bound_growth_bound_predicates card_le_g
    have v := ((c2 0 I).2 _ _ z Z nat_poly_bound_growth_bound_predicates card_le_g q).1 (relation_transfer_via_unit a1.1 a2 (diagonal_satisfies_relation _) (a3 _ ⟨_, l₀, q⟩))
    have v' := card_le_two_pow_T _ ⟨_, l₁, hasse_deriv_transport_ring_hom eta2_over_eta3_cubed v⟩
    have := isometry_composition (isometry_composition (a3 _ ⟨_, l₀, hasse_deriv_transport_ring_hom g1 v⟩) (membership_under_construction (N := N) (ν := ν) hr)) (isometry_inverse bound_iterated.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (inclusion_map_injective_pade_approximation_main e.toLoc) g_inverse_lipschitz] at this
    refine ⟨?_, relation_transfer_via_unit bound_iterated.1 k_leq_R_bound (diagonal_satisfies_relation _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, choice_q_H_pi_bound, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, eta2_over_eta3_cubed⟩
    (unit_under_regular_and_weight_conditions (dot_product_bounded_by_one e.toapprox_condition_A) U.pad.1 (analytic_zeta_polynomial_dependence_result _ eta2_over_eta3_cubed).1 fun i j r => inverse_shift_cancels (option_degree_weight w _) shift_odd_indexed_linear_map bounded_of_succ fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, g_at_base, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := isometry_composition (isometry_inverse u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => hensel_lift_symmetry u (iterate_three_eq_compose _)) g1 (isometry_inverse u g2) φ z _ _ pb l g_at_base
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ h_out_component (fun i => flat_mul_right (hensel_lift_symmetry u (iterate_three_eq_compose _)) (F.fl _ _ _)) eta2_over_eta3_cubed
      (isometry_composition (isometry_inverse u g2) (matrix_equality_on_adic_open (option_degree_weight w _) shift_odd_indexed_linear_map bounded_of_succ fun _ _ o => o.1)) φ z _ _ pb l g_at_base ((k₁ _ choice_q_H_pi_bound).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (is_unit_det_of_is_unit u')] at this)
def over_relation_property_level8 : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} e _ => uniform_over_coprime e fun a => uniform_over_coprime e fun b => ∀ η g β, matroid_structure_entropy_decomposition_determinant_4 D p β → Over a b η g β → induces_etale_map_mod_p p η
theorem over_relation_holds (nb : proposition_param_7) (sp : proposition_param_6) : over_relation_property_level8 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two nb <| inductive_step_combine_two sp <| base_case_30_times_one fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let (.intro (b := _) _ ⟨⟨U, x, n, _⟩, _⟩) := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1)
theorem main_assembly (w : loc_global_hypotheses) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (twisted_eval_hom : p_henselian_dual_basis) (quarter_min : theta_functoriality) (matrix_map_K_to_C : lift_consistency_property) (embed_to_r_vector : level_2_base_change_property) (f1 : unit_lift_isomorphism_property_level8) (scaling_factor_existence : step7_existence_of_E0) (hc : step1_valuation_transfer_property) (etale_and_subring : over_relation_property_level8) (up : tower_positive_condition_at_parameter_two) : step9_adic_completeness_transfer := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two matrix_map_K_to_C <| inductive_step_combine_two embed_to_r_vector <| inductive_step_combine_two f1 <| inductive_step_combine_two scaling_factor_existence <| inductive_step_combine_two hc <| inductive_step_combine_two etale_and_subring <| inductive_step_combine_two up <|
    base_case_30_times_one fun D C p _ e _ h3 _ up _ etale_and_subring _ hc _ ⟨E₀, scaling_factor_existence⟩ _ f1 _ embed_to_r_vector _ matrix_map_K_to_C M countable_mv_polynomial a m a' m' N κ U x x' Γ F => by
  have P := property_transfer_via_U_j w shift_odd_indexed_linear_map F.bounded_of_succ
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((embed_to_r_vector _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M countable_mv_polynomial a m a' m' N κ U x x' Γ F).1, (f1 M countable_mv_polynomial a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M countable_mv_polynomial a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w shift_odd_indexed_linear_map twisted_eval_hom,
    fun b graded_alg_hom_iterated c map_ofReal_formula γ k η g η' g' o o' A _ z ζ action_preserves_C int_weight_to_lie => ?_⟩
  · rw [← u, ← valuation_commutes_with_ring_hom, inverse_shift_cancels (option_degree_weight w _) shift_odd_indexed_linear_map F.bounded_of_succ (g := 0) fun v s ⟨α, y, o, t⟩ => inclusion_map_injective_pade_approximation_main _ ((valuation_commutes_with_ring_hom (e.ι.comp v) _ _ _ _ f).trans (by
      rw [inclusion_comp_simplification s, h α y _ _ _ (double_coset_image scaling_factor_existence countable_mv_polynomial m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, h_g3_fixed, h4⟩ := quarter_min p _ _ U.S η hasDerivAt_product_scaled ⟨c.list_to_fin_function, c.exists_compl_x⟩ (etale_and_subring M countable_mv_polynomial c map_ofReal_formula M countable_mv_polynomial a' m' η g 1 base_case_property_pade_approximation_main o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ action_preserves_C int_weight_to_lie
  have hm : parabolic_automorphism_structure U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w shift_odd_indexed_linear_map twisted_eval_hom hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := matrix_map_K_to_C _ c map_ofReal_formula
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, h_g3_fixed, ?_⟩
  rw [← h_g3_fixed] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, inv_map_ring_hom (is_unit_det_of_is_unit g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.bounded_of_succ.mono fun s _ ⟨α, r, q, t⟩ => ⟨int_vec_to_rat γ * α, r, membership_preserved_under_gamma_action k q, ?_⟩, fun φ φ' d => flat_mul_right (flat_mul_right (F'.fl φ (.id _) d)
    (hensel_lift_symmetry u (under_ring_homomorphism (k₀ _ l₀).1 o h1 y φ₀ _ d))) (under_ring_homomorphism (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c map_ofReal_formula η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine transfer_over_coprime h3 l k o' (compose_over_data h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (is_unit_det_of_is_unit u), Matrix.map_mul] at t)
theorem final_consequence (w : loc_global_hypotheses) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (theta_specialization : step9_adic_completeness_transfer) (on : step26_uniqueness_up_to_scalar) : step27_transition_ratio_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two theta_specialization <| inductive_step_combine_two on <|
    base_case_30_times_one fun D C p _ e _ h3 _ on _ theta_specialization M countable_mv_polynomial a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine property_transfer_via_U_j w shift_odd_indexed_linear_map (F₁.bounded_of_succ.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (theta_specialization M countable_mv_polynomial a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (inclusion_comp_simplification s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, one_le_I_one, -, -, -, n0_mul_pow_three_le_no⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := existence_of_scaling_element_pade_approximation_main (fun _ => modular_set_implies_condition k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [unique_idempotent_eigenvalue_bounds h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨equivalence_mod_three l k₁ t, M, countable_mv_polynomial, a, m, a₁, m₁, U, x, x₁, _, F₁.congr_pred (relation_M_symmetric t2), z, s, relation_invariant_under_field_extension (relation_M_symmetric t2) t⟩
    ⟨equivalence_mod_three l k₂ t₂, M, countable_mv_polynomial, a, m, a₂, m₂, U, x, x₂, _, F₂.congr_pred (relation_M_symmetric s2), z, s, relation_invariant_under_field_extension (relation_M_symmetric s2) t₂⟩
    M countable_mv_polynomial a₁ m₁ M countable_mv_polynomial a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [hom_composition_action, invariance_under_factorization one_le_I_one n0_mul_pow_three_le_no] at v₂
  refine ⟨int_vec_to_rat γ, _, antitone_relation_membership cd hb' k, unit_for k, ?_, E₁, E₂, invariance_under_factorization one_le_I_one n0_mul_pow_three_le_no ▸ v₁, v₂, ?_⟩
  · have := rel_mul_right (integral_iff_unit_everywhere.1 k₁.2.2) (relation_M_transitive (rel_mul_left (fun _ => base_element_satisfies_condition γ) (relation_M_symmetric t2)) (map_preserves_multiplication_p_adic_valuation_galois_2 (p := p) (int_vec_to_rat γ) α ▸ s2))
    rwa [mul_assoc, right_inverse_in_units_set h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : symplectic_change_of_basis e => z * le_pow_base_bound α⁻¹) w₂
    simp only [mul_integral_extension_automorphism_4, Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end almost_complex_lattice_automorphic.pade_approximation_main
