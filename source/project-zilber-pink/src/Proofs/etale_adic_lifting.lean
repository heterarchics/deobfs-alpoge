import Proofs.lifting_property_main
import Proofs.bounded_field_degree_2
import Proofs.hensel_lift_consistency
import Proofs.unit_lift_preservation
import Proofs.unit_group_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic MvPowerSeries
open Lie (is_good_transform)
open Ideal (mem_span_singleton)
def main_prop_statement_etale_adic_lifting : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 23)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e _ => ∀ N, uniform_lift_property e (4 * N + 1) fun {L a U _} I =>
  (∀ ψ, matrix_degree_bounded.Lift a ψ → IsUnit (restricted_submatrix_determinant e.H e.μ ((e.Φ a ψ).map I.x))) ∧ ∀ n ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' g θ,
    is_good_transform e.H.L g → lifting_condition_etale_adic_lifting N a' κ (z.comp I.x) x' (g * n * I.e.map z) → U.root_system_parameters z θ → ∃ y, ∃ k : sq_matrix e.s.N (filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e.s.m e.W), constantCoeff.comp y = x' ∧ k.map constantCoeff = g ∧
      is_good_transform e.H.L k ∧ strict_weight_vanishing e.H e.μ (k * n.map C * I.e.map θ) ∧ filtration_structure_filtration_weight_decomposition a a' (θ.comp I.x) y (k * n.map C * I.e.map θ)
theorem main_prop_holds_etale_adic_lifting (w : loc_global_hypotheses) (embed_to_r_vector : power_series_ring_properties) (twisted_eval_hom : p_henselian_dual_basis) (lifting_with_ring_hom : unit_group_invertibility_property) (h : unit_preservation_property_level5) (matrix_map_K_to_C : lift_consistency_property) (fb : teichmuller_lift_step2) (cm : compatibility_of_lifts_under_morphism_pade_approximation_main) (lw : factorization_and_approximation_property) (eval_theta : power_series_lift_step4) (nb : derivation_extension_step3) (ty : hensel_lift_step2)
    (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (scaling_factor_existence : step7_existence_of_E0) : main_prop_statement_etale_adic_lifting := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two (strengthen_to_pade_approximation_main_2 lifting_with_ring_hom) <| inductive_step_combine_two h <| inductive_step_combine_two matrix_map_K_to_C <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 fb)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 cm)) <|
    inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 lw)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 eval_theta)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 nb)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 (modulus_exponent_shifted.tale_main_theorem ty nat gl_int_to_matrix_R))) <| inductive_step_combine_two scaling_factor_existence <|
    base_case_30_times_one fun D C p _ e _ h3 _ ⟨E₀, scaling_factor_existence⟩ _ K _ nb _ eval_theta _ lw _ cm _ fb _ matrix_map_K_to_C _ h _ lifting_with_ring_hom N M c a m U φ I l _ => by
  obtain ⟨-, nat_poly_bound_growth_bound_predicates, -, card_le_g, -⟩ := w.2 p e.toLoc
  have ok := ((matrix_map_K_to_C _ a m).2 _ l).1
  obtain ⟨⟨⟨u, property_N⟩, -⟩, algebraic_extension_formally_etale, iterate_three_eq_compose, G, relation_implies_approximation_property, g2⟩ := I.fr
  refine ⟨fun ψ k => ?_, fun n hn a' m' κ z x' g θ component_x ⟨α, y, o, t⟩ ⟨x1, c0_prime_bound, _⟩ => ?_⟩
  · obtain ⟨v, v1, -, v2⟩ := I.ok.2.2
    exact h _ a m _ _ _ G ψ U.pad I.ok.1.pad.2 k ⟨φ, l, relation_implies_approximation_property⟩ (unit_under_regular_and_weight_conditions (dot_product_bounded_by_one e.toapprox_condition_A) U.pad.1
      ((fb _ _ _ ok _ _ _ U.pad I.ok.1.pad.2).2 G relation_implies_approximation_property).1 (relation_transfer_via_unit u algebraic_extension_formally_etale (v2 ▸ relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) fun i j q => by_contra fun r =>
        q.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (v1.2 i j r).2))) g2))
  subst c0_prime_bound
  obtain ⟨⟨φ', l'⟩, k'⟩ := matrix_map_K_to_C _ a' m'
  have h_out_component := (k' _ l').1
  obtain ⟨⟨ψ, pl, -⟩, p_lifts_to_ring, pd, -⟩ := embed_to_r_vector p e.s.m e.W e.sigma_on_W hasDerivAt_product_scaled nat_poly_bound_growth_bound_predicates card_le_g
  replace p_lifts_to_ring := p_lifts_to_ring ψ pl
  have cc := constant_coeff_comp_commute embed_to_r_vector hasDerivAt_product_scaled pl
  obtain ⟨⟨Gc, gc, -⟩, -⟩ := fb _ _ _ I.ok.1 _ ψ θ pd p_lifts_to_ring
  obtain ⟨⟨apply_martingale_transform, ga, -⟩, -⟩ := fb _ _ _ ok _ ψ (θ.comp I.x) pd p_lifts_to_ring
  obtain ⟨⟨G₀, g_at_base, -⟩, -⟩ := fb _ _ _ h_out_component _ e.sigma_on_W x' nat_poly_bound_growth_bound_predicates card_le_g
  have c1 := cm _ _ _ I.ok.1 _ _ _ _ ⊤ I.x I.e⁻¹ G ok (fun i => hensel_lift_symmetry u (iterate_three_eq_compose _)) relation_implies_approximation_property (isometry_inverse u g2) ψ θ Gc apply_martingale_transform pd p_lifts_to_ring gc ga
  have ae := map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R ⟨u, property_N⟩) θ
  rw [inv_map_ring_hom (is_unit_det_of_is_unit u)] at c1
  replace c1 := isometry_inverse (action_inverse_id ae).1.1 c1
  rw [nonsing_inv_nonsing_inv _ (bounded_det_F ae)] at c1
  obtain ⟨G', wn, c2⟩ := (lw _ _ _ ok _ rfl _ U (option_degree_weight w _) card_le_g _ I _ ψ θ Gc pd p_lifts_to_ring gc).2 N (Nat.lt_succ_self _) n hn
  rw [x1] at c2
  replace c2 := isometry_composition c1 c2
  obtain ⟨un, fn⟩ := lifting_with_ring_hom.2.2 N n hn
  have representation_data_extension := additive_weight_support_and_adic_conditions un (zero_case_weight_support_and_adic_conditions (map_weight_support_and_adic_conditions_3 ae constantCoeff))
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, g_inverse_lipschitz, ⟨a1, a2, a3⟩, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := double_coset_image scaling_factor_existence c m m' o t
  obtain rfl : constantCoeff.comp (θ.comp I.x) = x₀ := RingHom.ext fun f => inclusion_map_injective_pade_approximation_main _ (DFunLike.congr_fun e1 f)
  obtain rfl : x' = x₁ := RingHom.ext fun f => inclusion_map_injective_pade_approximation_main _ (DFunLike.congr_fun e2 f)
  replace g_inverse_lipschitz : g * (n * (I.e.map θ).map constantCoeff) = _ := (mul_assoc _ _ _).symm.trans (Matrix.map_injective (inclusion_map_injective_pade_approximation_main e.toLoc) g_inverse_lipschitz)
  have abs_le_one_cases := isometry_composition (isometry_composition (a3 _ ⟨_, l, hasse_deriv_transport_ring_hom ga cc⟩) (membership_under_construction (N := N) (ν := ν) hr)) (isometry_inverse bound_iterated.1 (card_le_two_pow_T _ ⟨_, l', g_at_base⟩))
  have fg : strict_weight_vanishing e.H e.μ g := cancel_2 (relation_mul_limit_integral_valuation fn (quotient_ker_map_first (quotient_ker_map_first algebraic_extension_formally_etale θ) _)) (regular_det_of_regular_p nat_poly_bound_growth_bound_predicates.1 representation_data_extension) (by
    obtain ⟨r, rfl⟩ := torsion_element_is_diagonal hr.1
    rw [g_inverse_lipschitz]; exact relation_mul_limit_integral_valuation (product_inverse_in_S k_leq_R_bound (is_unit_det_of_is_unit bound_iterated.1)) (relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) (diagonal_satisfies_relation _)) a2))
  have main_result_step_three : commutes_with_all_tovs e.sigma_on_W (G'.map constantCoeff) G₀ g := right_cancel_invertible_matrix nat_poly_bound_growth_bound_predicates.1 representation_data_extension (by
    have := relation_map_ring_homomorphism c2 cc
    rw [Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _] at this
    rw [← g_inverse_lipschitz] at abs_le_one_cases
    rw [mul_assoc, abs_le_one_cases, mul_assoc, this, Matrix.map_mul, mul_assoc])
  haveI := (option_degree_weight w e.toLoc).2.2.1
  obtain ⟨⟨y, k⟩, ⟨matrix_right_inverse, matrix_left_inverse, ⟨G₁, g₁, linear_bound_coefficient⟩, Y, t1, t2⟩, -⟩ := eval_theta _ _ _ h_out_component _ _ _ ψ x' G₀ G' g⁻¹ pl inferInstance g_at_base wn (action_inverse_id (property_z_monotone_in_R component_x))
    (isometry_inverse component_x.1 main_result_step_three)
  have pp := modulus_exponent_shifted.teichmuller_lift_p_odd_prime hasDerivAt_product_scaled h3 nat_poly_bound_growth_bound_predicates
  have kappa_injective := map_weight_support_and_adic_conditions_3 matrix_right_inverse constantCoeff
  obtain rfl : x' = constantCoeff.comp y := K.semitriviality_mod_p h_out_component pp t1.1 t1 (by
    rw [← nonsing_inv_mul_cancel_left _ Y (bounded_det_F kappa_injective), t2]; exact relation_mul_limit_integral_valuation (product_inverse_in_S (quotient_ker_map_first matrix_left_inverse _) (bounded_det_F kappa_injective)) (product_inverse_in_S fg (is_unit_det_of_is_unit component_x.1)))
  rw [(K.ty _ _ _ h_out_component _ _ _ _ _ pp t1.1).1.unique t1 (K.one_2 h_out_component pp _), mul_one] at t2
  refine ⟨y, k⁻¹, rfl, by rw [inv_map_ring_hom (bounded_det_F matrix_right_inverse), t2, nonsing_inv_nonsing_inv _ (is_unit_det_of_is_unit component_x.1)], (action_inverse_id matrix_right_inverse).1,
    relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation (product_inverse_in_S matrix_left_inverse (bounded_det_F matrix_right_inverse)) (quotient_ker_map_first fn _)) (quotient_ker_map_first algebraic_extension_formally_etale _), fun _ _ d => ?_⟩
  rw [mul_assoc]
  exact nb _ _ _ ok _ _ _ _ ⊤ _ _ ψ _ y apply_martingale_transform G₁ _ h_out_component pl ga g₁ (isometry_composition c2 (isometry_inverse matrix_right_inverse.1.1 linear_bound_coefficient)) d fun r =>
    DFunLike.congr_fun x1 r ▸ seminorm_vanishes_on_j (option_degree_weight w _) twisted_eval_hom θ pd.2.toIsHausdorff d r)
theorem main_conclusion_from_prop (w : loc_global_hypotheses) (embed_to_r_vector : power_series_ring_properties) (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (e2 : p_henselian_separation_property) (twisted_eval_hom : p_henselian_dual_basis) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (ga : p_henselian_polynomial_root_lifting) (lifting_with_ring_hom : unit_group_invertibility_property) (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2)
    (commutator_x : step2_polynomial_vanishing_property) (q_bracket_bound : approximation_existence_property_etale_adic_lifting) (pm_identity : main_prop_statement_etale_adic_lifting) : step24_n_th_element_existence := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two (strengthen_to_pade_approximation_main_2 lifting_with_ring_hom) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 (modulus_exponent_shifted.tale_main_theorem ty nat gl_int_to_matrix_R))) <| inductive_step_combine_two commutator_x <| inductive_step_combine_two q_bracket_bound <| inductive_step_combine_two pm_identity <|
    base_case_30_times_one fun D C p _ e _ h3 _ pm_identity _ q_bracket_bound _ commutator_x _ K _ lifting_with_ring_hom N M c a m U φ I l nb good_dim n hn => by
  obtain ⟨-, nat_poly_bound_growth_bound_predicates, -, card_le_g, -⟩ := w.2 p e.toLoc
  have option_degree_weight := option_degree_weight w e.toLoc
  have pd := (embed_to_r_vector p e.s.m e.W e.sigma_on_W hasDerivAt_product_scaled nat_poly_bound_growth_bound_predicates card_le_g).2.2.1
  obtain ⟨a', m', κ, splitting_field_prop, bounded_of_succ⟩ := q_bracket_bound N M c a m U φ I l nb good_dim n hn
  obtain ⟨hs, pm_identity⟩ := pm_identity N M c a m U φ I l nb
  obtain ⟨P, p0, commutator_x⟩ := commutator_x M c a m a' m' N κ
  haveI := (e.full_system_cond.phi _ a m).1
  obtain ⟨h, V, π, y, h0, hπ, ga⟩ := ga p _ _ U option_degree_weight good_dim (P.map I.x) ((Polynomial.map_ne_zero_iff
    (injective_of_p_regular (etale_implies_etale_adic_lifting option_degree_weight good_dim nb.1 a.etale_and_subring) ⟨a.list_to_fin_function, a.exists_compl_x⟩ U.pad.1)).2 p0)
  obtain ⟨T, τ, ρ, hτ, -, scale_submodule⟩ := fiber_product_of_etale_extensions option_degree_weight quarter_min twisted_eval_hom (ι := Fin e.s.m ⊕ Fin e.s.N × Fin e.s.N) (fun _ => V) (fun _ => π) (fun _ => hπ) .univ
  obtain ⟨B, _, i, x', bound_iterated, k_leq_R_bound, -, block_matrix_assembly⟩ := quarter_min p _ a'.R T.S _ hasDerivAt_product_scaled ⟨a'.list_to_fin_function, a'.exists_compl_x⟩ (etale_eval2_hom_property a'.etale_and_subring)
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun j => ρ (.inl j) (Finset.mem_univ _) y) T.pad.1
  obtain ⟨s, ε, V', π', c1, c2⟩ := finite_cover_of_adic_algebras option_degree_weight e1 (T.up i bound_iterated k_leq_R_bound)
  let 𝒮 := fun (V : p_ring e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (Γ : sq_matrix e.s.N V.S) => {z : V.S →+* e.W | ∃ θ k, V.root_system_parameters z θ ∧ is_good_transform e.H.L k ∧
    Γ.map θ = k * n.map MvPowerSeries.C * (I.e.map π).map θ ∧ filtration_structure_filtration_weight_decomposition a a' (θ.comp (π.comp I.x)) (θ.comp x') (Γ.map θ) ∧
    lifting_condition_etale_adic_lifting N a' κ (z.comp (π.comp I.x)) (z.comp x') (Γ.map z)}
  have fin : ∀ V π x' Γ, parabolic_automorphism_structure U V π → V.data_structure_height_bounds_and_theta_series_approximation → V.is_clearable_by_scaling (𝒮 V π x' Γ) → ∃ g, approx_condition_A N a' κ I n V π x' g := fun V π x' Γ hm d u => by
    obtain ⟨z, z0, θ, k, x1, ack_monotone_add, c0_prime_bound, n0_times_c0_cubed_bound, -⟩ := adic_open_nonempty d u
    have st := element_membership_implies option_degree_weight e2 d z0 x1
    have inj := injective_of_p_regular st V.pad pd.1
    obtain ⟨Y, hY⟩ := (additive_weight_support_and_adic_conditions (matrix_condition_map_ring_hom (lifting_with_ring_hom.2.2 N n hn).1 V.j) (zero_case_weight_support_and_adic_conditions (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R I.fr.1.1) π))).2.1
    rw [← x1.1, RingHom.coe_comp, ← Matrix.map_map, mul_assoc, ← Matrix.map_mul] at c0_prime_bound
    have e : (Γ * Y).map θ = (p : filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e.s.m e.W) ^ (2 * (2 * N + 0)) • k := by
      rw [Matrix.map_mul, c0_prime_bound, mul_assoc, ← Matrix.map_mul, hY, Matrix.map_smul' _ _ _ (map_mul θ),
        Matrix.map_one _ (map_zero θ) (map_one θ), mul_smul_comm, mul_one, map_pow, map_natCast]
    choose g hg using fun i j => dvd_lift_of_regular st pd.1 _ ((Γ * Y) i j) ⟨_, congrFun₂ e i j⟩
    obtain rfl : (of g).map θ = k := Matrix.ext fun i j => (pd.1.pow _).1 (by
      have := congrFun₂ e i j
      rwa [map_apply, hg, map_mul, map_pow, map_natCast] at this)
    rw [← Matrix.map_mul, ← mul_assoc] at c0_prime_bound
    obtain rfl := Matrix.map_injective inj c0_prime_bound
    refine ⟨of g, m', splitting_field_prop, hm, unit_norm_lift (K.h_mu_property _ _ V.pad.2 (Ideal.mem_span_singleton_self _)) inj ack_monotone_add, ⟨nb.pull hm, fun ψ r => ?_⟩,
      u.mono fun z _ ⟨_, _, _, _, _, _, o⟩ => o, fun φ φ' d => ?_⟩
    · rw [RingHom.coe_comp, ← Matrix.map_map, map_commutes_with_special_element]; exact (hs ψ r).map π
    · obtain ⟨d', k⟩ := continuous_seminorm_extension option_degree_weight twisted_eval_hom θ pd.2.toIsHausdorff p_adic_quotient_completion.prime_span_is_prime (fun i l => by
        rw [x1.2.2, map_add, p_adic_quotient_completion.partial_derivative_vanishes_on_constants, zero_add]
        show pderiv i (X l) = _
        simp [pderiv_X, Pi.single_apply, eq_comm]) d
      exact relation_transfer_along_injective_map inj k (n0_times_c0_cubed_bound φ φ' d')
  have hm : ∀ j, parabolic_automorphism_structure U (V' j) ((π' j).comp (i.comp τ)) := fun j => (hτ.comp (T := T.up i bound_iterated k_leq_R_bound) ⟨rfl, fun _ => rfl⟩).comp (c2 j).1
  obtain ⟨j, u⟩ := adic_cover_finite_subcover good_dim (adic_open_unit_intersection option_degree_weight good_dim bounded_of_succ h0) (fun j => (·.comp ((π' j).comp (i.comp τ))) '' 𝒮 (V' j) ((π' j).comp (i.comp τ))
    ((π' j).comp x') (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y)))) fun z z0 ⟨⟨x₀, g, component_x, o⟩, int_to_rat_matrix_ring_hom⟩ => by
    obtain ⟨θ, x1, -⟩ := (e2 p _ _ U option_degree_weight z z0).1
    obtain ⟨Y, k, rfl, rfl, ack_monotone_add, derive_transcendence_axioms_from_chain, fl⟩ := pm_identity n hn a' m' κ z x₀ g θ component_x o x1
    obtain rfl := x1.2.1
    have e0 : k.map constantCoeff * n * I.e.map (constantCoeff.comp θ) = (k * n.map MvPowerSeries.C * I.e.map θ).map constantCoeff := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _]
      rfl
    rw [e0] at o
    generalize hΓ : k * n.map MvPowerSeries.C * I.e.map θ = Γ at o derive_transcendence_axioms_from_chain fl
    obtain ⟨r1, r2⟩ := o.elim fun α o => o.elim fun y o => commutator_x α y (θ.comp I.x) Y Γ
      (fun j => ⟨_, (congrArg θ (nb.1 j)).trans (x1.2.2 j)⟩) derive_transcendence_axioms_from_chain fl o.2
    choose v v1 v2 using fun j => ga _ z0 int_to_rat_matrix_ring_hom θ (Sum.elim (fun j => Y (a'.t j)) (fun j : _ × _ => Γ j.1 j.2) j) x1 (by
      rw [Polynomial.eval₂_map]; rcases j with j | j; exacts [r1 j, r2 _ _])
    obtain ⟨θ₁, rfl, t1⟩ := scale_submodule _ θ v pd.2 v1
    obtain ⟨θ₂, ⟨rfl, rfl⟩, -⟩ := block_matrix_assembly _ θ₁ Y pd.2 (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun j => by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact ((DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inl j))).symm)
    obtain ⟨j, u⟩ := c1 _ (constantCoeff.comp θ₂) nat_poly_bound_growth_bound_predicates option_degree_weight.2.2.1
    obtain ⟨c2_factor, rfl⟩ := (c2 j).2.2 _ θ₂ pd.2 (isUnit_iff_constantCoeff.2 u)
    obtain rfl : (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y))).map c2_factor = Γ :=
      Matrix.ext fun r s => (DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inr (r, s)))
    exact ⟨j, constantCoeff.comp c2_factor, ⟨c2_factor, k, ⟨((hm j).pair_element c2_factor).symm.trans x1.1, rfl, fun r => (hm j).2 r ▸ x1.2.2 r⟩, ack_monotone_add, hΓ.symm, fl, o⟩, rfl⟩
  obtain ⟨g, r⟩ := fin _ _ _ _ (hm j) (c2 j).2.1 (((shift_odd_indexed_linear_map p _ _ U option_degree_weight).2 _ _ (hm j)).2.1 _ (c2 j).2.1 u)
  exact ⟨_, _, _, _, _, g, r, (c2 j).2.1⟩)
theorem main_conclusion_full_etale_adic_lifting (w : loc_global_hypotheses) (rel : algebraic_group_decomposition.graded_ring_structured_existence) (embed_to_r_vector : power_series_ring_properties) (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (e2 : p_henselian_separation_property) (twisted_eval_hom : p_henselian_dual_basis) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (ga : p_henselian_polynomial_root_lifting) (ty : hensel_lift_step2) (nat : hensel_lift_step1)
    (gl_int_to_matrix_R : matrix_factorization_step2) (fb : teichmuller_lift_step2) (eval_theta : power_series_lift_step4) (nb : derivation_extension_step3) (matrix_map_K_to_C : lift_consistency_property) (to_onnf_abbrev : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (cm : compatibility_of_lifts_under_morphism_pade_approximation_main) (lw : factorization_and_approximation_property) (commutator_x : step2_polynomial_vanishing_property) (scaling_factor_existence : step7_existence_of_E0) (pair_relation_preserves_integrality : step21_universal_property) : step24_n_th_element_existence :=
  main_conclusion_from_prop w embed_to_r_vector quarter_min e1 e2 twisted_eval_hom shift_odd_indexed_linear_map ga (relation_implies_unit_property w rel) ty nat gl_int_to_matrix_R commutator_x (relation_implies_approximation_property w (relation_implies_unit_property w rel) scaling_factor_existence pair_relation_preserves_integrality to_onnf_abbrev)
    (main_prop_holds_etale_adic_lifting w embed_to_r_vector twisted_eval_hom (relation_implies_unit_property w rel) (unit_preservation_holds ty matrix_map_K_to_C) matrix_map_K_to_C fb cm lw eval_theta nb ty nat gl_int_to_matrix_R scaling_factor_existence)
end almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
