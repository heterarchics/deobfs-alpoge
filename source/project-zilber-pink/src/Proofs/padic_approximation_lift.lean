import Proofs.adic_approximation_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
open Matrix K A MvPowerSeries IsLocalRing
open filtration_structure_filtration_weight_decomposition (map_weight_support_and_adic_conditions_3 action_inverse_id bounded_det_F bounded_mul_F one_weight_support_and_adic_conditions quotient_ker_map_first relation_mul_limit_integral_valuation product_inverse_in_S inv_map_ring_hom map_weight_support_and_adic_conditions_4)
open modulus_exponent_shifted hiding constraint_relaxation
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p N M L : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {P Q U U' : triplet_structure e} {h : sq_matrix e.s.N e.K} {r : PerfectoidData e.toLoc}
  {G k k' : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)} {c c' : refined_local_solution_data e.w 𝒞 e.s 3} {y : vec_2 D.n ℝ} {α β : sq_matrix D.n ℚ} {F F' : symplectic_change_of_basis e}
theorem coset_representative_unique (implies_E : E.is_constructible_curve D) (f : matrix_degree_bounded.Frame e.s y F) (q : F * le_pow_base_bound α = F * le_pow_base_bound β) : α = β := Matrix.ext fun i j =>
  sub_eq_zero.1 (congrFun (implies_E (fun i => α i j - β i j) fun y' m => funext fun l => Complex.ofReal_eq_zero.1 (congrFun (by
    rw [L.mat_vec_mul_commutes_real_embedding, ← L.ad_complex_lifts_real]
    refine (f.2.2.1 _).1 (funext fun a => ?_) y' m
    simpa [mulVec, dotProduct, mul_apply, almost_complex_lattice_automorphic.unit_conjugate, int_to_rat_coe, mul_sub, sub_eq_zero] using congrFun₂ q a j : almost_complex_lattice_automorphic.unit_conjugate _ = 0) l)) i)
theorem over_implies_top_and_mu {a : refined_local_solution_data e.w 𝒞 e.s L} {η g} (o : matrix_degree_bounded.Over a c η g α) : weight_condition_and_lattice_diff e.H ⊤ g.1 ∧ strict_weight_vanishing e.H e.μ g.1 :=
  ⟨⟨⟨g.isUnit, fun x => by simpa [e.hH.2.1] using o.2.2.1 x⟩, fun _ _ _ => trivial⟩, fun i j l => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]; omega)⟩
theorem lift (m : c ∈ e.𝒜 3) (q : M.Coprime p) {x} (o : c.is_pull_family x y F) :
    ∃ a ∈ e.𝒜 (3 * M ^ 2), ∃ x' η g, (∃ F, a.is_pull_family x' y F) ∧ RingHom.comp x' η = x ∧ matrix_degree_bounded.Over a c η g 1 :=
  e.full_system_cond.image_set_under_morphism 1 M 1 y c m x F (Nat.coprime_one_left p) q
    (norm_one_is_unit (Nat.pos_of_ne_zero fun z => (hasDerivAt_product_scaled (p := p)).ne_one (by simpa [z] using q))) (convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o)) ((hom_identity_action y).symm ▸ o)
theorem gamma_existence_2 (h3 : 3 < p) (q : M.Coprime p) {a : refined_local_solution_data e.w 𝒞 e.s (3 * M)} {x₀ x z F₀ F₁} (u : approximable_by_witness P U) (bound_upper_root_height_bounds_3 : P.a ∈ unit_approximation_set D p 3)
    (alg_struct : U.a ∈ unit_approximation_set D p 3) (orthogonal_pair_l : a.is_pull_family x₀ P.y F₀) (o : a.is_pull_family x y F₁) (n : bounded_integer_matrix_independent_structure x₀ x) (s : c.is_pull_family z y F) (s' : c.is_pull_family z U.y F') :
    ∃ γ ∈ D.tag_of 3, U.y = transpose_2 (int_vec_to_rat γ) y ∧ F' * le_pow_base_bound (int_vec_to_rat γ) = F ∧ p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p (int_vec_to_rat γ) * P.a) U.a := by
  obtain ⟨γ, g, v, w⟩ := ((c.fr _ _ _ s).2.2 _ _).1 s'
  obtain ⟨γ', g', v', w'⟩ := equiv_witness_relation h3 u good_homomorphism_data.identity_2 good_homomorphism_data.identity_2 bound_upper_root_height_bounds_3 alg_struct M
    (Nat.pos_of_ne_zero fun z => (hasDerivAt_product_scaled (p := p)).ne_one (by simpa [z] using q)) q
  exact ⟨γ, g, v.trans (hom_group_action_equiv _ _).symm, (eq_int_cast_map γ).symm ▸ w, relation_M_transitive (rel_mul_right (fun _ => modular_set_implies_condition bound_upper_root_height_bounds_3)
    (to_witness e q g g' (matrix_weight_support_transitivity e q (level3_preserves_B_predicate e q g (good_theta_instance orthogonal_pair_l o n)) (approximation_symm (v ▸ v'))))) w'⟩
variable (E : comprehensive_algebraic_structure e) (embed_to_r_vector : power_series_ring_properties) {combined_p_adic_implicit_function_existence : p_adic_implicit_function_existence} (eval_theta : prop_forall_lambda_zero combined_p_adic_implicit_function_existence e.toLoc) {main_result_sieve_and_relation_foundation : over_morphism_lift_property} (fd : prop_at_zero_p_adic_approximation_main_3 main_result_sieve_and_relation_foundation e)
include E embed_to_r_vector eval_theta fd
theorem teichmuller_downward {a : refined_local_solution_data e.w 𝒞 e.s (3 * M)} (admissible_from_relation : a ∈ e.𝒜 _) (m : c ∈ e.𝒜 3) {η g f f'} (o : matrix_degree_bounded.Over a c η g 1) (u : IsUnit h.det)
    (wn : index_type_third_coproduct p e.H e.μ ⊤ G) (t : rep_compatible_with_ring_map c r P h G f k) (t' : rep_compatible_with_ring_map a r P h G f' k')
    (q : (e.ι.comp (constantCoeff.comp f')).comp η = e.ι.comp (constantCoeff.comp f)) : f'.comp η = f ∧ k' = k * g.1.map f' := by
  have z := embed_to_r_vector p 1 _ _ hasDerivAt_product_scaled E.p_in_weight_set (lift_p_exists E)
  have l := z.2.1 _ r.nat_poly_bound_growth_bound_predicates.1
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k' = k₁ * g.1.map f' := ⟨_, (nonsing_inv_mul_cancel_right _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 (over_implies_top_and_mu o).1 f'))).symm⟩
  obtain ⟨φ', l', bound_iterated, k_leq_R_bound, G₂, card_le_two_pow_T, block_matrix_assembly⟩ := ((fd _ _ a admissible_from_relation c m η g 1 1 (Nat.coprime_one_left p) positive_d o _ f').1 _ G k₁ z.2.2.1 l).1 t'.1
  obtain ⟨⟨φ, l₀, a1, a2, G₁, a3, a_le_t_minus_invR_times_J_with_Q⟩, F, s, w⟩ := t
  obtain ⟨F', s', w'⟩ := t'.2
  have s₁ := composition_map_relation_preservation E.p_gt_three (Dvd.intro M rfl) o s'
  rw [q] at s₁
  rw [w, unique_idempotent_eigenvalue_bounds E.p_gt_three dvd_rfl s s₁, ← Matrix.mul_assoc] at w'
  have w₁ : h * matrix_to_complex e (k.map constantCoeff) * matrix_to_complex e ((g.1.map f').map constantCoeff) = h * matrix_to_complex e ((k₁ * g.1.map f').map constantCoeff) :=
    map_injective_matrix ((map_mul _ _ _).trans (matrix_congruence_left_cancellation s' w'))
  rw [Matrix.mul_assoc, ← map_mul, Matrix.map_mul] at w₁
  have kappa_injective := (map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 (over_implies_top_and_mu o).1 f') constantCoeff).1.1.mul_right_cancel (matrix_map_injective (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel w₁))
  have q₀ : constantCoeff.comp (f'.comp η) = constantCoeff.comp f :=
    RingHom.ext fun x => Subtype.ext (Subtype.ext (congrArg Subtype.val (RingHom.congr_fun q x) :))
  have v := unit_conjugate embed_to_r_vector hasDerivAt_product_scaled r.nat_poly_bound_growth_bound_predicates.1
  have one := (E.K ⊤).one_2 (lift_trivial_congruence e m l₀) E.prime_span_is_prime (constantCoeff.comp f)
  have := (eval_theta ⊤ _ _ _ (lift_trivial_congruence e m l₀) _ _ _ r.φ₁ _ _ G _ r.nat_poly_bound_growth_bound_predicates.1 (quotient_is_reduced E embed_to_r_vector) (congruence_condition_map_ring_hom a3 _ v) wn (map_weight_support_and_adic_conditions_3 a1 _) (phi_galois_ring_map_compat a_le_t_minus_invR_times_J_with_Q _ v)).unique
    (y₁ := (f'.comp η, k₁)) (y₂ := (f, k)) ⟨bound_iterated, k_leq_R_bound, ⟨G₂, lift_independence e (E.K ⊤) m l' l₀ z.2.2.1 l card_le_two_pow_T, block_matrix_assembly⟩, 1, q₀.symm ▸ one,
      (Matrix.mul_one _).trans kappa_injective.symm⟩ ⟨a1, a2, ⟨G₁, a3, a_le_t_minus_invR_times_J_with_Q⟩, 1, one, Matrix.mul_one _⟩
  exact ⟨congrArg Prod.fst this, congrArg (·.2 * g.1.map f') this⟩
theorem threshold_time {lift_to_base_relation : approximation_from_pair_property} (rc : prop_at_zero_p_adic_approximation_main_3 lift_to_base_relation e) {valuation_pair_lex_order : local_solution_existence_property} (reflection_fixes_v : prop_at_zero_p_adic_approximation_main_3 valuation_pair_lex_order e) {prove_x : base_change_and_descent_property} (conditional_select : prop_at_zero_p_adic_approximation_main_3 prove_x e) (ψ : main_inductive_structure_p_adic_valuation_galois_2 e) (𝔟 : local_data_structure_p_adic_valuation_galois_2 r N)
    (q : M.Coprime p) (st : 𝔟.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q) (bound_upper_root_height_bounds_3 : P.a ∈ unit_approximation_set D p 3) (h_frame_k_eq : Q.a ∈ unit_approximation_set D p 3) (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {f f'}
    (pr : Pair p e.H e.μ ⊤ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N))
    (t : rep_compatible_with_ring_map c r P 𝔟.h 𝔟.G f k) (t' : rep_compatible_with_ring_map c' r Q (e.iterated_twist 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) f' k') {j d : ℕ}
    (proj_omega_action : r.cross_term_type ⊤ j (exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N)) (le : 2 * j ≤ d) {i : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* r.A d} {u π : r.A d} (hi : (r.A d).subtype.comp i = r.ι)
    (hu : u.1 = p * r.τ⁻¹.1 ^ d) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : subspace_data_structure p (Ideal.span {u}) π) {x Y}
    (product_height : cell_lifting_data (Ideal.span {π}) (i.comp f') x) (ty : ideal_congruence_condition c' (Ideal.span {u}) (i.comp f') x Y)
    (fl : strict_weight_vanishing e.H e.μ (Y * (k'⁻¹ * exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N * k).map i)) {s ev} (v : r.set_indicator_representation d s ev)
    (n : cell_lifting_data (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i)) (n' : ev π ∈ Ideal.span {s}) (uniform_exponent_for_power_equality_in_number_fields : approximable_by_witness P U) (frobenius_apply_x : approximable_by_witness Q U')
    (alg_struct : U.a ∈ unit_approximation_set D p 3) (h_u_prime_mem : U'.a ∈ unit_approximation_set D p 3) (o : c.is_pull_family (ev.comp (i.comp f)) U.y F) (o' : c'.is_pull_family (ev.comp x) U'.y F') :
    ∃ α, multiplier_structure D D (p ^ (2 * N)) α ∧ U'.y = transpose_2 α U.y ∧ p_adic_approximation_p_adic_valuation_galois_2 (3 * M ^ 2) (semiconj_map p α * U.a) U'.a ∧
      (p : ℂ) ^ (2 * N) • (F' * le_pow_base_bound α) = matrix_map_subtype e ((Y * (k'⁻¹ * exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N * k).map i).map ev) * F := by
  have h3 := E.p_gt_three
  have pm_identity := q.pow_left 2
  have un : ∀ {P : triplet_structure e} {h b}, period_domain_seminorm_axiom_bundle P h b → IsUnit h.det := fun {_ h _} ⟨k, _, _, w⟩ => isUnit_of_mul_isUnit_left (det_mul h k ▸ unit_determinant_in_group w.1)
  obtain ⟨a, admissible_from_relation, _, η, g, ⟨_, s1⟩, s2, matrix_compatibility_under_map⟩ := t.2.elim fun _ w => lift m q w.1
  obtain ⟨a', ma', _, η', g', ⟨_, s1'⟩, s2', over_k_op⟩ := t'.2.elim fun _ w => lift m' q w.1
  obtain ⟨_, _, rfl, rfl, -, -, -, -, f₁, _, f₂, _, rfl, rfl, t₁, t₂, span_of_algebra_map_image⟩ := rc r ψ N 𝔟 M P Q q st.1 (st.2.2 M q) bound_upper_root_height_bounds_3 h_frame_k_eq a admissible_from_relation a' ma' _ _ _ _ s1 s1'
  obtain ⟨rfl, rfl⟩ := teichmuller_downward E embed_to_r_vector eval_theta fd admissible_from_relation m matrix_compatibility_under_map (un st.1) pr.wn.1 t t₁ s2
  obtain ⟨rfl, rfl⟩ := teichmuller_downward E embed_to_r_vector eval_theta fd ma' m' over_k_op (un st.2.1) pr.wn.2 t' t₂ s2'
  obtain ⟨⟨_, -, a1, -⟩, -⟩ := t
  obtain ⟨⟨φ, l, a2, -⟩, -⟩ := t'
  obtain ⟨x', Y', md', ty', general_approximation_existence, three_way_shifted_sum⟩ := reflection_fixes_v r ψ _ pm_identity a admissible_from_relation a' ma' N _ _ _ _ _ _ j d span_of_algebra_map_image pr.up (by
    rintro _ (rfl | rfl)
    exacts [t₁.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩, t₂.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩]) proj_omega_action le i u π hi hu hπ
  have component_x := fun {A : Type} [CommRing A] (x : a.R →+* A) => map_weight_support_and_adic_conditions_3 (over_implies_top_and_mu matrix_compatibility_under_map).1 x
  have tau_sigma_membership := fun {A : Type} [CommRing A] (x : a'.R →+* A) => map_weight_support_and_adic_conditions_3 (over_implies_top_and_mu over_k_op).1 x
  have f1 := (((conditional_select _ N a admissible_from_relation a' ma' _ _ _ _ _ _).2 general_approximation_existence).2.1 r.local_ring_lift_condition.1).2
  have t_is_divisible_by_p := regular_det_of_regular_p pd.1 (matrix_condition_map_ring_hom pr.up i)
  generalize exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  generalize hΘ : Y' * ((k' * g'.1.map f₂)⁻¹ * Γ * (k * g.1.map f₁)).map i = Θ at f1 three_way_shifted_sum
  have e1 : g'.1.map x' * Y' * g'⁻¹.1.map (i.comp f₂) * (k'⁻¹ * Γ * k).map i = g'.1.map x' * Θ * (g.1.map (i.comp f₁))⁻¹ := by
    rw [← hΘ, Matrix.mul_inv_rev, ← inv_map_ring_hom (bounded_det_F (over_implies_top_and_mu over_k_op).1), coe_units_inv]
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [show (g.1.map f₁).map i = g.1.map (i.comp f₁) from rfl, ratio_of_values_A1 (component_x _), Matrix.mul_one]
    rfl
  obtain ⟨rfl, rfl⟩ := is_lift_unique (E.K ⊤) (lift_trivial_congruence e m' l) pd product_height (fun w => md' (η' w)) (ty φ)
    ((fd _ _ a' ma' c' m' η' g' 1 1 (Nat.coprime_one_left p) positive_d over_k_op _ _).2 _ _ _ _ pd md' ty' φ) fl
    (e1 ▸ relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation (quotient_ker_map_first (over_implies_top_and_mu over_k_op).2 _) fun a b l => Subtype.ext (f1 a b l)) (product_inverse_in_S (quotient_ker_map_first (over_implies_top_and_mu matrix_compatibility_under_map).2 _) (bounded_det_F (component_x _)))) (by
      rw [Matrix.map_mul, Matrix.map_mul, det_mul, det_mul]
      exact ((bounded_det_F (map_weight_support_and_adic_conditions_3 (action_inverse_id a2) i)).isRegular.mul t_is_divisible_by_p).mul (bounded_det_F (map_weight_support_and_adic_conditions_3 a1 i)).isRegular)
  obtain ⟨α, y, hk, cg, F₁, F₂, o₁, o₂, w⟩ := three_way_shifted_sum s ev v
  obtain ⟨γ, g1, one_le_y_x, w_of_EE_identity, c1⟩ := gamma_existence_2 h3 pm_identity uniform_exponent_for_power_equality_in_number_fields bound_upper_root_height_bounds_3 alg_struct s1 o₁ (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 (valuation_bound_from_congruence v.1 fun w => n (f₁ w))) (composition_map_relation_preservation h3 (Dvd.intro _ rfl) matrix_compatibility_under_map o₁) o
  obtain ⟨γ', g2, y2, w_of_WEx_identity, c2⟩ := gamma_existence_2 h3 pm_identity frobenius_apply_x h_frame_k_eq h_u_prime_mem s1' o₂ (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 (valuation_bound_from_congruence v.1 (congruent_trans (fun w => n (f₂ w)) (relation_respects_ideal_map ev md' n'))))
    (composition_map_relation_preservation h3 (Dvd.intro _ rfl) over_k_op o₂) o'
  have eta2_over_eta3_cubed := unit_for g1
  refine ⟨int_vec_to_rat γ' * (α * (int_vec_to_rat γ)⁻¹), by simpa using mul_integral_extension_automorphism_3 (unit_for g2) (mul_integral_extension_automorphism_3 hk (inv_integral_extension_automorphism eta2_over_eta3_cubed)),
    by rw [y2, one_le_y_x, ← hom_composition_action, ← hom_composition_action, Matrix.mul_assoc, Matrix.mul_assoc, left_inv_2 eta2_over_eta3_cubed, Matrix.mul_one], ?_, ?_⟩
  · have abs_le_one_cases := rel_mul_left (fun _ => base_element_satisfies_condition γ⁻¹) (relation_M_symmetric c1)
    have main_result_step_three := rel_mul_right (fun _ => modular_set_implies_condition bound_upper_root_height_bounds_3) cg
    rw [scalar_inverse_mul_cancel] at abs_le_one_cases
    rw [mul_assoc, left_inverse_in_units_set h3 bound_upper_root_height_bounds_3.1, mul_one] at main_result_step_three
    rw [map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2, is_unit_inverse, mul_assoc, mul_assoc]
    exact relation_M_transitive (rel_mul_left (fun _ => base_element_satisfies_condition γ') (relation_M_transitive (rel_mul_left (fun b => (equiv_iff_valuation.1 cg b).integral_of_close_and_integral (nat_le_pow_T b _)
      (modular_set_implies_condition (modular_set_mul_closed h_frame_k_eq (inverse_in_level_set h3 bound_upper_root_height_bounds_3)))) abs_le_one_cases) main_result_step_three)) c2
  rw [e1, ← Matrix.mul_one F, ← unit_mul_inv_eq_one_sieve_and_relation_foundation eta2_over_eta3_cubed, ← Matrix.mul_assoc F, w_of_EE_identity, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc F', w_of_WEx_identity, Matrix.mul_assoc,
    ← Matrix.mul_assoc F₂, ← Matrix.mul_smul, ← Matrix.smul_mul, w, ← Matrix.mul_assoc (matrix_map_subtype e _), ← Matrix.mul_assoc (matrix_map_subtype e _),
    show (g.1.map (ev.comp (i.comp f₁))).map e.w.V.subtype = matrix_map_subtype e ((g.1.map (i.comp f₁)).map ev) from rfl, ← map_mul,
    ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (bounded_det_F (component_x _)), Matrix.map_mul, map_mul]
  simp only [Matrix.mul_assoc]
  rfl

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
