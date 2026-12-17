import Proofs.theta_congruence_closure
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework
open Matrix Complex Filter Topology adjoin_generator_algebraic_structure good_pair_approximation
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition vector_x action_composition_group_action_height_bounds_2 gl_rep_one group_action_preserves_subset gamma_decomposition_galois_analytic_approximation)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open galois_congruence_uniqueness (J_relation_respects_eq relation_scalar_compat_galois_congruence_uniqueness relation_implies_conjugation agrees_with_f_on_D_M)
def congruence_module_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D), ∃ (C : D.galois_descent_data_approximation_admissibility) (w : ℕ → ℕ), (∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ cartan_matrix_condition M (w M) (C.θ M)) ∧
  ∀ σ y y' u, C.is_Galois_equivariant_pair σ y y' u → σ (C.ζ 3) = C.ζ 3 ∧ ∃ c : compatible_data D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ K.flat_up_to_order c (w 3) (C.θ 3) (C.θ 3)
namespace special_element_closure_congruence
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {Y : automorphic_data_structure_automorphic_equivariance_bounds D} {N w : ℕ} {x y : vec_2 D.n ℝ} {c d : compatible_data D} {f g : function_fin_to_complex D} {ζ : ℂ} {e : sq_matrix D.n ℝ}
  {u v : ℕ → sq_matrix D.n ℤ} (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (cast_to_complex : trivial_spectrum) (over_matrix_identity : jet_bundle_axioms) (it : analytic_function_axioms) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (c2 : F.main_rank_bound) (un : nilpotent_matrix_statement) (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering)
theorem card_le_two_pow_T (Y : automorphic_data_structure_automorphic_equivariance_bounds D) : cartan_matrix_condition 3 (Y.w 3) (Y.η 3) := (Y.bs 3 three_pos dvd_rfl).2.1
theorem relation_symmetry_theta_evaluation_matrix_construction {κ : Type} {a b : κ → ℂ} : valid_params_probabilistic_independence_bounds a b → valid_params_probabilistic_independence_bounds b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem relation_transitivity_theta_evaluation_matrix_construction {κ : Type} {a b c : κ → ℂ} : valid_params_probabilistic_independence_bounds a b → valid_params_probabilistic_independence_bounds b c → valid_params_probabilistic_independence_bounds a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ =>
  ⟨t * s, mul_ne_zero h' h, by rw [e', e, mul_smul]⟩
include over_matrix_identity
include it in
theorem move (p_lifts_to_ring : local_jet_extension_axioms) (mul_e2_eq_self : contractible_trace_balls_covering) (j : K.flat_up_to_order c (Y.w 3) (Y.η 3) (Y.η 3)) (T : full_point c.σ (K.flat_up_to_order · (Y.w 3) (Y.η 3) (Y.η 3))) {ι : Type}
    [Fintype ι] (w : ι → ℕ) (F F' : ι → function_fin_to_complex D) (h : ∀ i, Y.w 3 ∣ w i ∧ F i ∈ D.tempered_analytic_functions ∧ finite_generation_bound D (w i) (F' i) ∧ K.J c (w i) (F i) (F' i))
    (hx : x ∈ D.X) : ∃ d : compatible_data D, d.σ = c.σ ∧ d.y = x ∧ K.flat_up_to_order d (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  choose n hn using fun i => (h i).1
  obtain rfl : w = fun i => Y.w 3 * n i := funext hn
  obtain ⟨b, bound_iterated, -, h_weighted_homogeneous, -, -, i⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨G, g1, g2⟩ := p_lifts_to_ring D K _ _ _ (card_le_two_pow_T Y) b _ D.X ι n F' galois_congruence_uniqueness.D_DX (mul_e2_eq_self D x hx).2.1 (fun x m => by
    obtain ⟨a, a1, a2, a3⟩ := (T x m).1
    obtain ⟨a', a_le_t_minus_invR_times_J_with_Q, -, ackermann_bound_by_A, -, -, iterate_ack_four_le_ack_six⟩ := (over_matrix_identity D K a).2.2.2.2.2.2.1
    exact ⟨a', by rw [a_le_t_minus_invR_times_J_with_Q, a1, bound_iterated], ackermann_bound_by_A.trans a2, fun l => (iterate_ack_four_le_ack_six _ _ _).1 (a3 l)⟩) b.ok.2.1 (fun l => (i _ _ _).1 (j l)) fun l => (h l).2.2.1
  obtain ⟨a, ⟨a1, a2, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := g2 x hx
  obtain ⟨d, d1, d2, -, -, -, d3⟩ := (over_matrix_identity D K a).2.2.2.2.2.2.1
  refine ⟨d, by rw [d1, a1, bound_iterated]; rfl, d2.trans a2, fun l => (d3 _ _ _).1 (a3 l), fun l => J_relation_respects_eq over_matrix_identity ((d3 _ _ _).1 (a_le_t_minus_invR_times_J_with_Q l))
    ((it D _).2.2 _ _ galois_congruence_uniqueness.D_DX isPreconnected_connectedComponentIn (fun y m => ⟨(g2 y m).elim fun _ k => k.1.2.1 ▸ group_action_relation_properties.jet_implies over_matrix_identity (k.2 l),
      (it D _).1.1 (h l).2.1.1 y m⟩) _ b.ok.2.1 ((group_action_relation_properties.relation_B_unique over_matrix_identity (g1 l)).1 ((i _ _ _).1 (h l).2.2.2))) fun _ _ => rfl⟩
theorem existence_of_delta_theta_evaluation_matrix_construction (a : K.flat_up_to_order c (Y.w 3) (Y.η 3) (Y.η 3)) (hx : x ∈ D.X) (b : valid_params_probabilistic_independence_bounds (Y.η 3 x) (c.σ ∘ Y.η 3 c.y)) : ∃ δ ∈ D.tag_of 3, c.y' = multiplicative_action_instance δ x :=
  (card_le_two_pow_T Y).1.elim fun _ k => (k.1.sep _ hx _ c.ok.2.1).1 (relation_transitivity_theta_evaluation_matrix_construction b (relation_symmetry_theta_evaluation_matrix_construction (relation_implies_conjugation over_matrix_identity a)))
include cn c2
include un in
theorem joint_condition_transfer (he : idempotent_projection D e) (a : K.flat_up_to_order c (Y.w 3) (Y.η 3) (Y.η 3)) (b : K.flat_up_to_order d (Y.w 3) (Y.η 3) (Y.η 3)) (e1 : d.σ = c.σ) (e2 : d.y = c.y)
    (g_inverse_lipschitz : d.y' = c.y') (k : Y.w 3 ∣ w) (h : K.J d w f g) : K.J c w f g := by
  obtain ⟨j, rfl⟩ := k
  obtain ⟨-, β, bound_iterated, k_leq_R_bound, -, block_matrix_assembly⟩ := un D K _ _ _ (card_le_two_pow_T Y) e c d _ he a e1 g_inverse_lipschitz b
  obtain rfl := of_card_le_r c2 bound_iterated c.ok.1 (k_leq_R_bound.symm.trans e2)
  exact J_relation_respects_eq over_matrix_identity ((block_matrix_assembly j f g).1 h) (fun x m => by rw [galois_descent_framework.K.coercion_commutes, L.gl_int_to_matrix_R_one, galois_descent_framework.K.identity_group_action_invariance_and_polynomial_algebra cn m]) fun _ _ => rfl
include it property_B_monotone_in_R
theorem zmod_multiplication_identity (triangular_action_conditions : 0 < N) (projective_three_points : 3 ∣ N) (h : structure_special_element_closure_congruence K Y ζ d v) {A γ β} (m : γ ∈ D.tag_of 3) (m' : β ∈ D.tag_of 3) (a : structure_morphism_data K Y d N 1 1 A 1)
    (b : structure_morphism_data K Y d N 1 γ A β) : map_int_to_rat (ZMod N) (v N) * map_int_to_rat (ZMod N) γ.1 = map_int_to_rat (ZMod N) β.1 * map_int_to_rat (ZMod N) (v N) := by
  obtain ⟨A', l, -⟩ := h.span_of_algebra_map_image N triangular_action_conditions projective_three_points
  obtain ⟨β₁, p1, p2⟩ := l 1 (one_mem _)
  obtain rfl := lift_equiv cn triangular_action_conditions projective_three_points (one_mem _) (a.r over_matrix_identity it property_B_monotone_in_R triangular_action_conditions projective_three_points (one_mem _) (one_mem _) (p2.one_2 cn over_matrix_identity triangular_action_conditions projective_three_points (norm_is_unit (h.wr N triangular_action_conditions).1) p1))
  obtain ⟨β', q_bracket_bound, pm_identity⟩ := l γ m
  rw [pm_identity.1, inst_mem_setOf cn c2 triangular_action_conditions projective_three_points m' q_bracket_bound d.ok.1 (b.det cn over_matrix_identity it property_B_monotone_in_R triangular_action_conditions projective_three_points m) (b.r over_matrix_identity it property_B_monotone_in_R triangular_action_conditions projective_three_points m' q_bracket_bound pm_identity.2 _ d.ok.1)]
include fintype_index
theorem exists_weight_one (el : group_action_closure_axioms) (shifted_finsupp_construction : neighborhood_property) (hk : equivalence_under_conjugation_subgroup_valuation_equivalence) (mk : integral_extension_automorphism) (he : idempotent_projection D e) : ∃ N₀, 0 < N₀ ∧ ∀ M (c : compatible_data D), 0 < M → 3 ∣ M → c.σ ζ = ζ →
    (∀ i j, c.σ (e i j) = e i j) → full_point c.σ (K.flat_up_to_order · (Y.w 3) (Y.η 3) (Y.η 3)) → hypothesis_structure_nonzero_weights K Y (N₀ * M) c → ∃ u, structure_special_element_closure_congruence K Y ζ c u ∧ congruent_mod_n M (u M) 1 := by
  obtain ⟨N₀, triangular_action_conditions, H⟩ := mk D e he
  refine ⟨N₀, triangular_action_conditions, fun M c M0 block_matrix_type z s T G => ?_⟩
  obtain ⟨ν, t, hν⟩ := hk D K _ _ _ (card_le_two_pow_T Y) e c he s G.1 T
  have nu : ∀ N, 0 < N → 3 ∣ N → ∀ f f', finite_generation_bound D (Y.w N) f → D.symplectic_change_of_basis N (Y.w N) f' → K.J c (Y.w N) f f' → ∀ γ ∈ D.tag_of 3, ∀ β,
      ν N (int_vec_to_rat γ) = int_vec_to_rat β → K.J c (Y.w N) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w N) f) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (Y.w N) f') := fun N a b f f' => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    rw [k]
    intro p q r γ m β i
    have := hν N j f f' _ a b ((el D).2.2.1 γ m) p q r
    rwa [i, galois_congruence_uniqueness.invariance_under_map, galois_congruence_uniqueness.invariance_under_map] at this
  have twisted_coeval_term : ∀ N, 0 < N → 3 ∣ N → ∀ A B, structure_morphism_data K Y c N A 1 B 1 → ∀ γ ∈ D.tag_of 3, ∀ β ∈ D.tag_of 3, ν N (int_vec_to_rat γ) = int_vec_to_rat β → structure_morphism_data K Y c N A γ B β :=
    fun N a b A B p γ m β m' i l => J_relation_respects_eq over_matrix_identity (nu N a b _ _ (galois_congruence_uniqueness.rank_in_subset cn property_B_monotone_in_R fintype_index a (theta_specialization property_B_monotone_in_R a b (one_mem _) A l) m).2
      (theta_specialization property_B_monotone_in_R a b (one_mem _) B l) (p l) γ m β i) (fun x q => by rw [theta_gal_commute cn m q, one_mul]) fun x q => by rw [theta_gal_commute cn m' q, one_mul]
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := H M ν M0 block_matrix_type t fun γ m => by
    have a := mul_pos triangular_action_conditions M0
    have b := block_matrix_type.mul_left N₀
    obtain ⟨τ, h_intro_56, p⟩ := G.2 _ b dvd_rfl
    have q : ∀ γ ∈ D.tag_of 3, structure_morphism_data K Y c (N₀ * M) 1 γ (τ • 1) γ := fun γ m l =>
      J_relation_respects_eq over_matrix_identity (p γ m l) (fun x _ => by rw [one_mulVec]; rfl) fun x _ => by rw [smul_mulVec, one_mulVec]; rfl
    obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := (t.int _ a b γ m).1
    have := inst_mem_setOf cn c2 a b m bound_iterated c.ok.1 ((q γ m).det cn over_matrix_identity it property_B_monotone_in_R a b m)
      ((q γ m).r over_matrix_identity it property_B_monotone_in_R a b m bound_iterated (twisted_coeval_term _ a b _ _ (q 1 (one_mem _)) γ m β bound_iterated k_leq_R_bound) _ c.ok.1)
    exact ⟨β * γ⁻¹, lift_to_set_member (mul_mem bound_iterated (inv_mem m)) (by
      rw [Units.val_mul, map_mul, ← this, ← map_mul, Units.mul_inv, map_one]), by rw [inv_mul_cancel_right, k_leq_R_bound]⟩
  have wr : ∀ N, 0 < N → special_element_condition_special_element_closure_congruence (map_int_to_rat (ZMod N) (u N)) := fun N a => nonsingular_iff_det_nonzero.2 ⟨(triple_product_of_t_minus_one_is_zero N a).2.1.elim fun v k =>
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((map_mul _ _ _).symm.trans ((zmod_matrix_equiv_iff.1 k).trans (map_one _)))), (triple_product_of_t_minus_one_is_zero N a).1⟩
  refine ⟨u, ⟨z, G.1, zmod_matrix_equiv_iff.2 ((zmod_matrix_equiv_iff.1 (double_submodule_via_product 3 M M0 block_matrix_type)).trans (teichmuller_downward block_matrix_type (zmod_matrix_equiv_iff.1 u1))), double_submodule_via_product, wr, fun N a b => ?_⟩, u1⟩
  have cg : ∀ γ ∈ D.tag_of 3, ∀ β, ν N (int_vec_to_rat γ) = int_vec_to_rat β → map_int_to_rat (ZMod N) (u N) * map_int_to_rat (ZMod N) γ.1 = map_int_to_rat (ZMod N) β.1 * map_int_to_rat (ZMod N) (u N) := fun γ m β i => by
    rw [← map_mul, ← map_mul]; exact zmod_matrix_equiv_iff.1 ((triple_product_of_t_minus_one_is_zero N a).2.2 γ m β b i)
  have f_i_nonzero := (Y.bs N a b).2.1.2.2.1
  have : ∀ i, ∃ F, D.symplectic_change_of_basis N (Y.w N) F ∧ K.J c (Y.w N) F (Y.η N · i) := fun i => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    have := (shifted_finsupp_construction D K _ _ _ (card_le_two_pow_T Y) e c he s G.1 T).1 j (Y.η N · i)
    rw [← k] at this
    obtain ⟨F, p, q⟩ := (this (galois_congruence_uniqueness.rank_in_subset cn property_B_monotone_in_R fintype_index a (f_i_nonzero i) (one_mem _)).2).2
    refine ⟨F, ⟨p.1, fun γ m y hy => ?_⟩, q⟩
    have ad_J_is_idempotent_cubed := set_antitone_in_M b m
    obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := (t.int N a b γ ad_J_is_idempotent_cubed).1
    have := eq_on_X_from_aeq it p.1 (((property_B_monotone_in_R D).2.2 γ _ _ (membership_implies_condition m)).1 p.1) c.ok.1 ((Ab.jet_local_equality_characterization K over_matrix_identity q).1 (J_relation_respects_eq over_matrix_identity (nu N a b _ _ p (f_i_nonzero i) q γ ad_J_is_idempotent_cubed β k_leq_R_bound)
      (fun _ _ => rfl) fun x r => agrees_with_f_on_D_M cn (f_i_nonzero i) (lift_to_set_member bound_iterated ((norm_is_unit (wr N a).1).mul_right_cancel (by
        rw [← cg γ ad_J_is_idempotent_cubed β k_leq_R_bound, unit_in_set_implies_coprime m, mul_one, one_mul]))) r)) y hy
    rw [this]; exact (mul_div_cancel₀ _ (pow_ne_zero _ (vector_x cn (membership_implies_condition m) hy).1)).symm
  choose F f1 f2 using this
  obtain ⟨A, hA⟩ := of_entries a b f1
  have p : structure_morphism_data K Y c N A 1 1 1 := fun l => J_relation_respects_eq over_matrix_identity (f2 l) (fun x q => by rw [theta_trivial_gal cn a b (one_mem _) q, hA x q])
    fun x q => by rw [theta_trivial_gal cn a b (one_mem _) q, one_mulVec]
  have q := twisted_coeval_term N a b _ _ ((p.unit_inverse_configuration cn over_matrix_identity it property_B_monotone_in_R a b (one_mem _)).2 _ _ p)
  refine ⟨_, fun γ m => (t.int N a b γ m).1.imp fun β r => ⟨r.1, cg γ m β r.2, q γ m β r.1 r.2⟩, fun β m => ?_⟩
  obtain ⟨γ, g1, δ, g2, eta2_over_eta3_cubed⟩ := (t.int N a b β m).2
  have r : map_int_to_rat (ZMod N) (δ * β).1 = map_int_to_rat (ZMod N) β.1 := by rw [Units.val_mul, map_mul, unit_in_set_implies_coprime g2, one_mul]
  have m' := mul_mem (set_antitone_in_M b g2) m
  exact ⟨γ, g1, r ▸ cg γ g1 _ eta2_over_eta3_cubed, fun l => J_relation_respects_eq over_matrix_identity (q γ g1 _ m' eta2_over_eta3_cubed l) (fun _ _ => rfl) fun x hx => by rw [theta_congruence_implies_eq cn a b m' m r hx]⟩

include cast_to_complex un
theorem congruence_module_main_theorem (le_H_plus_one_times_pi : F.gram_matrix_determinant) (extract_witness_from_existential_bounded_field_degree_framework : special_submodule_idempotent.orbit_boundedness) (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (el : group_action_closure_axioms) (p_lifts_to_ring : local_jet_extension_axioms) (mul_e2_eq_self : contractible_trace_balls_covering) (nm : m_def_14) (matrix_conjugate : algebraic_fixed_point_for_transformations) (shifted_finsupp_construction : neighborhood_property)
    (hk : equivalence_under_conjugation_subgroup_valuation_equivalence) (mk : integral_extension_automorphism) : congruence_module_existence := fun D K => by
  obtain ⟨Y⟩ := nm D
  obtain ⟨e, he, idempotent_commutes_with_a, -⟩ := term_soudpy D
  obtain ⟨N₁, ι, _, γ, n1, h_gamma_lt, cast_vec_int_to_rat⟩ := alpha_x_zero_iff_orthogonal le_H_plus_one_times_pi extract_witness_from_existential_bounded_field_degree_framework term_soudpy central_idempotent_axioms_conclusion D
  choose N₀ n0 X using fun ζ => exists_weight_one (K := K) (Y := Y) (ζ := ζ) cn over_matrix_identity it property_B_monotone_in_R c2 fintype_index el shifted_finsupp_construction hk mk he
  choose! ξ sub_poly_eval coeff_sequence using matrix_conjugate D K Y
  obtain ⟨cell_distance_bound, integer_matrix_one, total_scale⟩ := algebraic_fixed_point (insert (ξ (N₀ 0 * 3)) (Set.range fun p : Fin D.n × Fin D.n => (e p.1 p.2 : ℂ)))
    ((Set.finite_range _).insert _) (by
      rintro _ (rfl | ⟨p, rfl⟩)
      exacts [sub_poly_eval _ (mul_pos (n0 0) three_pos), (idempotent_commutes_with_a _ _).algebraMap])
  have hz : ∀ M, ∃ ζ, (M = 3 → ζ = cell_distance_bound) ∧ (0 < M → IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ cell_distance_bound = cell_distance_bound ∧ σ (ξ (N₀ 0 * M)) = ξ (N₀ 0 * M)) :=
    fun M => by
      by_cases h : M = 3
      · exact ⟨cell_distance_bound, fun _ => rfl, fun _ => ⟨integer_matrix_one, fun σ k => ⟨k, h ▸ total_scale σ k _ (.inl rfl)⟩⟩⟩
      rcases M.eq_zero_or_pos with rfl | M0
      · exact ⟨0, fun k => absurd k h, fun k => absurd k (lt_irrefl 0)⟩
      obtain ⟨ζ, a, b⟩ := algebraic_fixed_point {cell_distance_bound, ξ (N₀ 0 * M)} (Set.toFinite _) (by
        rintro _ (rfl | rfl)
        exacts [integer_matrix_one, sub_poly_eval _ (mul_pos (n0 0) M0)])
      exact ⟨ζ, fun k => absurd k h, fun _ => ⟨a, fun σ k => ⟨b σ k _ (.inl rfl), b σ k _ (.inr rfl)⟩⟩⟩
  choose ζ power_p_minus_one_in_closure four_vector_interleave using hz
  obtain rfl := power_p_minus_one_in_closure 3 rfl
  have tt : ∀ {σ N}, full_point σ (hypothesis_structure_nonzero_weights K Y N) → full_point σ (K.flat_up_to_order · (Y.w 3) (Y.η 3) (Y.η 3)) := fun T y m =>
    ⟨(T y m).1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩, (T y m).2.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩⟩
  have etale_mod_p_lifting : ∀ M (σ : ℂ ≃+* ℂ), 0 < M → 3 ∣ M → σ (ζ M) = ζ M → ∀ y ∈ D.X, ∃ c u, c.σ = σ ∧ c.y = y ∧ structure_special_element_closure_congruence K Y (ζ 3) c u ∧ congruent_mod_n M (u M) 1 ∧
      valid_params_probabilistic_independence_bounds (σ ∘ Y.η M y) (Y.η M c.y') := fun M σ a b s y m => by
    have T := coeff_sequence _ (mul_pos (n0 0) a) σ ((four_vector_interleave M a).2 σ s).2
    obtain ⟨c, rfl, rfl, G⟩ := (T y m).1
    obtain ⟨u, u1, double_submodule_via_product⟩ := X 0 M c a b (map_zero _) (fun i j => total_scale _ ((four_vector_interleave M a).2 _ s).1 _ (.inr ⟨(i, j), rfl⟩)) (tt T) G
    obtain ⟨t, t0, p⟩ := G.2 M b (dvd_mul_left _ _)
    have f_i_nonzero := (Y.bs M a b).2.1.2.2.1
    exact ⟨c, u, rfl, rfl, { u1 with fix := ((four_vector_interleave M a).2 _ s).1 }, double_submodule_via_product, relation_symmetry_theta_evaluation_matrix_construction (relation_transitivity_theta_evaluation_matrix_construction ⟨t, t0, rfl⟩ (relation_implies_conjugation over_matrix_identity (θ' := fun x => t • Y.η M x)
      fun i => J_relation_respects_eq over_matrix_identity (p 1 (one_mem _) i) (fun x q => agrees_with_f_on_D_M cn (f_i_nonzero i) (one_mem _) q) fun x q =>
        congrArg (t * ·) (agrees_with_f_on_D_M cn (f_i_nonzero i) (one_mem _) q)))⟩
  have asymptotic_quotient : ∀ {c d u v} M, 0 < M → 3 ∣ M → structure_special_element_closure_congruence K Y (ζ 3) c u → structure_special_element_closure_congruence K Y (ζ 3) d v → ∀ A (β : ι → gl_int D.n), structure_morphism_data K Y d (N₁ * M) 1 1 A 1 →
      (∀ i, β i ∈ D.tag_of 3 ∧ respects_quadratic_scaling K Y c _ (u (N₁ * M)) A (γ i) (β i) ∧ structure_morphism_data K Y d _ 1 (γ i) A (β i)) → congruent_mod_n M (u M) (v M) :=
    fun M a b p q A β r s => have a' := mul_pos n1 a
      zmod_matrix_equiv_iff.2 (((zmod_matrix_equiv_iff.1 (p.co M _ a' (dvd_mul_left _ _))).trans (zmod_matrix_equiv_iff.1 (cast_vec_int_to_rat M _ _ (p.wr _ a') (q.wr _ a') fun i => ⟨_, (s i).2.1.1,
        zmod_multiplication_identity cn over_matrix_identity it property_B_monotone_in_R c2 a' (b.mul_left _) q (h_gamma_lt i) (s i).1 r (s i).2.2⟩))).trans (zmod_matrix_equiv_iff.1 (q.co M _ a' (dvd_mul_left _ _))).symm)
  have frobenius_lift_framework : ∀ {c u} N, 0 < N → 3 ∣ N → structure_special_element_closure_congruence K Y (ζ 3) c u → ∃ A, ∃ β : ι → gl_int D.n, structure_morphism_data K Y c N 1 1 A 1 ∧
      ∀ i, β i ∈ D.tag_of 3 ∧ respects_quadratic_scaling K Y c N (u N) A (γ i) (β i) := fun N a b p => by
    obtain ⟨A, l, -⟩ := p.span_of_algebra_map_image N a b
    choose β hβ using fun i => l _ (h_gamma_lt i)
    exact ⟨A, β, (l 1 (one_mem _)).elim fun _ k => k.2.one_2 cn over_matrix_identity a b (norm_is_unit (p.wr N a).1) k.1, hβ⟩
  have column_operation_step : ∀ {c u}, c.σ = .refl ℂ → structure_special_element_closure_congruence K Y (ζ 3) c u → ∃ δ ∈ D.tag_of 3, c.y' = multiplicative_action_instance δ c.y ∧ ∀ N, 0 < N → congruent_mod_n N (u N) δ.1 :=
    fun {c u} s p => by
      obtain ⟨δ, d1, d2⟩ := existence_of_delta_theta_evaluation_matrix_construction over_matrix_identity p.pair_element c.ok.1 ⟨1, one_ne_zero, by rw [s, one_smul]; rfl⟩
      obtain ⟨d, e1, e2, g_inverse_lipschitz, q⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn cast_to_complex over_matrix_identity it property_B_monotone_in_R el c d1 c.ok.1
        fun _ _ => zmod_matrix_equiv_iff.2 rfl
      refine ⟨δ, d1, d2, fun N a => ?_⟩
      have a' := mul_pos three_pos a
      have b := dvd_mul_right 3 N
      obtain ⟨A, β, r, t⟩ := frobenius_lift_framework _ (mul_pos n1 a') (b.mul_left N₁) p
      have k := fun {f g} => joint_condition_transfer (f := f) (g := g) cn over_matrix_identity c2 un he q.pair_element p.pair_element (s.trans e1.symm) e2.symm (d2.trans g_inverse_lipschitz.symm)
        (Y.bs _ (mul_pos n1 a') (b.mul_left N₁)).1
      exact zmod_matrix_equiv_iff.2 ((zmod_matrix_equiv_iff.1 (p.co N _ a' (dvd_mul_left _ _))).trans (teichmuller_downward (dvd_mul_left _ _) (zmod_matrix_equiv_iff.1
        (asymptotic_quotient _ a' b p q A β (fun l => k (r l)) fun i => ⟨(t i).1, (t i).2, fun l => k ((t i).2.2 l)⟩))))
  have polynomial_step_bound : ∀ {c d u v} M, 0 < M → 3 ∣ M → d.σ = c.σ → d.y = c.y → structure_special_element_closure_congruence K Y (ζ 3) c u → structure_special_element_closure_congruence K Y (ζ 3) d v → congruent_mod_n M (v M) (u M) →
      valid_params_probabilistic_independence_bounds (Y.η M c.y') (Y.η M d.y') := fun {c d u v} M a b s t p q k => by
    obtain ⟨i, u', i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound⟩ := p.action_preserves_membership cn over_matrix_identity it property_B_monotone_in_R
    obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := iterate_four_eq_compose.mul over_matrix_identity q (t.trans iterate_three_eq_compose.symm)
    obtain ⟨δ, d1, d2, d3⟩ := column_operation_step (by rw [delta_x_expansion_sum, i_two_ge_one, s]; exact c.σ.symm_trans_self) commutator_prop_imp
    exact (Y.bs M a b).2.1.1.elim fun _ r => (r.1.sep _ c.ok.2.1 _ d.ok.2.1).2 ⟨δ, lift_to_set_member d1 (by
      rw [← zmod_matrix_equiv_iff.1 (d3 M a), map_mul, zmod_matrix_equiv_iff.1 k, mul_eq_one_comm.1 (choice_cubic_bound M a)]), by rw [← h_main_implication, d2, delta_eq_difference, inv_gamma_mul_eq_one]⟩
  choose! 𝒯 h_tower_exists using fun M a b => (Y.bs M a b).2.1.1
  refine ⟨⟨Y.r, Y.η, 𝒯, ζ, fun σ y y' u => ∃ c : compatible_data D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ structure_special_element_closure_congruence K Y (ζ 3) c u,
    fun M a b => ⟨(h_tower_exists M a b).1, (four_vector_interleave M a).1⟩, ?_, fun M σ a b s => ⟨fun y m => ?_, ?_⟩, fun y m y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, Y.w,
    fun M a b => ⟨(Y.bs M a b).1, (Y.bs M a b).2.1⟩, ?_⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨c.ok.1, c.ok.2.1, p.one, p.co, fun N a => (nonsingular_iff_det_nonzero.1 (p.wr N a)).2⟩
  · obtain ⟨c, u, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, -⟩ := etale_mod_p_lifting M σ a b s y m
    exact ⟨_, u, ⟨c, p1, p2, rfl, two_pow_le_ack_three⟩, pow_four_le_two_pow⟩
  · rintro _ _ v ⟨d, rfl, rfl, rfl, q⟩ k
    obtain ⟨c, u, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := etale_mod_p_lifting M _ a b s _ d.ok.1
    exact ⟨d.ok.1, d.ok.2.1, relation_transitivity_theta_evaluation_matrix_construction ad_H_is_diagonalizable (polynomial_step_bound M a b p1.symm p2.symm two_pow_le_ack_three q (zmod_matrix_equiv_iff.2 ((zmod_matrix_equiv_iff.1 k).trans (zmod_matrix_equiv_iff.1 pow_four_le_two_pow).symm)))⟩
  · rintro ⟨c, s, rfl, rfl, p⟩
    exact column_operation_step s p
  · rintro ⟨δ, d1, rfl, d2⟩
    obtain ⟨c, -⟩ := etale_mod_p_lifting 3 (.refl ℂ) three_pos dvd_rfl rfl y m
    exact mk_one cn cast_to_complex over_matrix_identity it property_B_monotone_in_R el c d1 m d2
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    obtain ⟨d, v, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound⟩ := p.action_preserves_membership cn over_matrix_identity it property_B_monotone_in_R
    exact ⟨v, ⟨d, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose⟩, fun N a => zmod_matrix_equiv_iff.2 (by rw [map_mul, map_one, choice_cubic_bound N a])⟩
  · rintro _ _ _ _ _ u v ⟨c, rfl, rfl, rfl, p⟩ ⟨d, rfl, t, rfl, q⟩
    exact p.mul over_matrix_identity q t
  · rintro M _ _ _ u a b ⟨c, rfl, rfl, rfl, p⟩
    have a' := mul_pos n1 a
    have b' := b.mul_left N₁
    obtain ⟨A₀, -, r₀, -⟩ := frobenius_lift_framework M a b p
    obtain ⟨A, β, r, t⟩ := frobenius_lift_framework _ a' b' p
    refine ⟨A₀, ((isUnit_iff_isUnit_det _).1 (r₀.det cn over_matrix_identity it property_B_monotone_in_R a b (one_mem _))).ne_zero, fun x m => ?_⟩
    have o := one_mem (D.tag_of 3)
    obtain ⟨d, d1, d2, d3, D4_vec_mul_injective⟩ := move over_matrix_identity it p_lifts_to_ring mul_e2_eq_self p.pair_element (tt (coeff_sequence _ (mul_pos (n0 0) three_pos) _ (total_scale _ p.fix _ (.inl rfl))))
      (ι := Fin (Y.r M) ⊕ Option ι × Fin (Y.r (N₁ * M))) (Sum.elim (fun _ => Y.w M) fun _ => Y.w (N₁ * M))
      (Sum.elim (fun l x => ((1 : sq_matrix _ ℂ) *ᵥ eval_theta Y M 1 x) l) fun l x => ((1 : sq_matrix _ ℂ) *ᵥ eval_theta Y _ (l.1.elim 1 γ) x) l.2)
      (Sum.elim (fun l x => (A₀ *ᵥ eval_theta Y M 1 x) l) fun l x => (A *ᵥ eval_theta Y _ (l.1.elim 1 β) x) l.2) (by
        rintro (l | ⟨_ | i, l⟩)
        · exact ⟨(Y.bs M a b).1, (theta_specialization property_B_monotone_in_R a b o 1 l).1, (galois_congruence_uniqueness.rank_in_subset cn property_B_monotone_in_R fintype_index a (theta_specialization property_B_monotone_in_R a b o _ l) o).2, r₀ l⟩
        · exact ⟨(Y.bs _ a' b').1, (theta_specialization property_B_monotone_in_R a' b' o 1 l).1, (galois_congruence_uniqueness.rank_in_subset cn property_B_monotone_in_R fintype_index a' (theta_specialization property_B_monotone_in_R a' b' o _ l) o).2, r l⟩
        · exact ⟨(Y.bs _ a' b').1, (theta_specialization property_B_monotone_in_R a' b' (h_gamma_lt i) 1 l).1, (galois_congruence_uniqueness.rank_in_subset cn property_B_monotone_in_R fintype_index a' (theta_specialization property_B_monotone_in_R a' b' (t i).1 _ l) o).2, (t i).2.2 l⟩) m
    obtain ⟨c₁, v₁, p1, p2, two_pow_le_ack_three, -⟩ := etale_mod_p_lifting 3 _ three_pos dvd_rfl p.fix x m
    obtain ⟨δ, e1, e2⟩ := existence_of_delta_theta_evaluation_matrix_construction over_matrix_identity d3 c₁.ok.2.1 (by rw [d1, d2, ← p1, ← p2]; exact relation_implies_conjugation over_matrix_identity two_pow_le_ack_three.pair_element)
    obtain ⟨n, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn cast_to_complex over_matrix_identity it property_B_monotone_in_R el c e1 c₁.ok.2.1
      fun _ _ => zmod_matrix_equiv_iff.2 rfl
    obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := two_pow_le_ack_three.mul over_matrix_identity triple_product_cubic_bound degree_triple
    replace delta_x_expansion_sum : j.σ = c.σ := by rw [delta_x_expansion_sum, shift_two, p1]; rfl
    replace h_main_implication : d.y' = j.y' := e2.trans (h_main_implication.trans square_cubic_bound).symm
    have k := fun {f g} => joint_condition_transfer (f := f) (g := g) cn over_matrix_identity c2 un he commutator_prop_imp.pair_element d3 (d1.trans delta_x_expansion_sum.symm) (d2.trans (delta_eq_difference.trans p2).symm) h_main_implication
      (Y.bs _ a' b').1
    have q := zmod_matrix_equiv_iff.1 (asymptotic_quotient M a b p commutator_prop_imp A β (fun l => k (D4_vec_mul_injective (.inr (none, l)))) fun i => ⟨(t i).1, (t i).2, fun l => k (D4_vec_mul_injective (.inr (some i, l)))⟩)
    refine ⟨⟨_, _, ⟨j, delta_x_expansion_sum, delta_eq_difference.trans p2, rfl, commutator_prop_imp⟩, zmod_matrix_equiv_iff.2 q.symm⟩, ?_⟩
    rintro _ v ⟨i, i_two_ge_one, inv_gamma_mul_eq_one, rfl, iterate_three_eq_compose⟩ iterate_four_eq_compose
    obtain ⟨s, s0, s1⟩ := polynomial_step_bound M a b (i_two_ge_one.trans delta_x_expansion_sum.symm) (inv_gamma_mul_eq_one.trans (delta_eq_difference.trans p2).symm) commutator_prop_imp iterate_three_eq_compose (zmod_matrix_equiv_iff.2 ((zmod_matrix_equiv_iff.1 iterate_four_eq_compose).trans q))
    have := relation_implies_conjugation over_matrix_identity (θ := fun x => (1 : sq_matrix _ ℂ) *ᵥ eval_theta Y M 1 x) (θ' := fun x => A₀ *ᵥ eval_theta Y M 1 x) fun l => D4_vec_mul_injective (.inl l)
    simp only [one_mulVec, theta_trivial_gal cn a b (one_mem _) d.ok.1, theta_trivial_gal cn a b (one_mem _) d.ok.2.1] at this
    rw [d1, d2, h_main_implication] at this
    exact relation_transitivity_theta_evaluation_matrix_construction (relation_symmetry_theta_evaluation_matrix_construction this) ⟨s, s0, by rw [s1, mulVec_smul]⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨p.fix, c, rfl, rfl, rfl, p.pair_element⟩
omit cn cast_to_complex over_matrix_identity it property_B_monotone_in_R c2 un fintype_index in
theorem chamber_implies_congruence_module (ch : structure_nonempty_galois_descent_framework) (h : congruence_module_existence) : nonempty_for_all_domains := fun D => (ch D).elim fun K => (h D K).elim fun C _ => ⟨C⟩

end special_element_closure_congruence
end almost_complex_lattice_automorphic.galois_descent_framework
