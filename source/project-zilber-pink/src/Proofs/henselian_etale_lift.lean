import Proofs.torus_conjugacy_transfer
import Proofs.bounded_field_degree_2
import Proofs.bounded_power_coset_transfer
import Proofs.step_automorphism_lift
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.X congruence_adic_lifting IsLocalRing
open divisibility_relation_filtration (equiv_iff_matrix_eq equiv_refl_divisibility_relation_filtration equiv_symm_divisibility_relation_filtration equiv_trans_divisibility_relation_filtration equiv_mul_left_x equiv_mul_right_x diagonal_at_level_k level_k_map_ring_hom matrix_int_cast)
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over)
open algebraic_group_decomposition (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p}
theorem enhanced_hypothesis_with_factorial_unit.henselian_generic_fiber_existence (κ : enhanced_hypothesis_with_factorial_unit e) (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : eigenvalue_exponentiation_property) (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) {F t S α L} {a : partition_data e L} {ξ y E} {ε : arithmetic_galois_representation_data e} (f : frame_structure_pade_approximation_main e F) (ht : t ∈ T e.H ⊤)
    (al : matrix_degree_bounded.structure_equivalence_section_bundle_quotient D e.r 3 S α) (ha : a ∈ e.𝒜 L) (o : a.is_pull_family ξ y E) (b : is_good_transform e.H.L ε) (u : matrix_to_complex e ε * E * le_pow_base_bound α = t * matrix_to_complex e F) : henselian_generic_fiber_condition e.H ε := by
  obtain ⟨⟨j, h⟩, q, -⟩ := al
  obtain ⟨g₁, m₁, e₁⟩ := B.eigenvalue_conjugation_relation trace_norm_lt_one_implies_x_small e (B.mem_submonoid_iff_complex_unit.1 (B.membership_via_norm_power κ.p_gt_three ideal_map_preservation matrix_block_embedding (alpha_construction_in_target_set h) (q := ⟨⟨3, Nat.prime_three⟩, κ.p_gt_three.ne⟩) (j := 1)
    one_lt_two fun i j => by
      rw [pow_one, ← map_preserves_one_p_adic_valuation_galois_2]
      exact equiv_of_eqv e.eq_on_X_from_aeq.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.minimum_exponential_sum_implies_zero_derivative (Eq.dvd (Eq.symm c))⟩)) o
  obtain ⟨g₀, m₀, e₀⟩ := f.property_downward _ a ha _ _ E o
  have : matrix_to_complex e ε * g₁ = t * g₀⁻¹ := lift_factorization_existence o (by
    rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_is_unit (κ.from_matrix_block_congruence.G_is_in_domain m₀).1)]
    rfl)
  refine κ.group_element_satisfies_property (κ.unit_avoidance_subset b ?_)
  rw [← mul_nonsing_inv_cancel_right g₁ (matrix_to_complex e ε) (is_unit_det_of_is_unit (κ.from_matrix_block_congruence.G_is_in_domain m₁).1), this]
  exact mul_mem (mul_mem (algebraic_group_decomposition.torus_in_group_G ht) (inverse_in_group κ.from_matrix_block_congruence m₀)) (inverse_in_group κ.from_matrix_block_congruence m₁)
def tale_satisfiability {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {X : Prop} {S : prime_property_type} (_ : X = sieve_level_predicate (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) S) (e : p_adic_data_structure D 𝒞 p) : Prop := S e
variable {M k : ℕ} {a : partition_data e (3 * M)} {φ : a.R →+* a.R} {U J : p_ring e} {S : nat_le_mul_class D.n} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {t₀ : sq_matrix e.s.N ℂ}
  {y : vec_2 D.n ℝ} {E : symplectic_change_of_basis e} {P : arithmetic_galois_representation_data e}
namespace enhanced_hypothesis_with_factorial_unit
variable (κ : enhanced_hypothesis_with_factorial_unit e)
include κ
theorem etale_lift_with_divisibility_existence (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : eigenvalue_exponentiation_property) (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) (el : formal_etale_algebraic_uniqueness) (eps : etale_standard_property) (twisted_eval_hom : p_henselian_ring_conditions) (g_inverse_lipschitz : p_henselian_dual_basis) (nb : tale_satisfiability (rfl : proposition_param_7 = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e) (f : frame_structure_pade_approximation_main e F)
    (ht₀ : t₀ ∈ T e.H ⊤) (r : triangular_group_structure e (t₀ * matrix_to_complex e F)) (countable_mv_polynomial : M.Coprime p) (ha : a ∈ e.𝒜 _) (p_lifts_to_ring : matrix_degree_bounded.Lift a φ) (rk : matrix_degree_bounded.good_submodule_condition D.y₀ e.𝔱 S)
    (hy : y ∈ D.shifted_set S D.y₀) {x₀} (o : a.is_pull_family (e.ι.comp x₀) y E) (hP : lift_compatibility_condition e a e.sigma_on_W x₀ P) (polynomial_expression_quadratic_form_packing_bounds : strict_weight_vanishing e.H e.μ P) (k : ℕ) :
    ∃ (U J : p_ring e) (I : iterated_lift_data a J φ k) (ϖ : U.S →+* J.S), ∃ x, ∃ z ∈ J.poly_degree_bound_structure, universal_lifting_property I ϖ x ∧ sc_reaches_class a J I.x ∧ z.comp I.x = x₀ ∧
      ∀ b, (∀ z ∈ forall_D_t_T_o_m_x_R I S (t₀ * matrix_to_complex e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b := by
  have w := option_degree_weight κ.leaf_2 e.toLoc
  obtain ⟨-, ⟨U₀, x', n₀, un⟩, degree_triple⟩ := nb M countable_mv_polynomial a ha
  obtain ⟨y₁, ⟨rfl, s₁⟩, -⟩ := un _ (.id _) x₀ κ.w_is.2 ⟨_, _, _, o, fun c _ => ⟨x₀ c, rfl, rfl⟩⟩
  obtain ⟨U, π₁, hm, h_gaussian_family, -, -, un⟩ := (twisted_eval_hom p _ _ U₀ w).2.2.2.2.1 (restricted_submatrix_determinant e.H e.μ ((e.Φ a φ).map x'))
  obtain ⟨y₀, rfl, -⟩ := un _ y₁ κ.w_is.2 (map_commutes_with_special_element y₁ ▸ divisibility_relation_filtration.unit_preservation_under_map w.1 κ.w_is κ.p_ne_two_jet_integral_uniqueness (modulus_exponent_shifted.lift_trivial_congruence e ha p_lifts_to_ring) (κ.implies_group_congruence_and_maximal_ideal_2 ha κ.w_is κ.lift_p_exists hP p_lifts_to_ring)
    (unit_under_regular_and_weight_conditions (wt_mu_dot_product_bound e.toapprox_condition_A) κ.w_is.1 (κ.implies_group_congruence_and_maximal_ideal_3 ha κ.w_is κ.lift_p_exists hP) polynomial_expression_quadratic_form_packing_bounds))
  have pull : ∀ {U V : p_ring e} {x π}, sc_reaches_class a U x → parabolic_automorphism_structure U V π → sc_reaches_class a V (RingHom.comp π x) := fun h k =>
    ⟨fun i => (congrArg _ (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp _) ((k.pair_element z).trans u)⟩
  have n₁ := pull n₀ hm
  have s₀ : y₀ ∈ U.poly_degree_bound_structure := (hm.pair_element y₀).symm.trans s₁
  obtain ⟨-, bounded_of_succ, existence_of_torsion_free_subalgebra⟩ := degree_triple U _ n₁
  obtain ⟨J, I, ϖ, existence_of_torsion_free_subalgebra⟩ := existence_of_torsion_free_subalgebra φ k p_lifts_to_ring (map_commutes_with_special_element π₁ ▸ h_gaussian_family :)
  rw [RingHom.comp_assoc] at o ⊢
  generalize π₁.comp x' = x at o n₁ bounded_of_succ existence_of_torsion_free_subalgebra ⊢
  have fintype_index := existence_of_torsion_free_subalgebra.hm.2.1
  obtain ⟨z, sz, rfl, cl⟩ := divisibility_lift_existence w twisted_eval_hom g_inverse_lipschitz el existence_of_torsion_free_subalgebra.hm.1 existence_of_torsion_free_subalgebra.hm.2.2.1 (𝒪 := forall_D_t_T_o_m_x_R I S (t₀ * matrix_to_complex e F)) s₀ fun b v => by_contra fun c => by
    obtain ⟨α, E', z', al, eval2_hom_from_subring, o', frobenius_good_unit_preserved⟩ := bounded_of_succ S (.inr rk) y₀ s₀ y hy E b o (is_unit_of_not_dvd_maximal w.2.1 w.2.2.1 c)
    obtain ⟨x₁, ε₁, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := r.2 M countable_mv_polynomial a ha α _ E' (from_automorphic_torus_weight al) o'
    obtain ⟨z₁, s, rfl⟩ := divisibility_relation_filtration.factor_through_distinguished el eps (κ.leaf_2.2 p e.toLoc).2.2.1 w twisted_eval_hom (fun v => ((κ.leaf_2.2 p e.toLoc).2.2.2.2.2.2.1 v).imp
      fun _ => (X.max_bound_bounded_arithmetic_instances_3_2 _ _).2) eval2_hom_from_subring fun i => (congrArg z' (n₁.1 i)).symm.trans (DFunLike.congr_fun f1 _)
    obtain rfl : z₁.comp x = x₁ := ring_hom_extensionality f1
    obtain ⟨P₁, h₁⟩ := κ.exists_for_ring_hom ha κ.w_is κ.lift_p_exists (z₁.comp x)
    obtain ⟨z₂, ⟨rfl, c₂⟩, -⟩ := existence_of_torsion_free_subalgebra.un _ _ z₁ P₁ _ ε₁ κ.w_is κ.lift_p_exists (κ.implies_group_congruence_and_maximal_ideal_2 ha κ.w_is κ.lift_p_exists h₁ p_lifts_to_ring) (κ.henselian_generic_fiber_existence ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small f ht₀ al ha o' f2 bracket_mul_vec_commute_phi) l_fixes_vector_c
      diagonal_at_level_k (bracket_c_a_zero _ h₁)
    exact κ.Q_to_B frobenius_good_unit_preserved (v z₂ ⟨(existence_of_torsion_free_subalgebra.hm.1.pair_element z₂).symm.trans s, α, E', ε₁, al, fintype_index ▸ o', bracket_mul_vec_commute_phi, c₂⟩)
  exact ⟨U, J, I, ϖ, x, z, sz, existence_of_torsion_free_subalgebra, fintype_index ▸ pull n₁ existence_of_torsion_free_subalgebra.hm.1, fintype_index ▸ rfl, cl⟩
variable {I : iterated_lift_data a J φ k} {z : J.S →+* e.W} (sz : z ∈ J.poly_degree_bound_structure)
include sz
end enhanced_hypothesis_with_factorial_unit
theorem eigenvector_existence_step20 (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) hensel_lift_structure) (aut : algebraic_group_decomposition.integral_lattice_basis_property) (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : eigenvalue_exponentiation_property) (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) (el : formal_etale_algebraic_uniqueness) (eps : etale_standard_property) (twisted_eval_hom : p_henselian_ring_conditions) (g_inverse_lipschitz : p_henselian_dual_basis) (existence_lift_and_compatibility_witt_vector_factorization : existence_and_uniqueness_of_lifts)
    (nb : proposition_param_7) (diagonal_torus_element_root_group_frobenius : step1_weight_vector_compatibility) (factorization_and_diagonal_condition_automorphic_torus_weight : step6_diagonalization_property) (e0_closure_and_membership_under_global_hypotheses : step19_E0_multiplicative_closure) : step20_eigenvector_existence := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( ((step_4_to_5 k aut).tower_le_prod ((sieve_bound existence_lift_and_compatibility_witt_vector_factorization).tower_le_prod (sieve_level_predicate.tower_le_prod nb (sieve_level_predicate.tower_le_prod diagonal_torus_element_root_group_frobenius (sieve_level_predicate.tower_le_prod factorization_and_diagonal_condition_automorphic_torus_weight e0_closure_and_membership_under_global_hypotheses))))).mono
    fun {D _ p _} e 𝔥 k E₀ kappa_injective r i wi h_drop_first_var => by
  obtain ⟨κ, ⟨_, existence_lift_and_compatibility_witt_vector_factorization⟩, nb, diagonal_torus_element_root_group_frobenius, factorization_and_diagonal_condition_automorphic_torus_weight, e0_closure_and_membership_under_global_hypotheses⟩ := 𝔥
  replace e0_closure_and_membership_under_global_hypotheses := (e0_closure_and_membership_under_global_hypotheses k E₀ r).2.2
  obtain ⟨F, t₀, ht₀, f, rfl⟩ := r.1
  obtain ⟨S, θ', l, π, y, hy, g, hg, rk, A_factorial_bound, sr, ⟨j, fj, decomposition_preserved_under_polynomial_op⟩, hθ⟩ := diagonal_torus_element_root_group_frobenius F f i wi h_drop_first_var
  have w := option_degree_weight κ.leaf_2 e.toLoc
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ w.1.ne_zero⟩
  let R : sq_matrix e.s.N (ZMod (p ^ 1)) → sq_matrix D.n ℚ → Prop := fun x θ => ∃ t ∈ fixed_torus_set e, matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ matrix_to_complex e F * le_pow_base_bound θ = matrix_to_complex e (t * F) ∧ has_relatively_compact_range p 1 t (matrix_int_cast _ x) ∧
    Commute θ θ' ∧ (∀ x ∈ D.shifted_set S D.y₀, transpose_2 θ x = x) ∧ ∀ α, matrix_degree_bounded.structure_equivalence_section_bundle_quotient D e.r 3 S α → Commute α θ
  choose! ϑ h_threshold_pos using fun x (h : ∃ θ, R x θ) => h
  obtain ⟨M, countable_mv_polynomial, a, ha, ξ, E, o, q⟩ := κ.deep eps ((e.M_of.dense.2 S rk).2 y hy) (((Set.toFinite {x | ∃ θ, R x θ}).image ϑ).insert θ')
    (Set.forall_mem_insert.2 ⟨⟨sr.1, sr.2.1⟩, Set.forall_mem_image.2 fun x h => let ⟨_, _, a, _, _, _, b, _⟩ := h_threshold_pos x h; ⟨a, b y hy⟩⟩)
  obtain ⟨g₁, m₁, e₁⟩ := f.property_downward _ a ha _ _ _ o
  have e₂ : g * g₁⁻¹ * E = g * matrix_to_complex e F := by rw [e₁, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_is_unit (κ.from_matrix_block_congruence.G_is_in_domain m₁).1)]
  obtain ⟨x₀, ε, t₁, ht₁, rfl, weight_condition_lattice, h_box_projection, e₃, h⟩ := factorization_and_diagonal_condition_automorphic_torus_weight M countable_mv_polynomial a ha θ' y E l ξ _ (mul_mem hg (inverse_in_group κ.from_matrix_block_congruence m₁)) o (e₂ ▸ sr)
  obtain ⟨φ, p_lifts_to_ring⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha
  have ok := modulus_exponent_shifted.lift_trivial_congruence e ha p_lifts_to_ring
  obtain ⟨P, hP⟩ := κ.exists_for_ring_hom ha κ.w_is κ.lift_p_exists x₀
  obtain ⟨u, property_N, wronskian_growth_bound, du⟩ := h P hP
  have polynomial_expression_quadratic_form_packing_bounds := relation_transfer_via_unit weight_condition_lattice.1.1 h_box_projection (relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) (divisibility_relation_filtration.filtration_implies_integrality property_N)) wronskian_growth_bound
  have conditional_selector := κ.implies_group_congruence_and_maximal_ideal_2 ha κ.w_is κ.lift_p_exists hP p_lifts_to_ring
  obtain ⟨U, J, I, ϖ, x, z, sz, existence_of_torsion_free_subalgebra, neg_ones_matrix, rfl, cl⟩ := κ.etale_lift_with_divisibility_existence ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small el eps twisted_eval_hom g_inverse_lipschitz nb f ht₀ r countable_mv_polynomial ha p_lifts_to_ring rk hy o hP polynomial_expression_quadratic_form_packing_bounds k
  have nat_seq_to_real_seq := divisibility_relation_filtration.compatibility_of_ring_hom_under_morphism w.1 κ.w_is κ.p_ne_two_jet_integral_uniqueness ok I conditional_selector ((((existence_lift_and_compatibility_witt_vector_factorization _ _ _ ok _ rfl _ J w κ.lift_p_exists).2 k I).2 _ _ z P κ.w_is κ.lift_p_exists conditional_selector).1 polynomial_expression_quadratic_form_packing_bounds)
  clear existence_lift_and_compatibility_witt_vector_factorization nb diagonal_torus_element_root_group_frobenius factorization_and_diagonal_condition_automorphic_torus_weight h
  obtain ⟨ω, Γ, h_omega_prop, h_analytic_3, hΓ⟩ := q θ' (.inl rfl)
  replace hΓ := map_composition_identity_automorphic_torus_weight (hΓ _ _ _ o sr.2.1 h_omega_prop)
  replace h_analytic_3 := (map_weight_support_and_adic_conditions_3 h_analytic_3 (z.comp I.x)).1
  generalize Γ.map (z.comp I.x) = c' at hΓ h_analytic_3
  have e₄ : ε * c' = diagonal l * ε := matrix_map_injective (lift_factorization_existence o (by
    rw [transform_mul_action, transform_mul_action, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, e₃, Matrix.mul_assoc (matrix_to_complex e _), Matrix.mul_assoc t₁, e₂,
      Matrix.mul_assoc t₁, sr.2.2.2.1, ← Matrix.mul_assoc t₁, diagonal_commutes_with_torus ht₁, Matrix.mul_assoc]))
  have witt_vec_eq_test := is_unit_det_of_is_unit weight_condition_lattice.1.1
  have mem_A_j_div_mem_A_j : is_good_transform e.H.L (diagonal l) := by
    rw [← mul_nonsing_inv_cancel_right ε (diagonal l) witt_vec_eq_test, ← e₄]; exact weight_condition_mul (weight_condition_mul weight_condition_lattice.1 h_analytic_3) (weight_condition_inv weight_condition_lattice.1)
  have δ := (κ.H_satisfies_conditions (.id _)).2
  have local_def := κ.unit_avoidance_subset weight_condition_lattice.1 (weight_condition_lattice.2 ℂ (b_jacobi_identity e))
  have ge := κ.unit_avoidance_subset (invertibility_preserved_under_map I.fr.1.1 z) (I.fr.1.2 ℂ ((b_jacobi_identity e).comp z))
  obtain rfl : ε⁻¹ * (diagonal l * ε) = c' := by rw [← e₄, nonsing_inv_mul_cancel_left _ _ witt_vec_eq_test]
  obtain ⟨h, mul_height_exp_bound_algebraic_dependence_transfer_3, c₄⟩ := κ.lift_matrix_invariance sz existence_of_torsion_free_subalgebra conditional_selector nat_seq_to_real_seq (mul_mem (inverse_in_group κ.eqv_scaling local_def) (mul_mem (algebraic_group_decomposition.torus_in_group_G (tor δ mem_A_j_div_mem_A_j diagonal_nonzero_weight_equal)) local_def))
    (relation_mul_limit_integral_valuation (product_inverse_in_S h_box_projection witt_vec_eq_test) (relation_mul_limit_integral_valuation (diagonal_satisfies_relation l) h_box_projection)) (isometry_composition (isometry_composition wronskian_growth_bound (by
      rw [commutes_with_all_tovs, mul_assoc, ← du, ← mul_assoc, ← mul_assoc, weight_condition_commute_frobenius, commute_diagonal, diagonal_map (map_zero _)]; rfl))
      (isometry_inverse (mul_nonsing_inv _ witt_vec_eq_test) wronskian_growth_bound))
  refine ⟨h, e0_closure_and_membership_under_global_hypotheses M countable_mv_polynomial a ha J φ I p_lifts_to_ring neg_ones_matrix z ⟨sz, fun b v => cl b fun z' ⟨s, α, E, ε, al, o, u, c⟩ =>
    v z' ⟨s, α, E, ε, from_automorphic_torus_weight al, o, u, (one_mul ε).symm ▸ c⟩⟩ θ' y E _ h mul_height_exp_bound_algebraic_dependence_transfer_3 sr.1 sr.2.1 o hΓ c₄, π, A_factorial_bound, fun ν v proj_second_component e2_matrix_product => ?_,
    κ.fin_enum_to_poly_ring (mul_mem ge (inverse_in_group κ.eqv_scaling local_def)) mem_A_j_div_mem_A_j.1 fj decomposition_preserved_under_polynomial_op
      (equiv_trans_divisibility_relation_filtration (equiv_refl_divisibility_relation_filtration (by simp only [mul_assoc, mul_nonsing_inv _ witt_vec_eq_test, mul_one])) (equiv_mul_right_x ε⁻¹ (conjugacy_witness_reduction kappa_injective c₄)))⟩
  obtain ⟨θ, s, hs, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hθ ν v proj_second_component e2_matrix_product
  obtain ⟨n, hn⟩ := divisibility_relation_filtration.lift_commute_and_matrix_identity (k := 1) (f := s) w.1 κ.w_is κ.lift_p_exists (wt_mu_dot_product_bound e.toapprox_condition_A) w.2.2.1.isPrime diagonal_at_level_k diagonal_at_level_k (let ⟨_, z⟩ := algebraic_group_decomposition.torus_element_is_diagonal hs.1; z ▸ diagonal_satisfies_relation _) (by
    obtain ⟨_, z⟩ := algebraic_group_decomposition.torus_element_is_diagonal hs.1
    rw [commutes_with_all_tovs, hs.2, z]; exact commute_diagonal _ _)
  have ex : ∃ θ, R n θ := ⟨θ, s, hs, a1, a2, hn, a_le_t_minus_invR_times_J_with_Q⟩
  obtain ⟨t, ht, -, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := h_threshold_pos n ex
  obtain ⟨c, h₁, h₂⟩ := κ.ultralimit sz kappa_injective ht₀ cl ht k_leq_R_bound le_two_pow_T poly_struct_invariance hy o (q _ (.inr ⟨n, ex, rfl⟩))
  generalize ε⁻¹ * (diagonal l * ε) = c' at hΓ h_analytic_3 c₄
  have h₅ : c * c' = c' * c := matrix_map_injective (lift_factorization_existence o (by
    rw [transform_mul_action, transform_mul_action, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, ← h₁, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, block_matrix_assembly.eq, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc,
      hΓ, Matrix.mul_assoc, h₁, Matrix.mul_assoc]))
  have h₆ := equiv_iff_matrix_eq.1 (equiv_trans_divisibility_relation_filtration (equiv_symm_divisibility_relation_filtration a3) (equiv_trans_divisibility_relation_filtration hn (equiv_symm_divisibility_relation_filtration card_le_two_pow_T)))
  have h₇ := equiv_iff_matrix_eq.1 (conjugacy_witness_reduction kappa_injective c₄)
  replace h₂ := equiv_iff_matrix_eq.1 h₂
  rw [equiv_iff_matrix_eq, map_mul, map_mul, h₆]
  simp only [map_mul] at h₂ h₇
  exact swap (((κ.eqv_scaling.G_is_in_domain ge).1.map _).mul (h_analytic_3.1.map _)) h₇ h₂ (by rw [← map_mul, h₅, map_mul]))
end almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
