import Proofs.analytic_function_existence
import Proofs.matrix_inverse_entry_bounds
import Proofs.analytic_relation_lift
import Proofs.eigenvector_like_matrix_prop
import Proofs.complex_matrix_norm

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.C
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix MvPolynomial Complex Filter Topology fast_growing_bounds_algebraic fast_growing_bounds_algebraic.analytic_diophantine_approximation fast_growing_bounds_algebraic.analytic_diophantine_approximation.divisibility_modular_approximation
open approximation_growth_bounds (re_im_in_power_of_W bounded_degree_property_approximation_growth_bounds)
open approximation_growth_bounds.analysis_matrix_tools (constant_function_is_bounded_analysis_matrix_tools degree_monotonicity_analysis_matrix_tools lattice_extension sum_of_bounded_functions product_of_bounded_functions_analysis_matrix_tools scalar_mult_of_bounded_function finite_sum_of_bounded_functions matrix_product_entry_bounded determinant_bounded adjugate_entry_bounded extend_set_with_inverse_relation monotonicity_of_relation_in_D)
open fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_approximation_on_closed_ball (multiplicative_submultiplicative combined_map_def trace_JAJA good_element_structure_graded_factorization_step)
open fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus (cartan_matrix_condition)

def is_idempotent_adjoint_compatible (D : data_bundle_almost_complex_lattice_automorphic) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (R : ℕ) (𝔉 : vec_2 D.n ℝ → Prop) : Prop := ∃ a ≤ R, ∃ (w : V a → vec_2 D.n ℝ) (u : V a → κ → ℂ),
  (∀ y, 𝔉 y → y ∈ w '' bounded_strip_region a) ∧ (∀ z ∈ bounded_strip_region a, w z ∈ D.X ∧ (∀ i, AnalyticAt ℂ (fun z => D.co D.y₀ (w z) i) z) ∧
    (∀ i, AnalyticAt ℂ (u · i) z) ∧ matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (u z) (θ (w z)) ∧ ∀ᶠ x in 𝓝[≠] z, w x ≠ w z) ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J] (L : List (zero_count_main.bracket_structure J)) z c b, R ≤ b → cartan_matrix_condition L z b → bounded_degree_property_approximation_growth_bounds L c b → ∃ L', (∀ u ∈ L, u ∈ L') ∧
    zero_count_main.list_is_alpha_good (A 6 b) L' ∧ bounded_degree_property_approximation_growth_bounds L' (c + 7) (A 6 b) ∧ (∀ i, re_im_in_power_of_W L' (A 6 b) fun t => u (z t) i) ∧ ∀ i, re_im_in_power_of_W L' (A 6 b) fun t => D.co D.y₀ (w (z t)) i
structure compatible_subring_structure {α : Type} (C : (α → Prop) → ℕ → Prop) : Prop where
  un : ∀ (ι : Type) [Fintype ι] (𝔉 : ι → α → Prop) c k, (∀ i, C (𝔉 i) c) → Fintype.card ι ≤ k → C (fun y => ∃ i, 𝔉 i y) (k * c)
  up : ∀ 𝔉 h_set_3 c c', C 𝔉 c → (∀ y, h_set_3 y → 𝔉 y) → c ≤ c' → C h_set_3 c'
theorem covering_bound_monotone {J : Type} [Fintype J] [DecidableEq J] {L : List (zero_count_main.bracket_structure J)} {c b b' : ℕ} (h : bounded_degree_property_approximation_growth_bounds L c b) (l : b ≤ b') : bounded_degree_property_approximation_growth_bounds L c b' :=
  fun κ _ _ n e S H P u => h κ n e S H P (l.trans u)
variable {D : data_bundle_almost_complex_lattice_automorphic} {a b r q R Z M c₀ : ℕ} {O : Set (vec_2 D.n ℝ)} {ψ : vec_2 D.n ℝ → V r}
  {G : vec_2 D.n ℝ → complex_matrix_analytic_diophantine_approximation D.n q} {G' : vec_2 D.n ℝ → complex_matrix_analytic_diophantine_approximation q D.n} {S₀ : algebraic_structure_data_centralizer_adjoin_approximation q} {S₁ : complex_matrix_analytic_diophantine_approximation q D.n} {φ : V a → V r}

theorem covering_refinement_step (H : good_element_structure_graded_factorization_step) {J : Type} [Fintype J] [DecidableEq J] {L : List (zero_count_main.bracket_structure J)} {c : ℕ} (B : growth_param_conditions b) (n : D.n ≤ b)
    (no : zero_count_main.list_is_alpha_good (A 3 b) L) (derivation_vanishes_on_k0 : bounded_degree_property_approximation_growth_bounds L c (A 3 b)) {P : (J → ℝ) → sq_matrix D.n ℂ} {y : (J → ℝ) → vec_2 D.n ℝ} (w : ∀ i j, re_im_in_power_of_W L (A 3 b) fun t => P t i j)
    (s : ∀ t, P t * D.filter_add_step D.y₀ = P t ∧ multiplicative_submultiplicative (P t) (y t)) : ∃ L', (∀ u ∈ L, u ∈ L') ∧ zero_count_main.list_is_alpha_good (A 6 b) L' ∧ bounded_degree_property_approximation_growth_bounds L' (c + 1) (A 6 b) ∧
      ∀ i, re_im_in_power_of_W L' (A 6 b) fun t => D.co D.y₀ (y t) i := by
  obtain ⟨_, K, pt, β, d1, -, d3⟩ := analytic_approximation_on_closed_ball.affine_set H D
  have h_mu_property := fun t => (d3 (P t)).2 _ (s t).1 (s t).2
  have e : ∀ t, D.co D.y₀ (y t) = β (K.Λ (trace_JAJA (combined_map_def (P t)))) := fun t => by
    obtain ⟨v, m, k⟩ := (h_mu_property t).2
    rw [multiplicative_submultiplicative.eq H ((d3 _).1 (h_mu_property t)) (s t).2, ← k, K.analytic.2, (d1 v m).2.1]
  have w_of_EE_identity : ∀ i j, re_im_in_power_of_W L (A 3 b) fun t => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.prod_X_sub_C (D.filter_add_step D.y₀) (P t) i j := fun i j => sum_of_bounded_functions (degree_monotonicity_analysis_matrix_tools
    (matrix_product_entry_bounded (matrix_product_entry_bounded (P := fun _ => D.filter_add_step D.y₀) (fun _ _ => constant_function_is_bounded_analysis_matrix_tools 0 _) w) (Q := fun _ => D.filter_add_step D.y₀) (fun _ _ => constant_function_is_bounded_analysis_matrix_tools 0 _) i j) (by omega)) (constant_function_is_bounded_analysis_matrix_tools _ _)
  have square_cubic_bound : Fintype.card (Fin D.n) * A 3 b ≤ A 4 b := gl_scaling_invariance.filter_mul_step B ((Fintype.card_fin _).trans_le (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n)) le_rfl
  have a_le_t_minus_invR_times_J_with_Q : A 3 b ≤ A 4 b := gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)
  have ackermann_bound_by_A : A 4 b + A 4 b ≤ A 5 b := gl_scaling_invariance.ad B le_rfl le_rfl
  have iterate_ack_four_le_ack_six : 16 + A 5 b ≤ A 6 b := gl_scaling_invariance.ad B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) le_rfl
  obtain ⟨L', l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := extend_set_with_inverse_relation approximation_growth_bounds.smooth_fiber_analysis.list_extension_degree_bound_statement approximation_growth_bounds.smooth_fiber_analysis.degree_bound_closure_properties_holds (B := A 6 b) (by omega) (by omega) (degree_monotonicity_analysis_matrix_tools (determinant_bounded w_of_EE_identity) square_cubic_bound)
    (fun t => (h_mu_property t).1) (monotonicity_of_relation_in_D no a_le_t_minus_invR_times_J_with_Q) (covering_bound_monotone derivation_vanishes_on_k0 (by omega))
  refine ⟨L', l1, monotonicity_of_relation_in_D m_divisible_by_three (by omega), choice_cp_log_q_bound, fun i => ?_⟩
  have : ∀ t, D.co D.y₀ (y t) i = ∑ p, β (K.Λ fun j => if p = j then 1 else 0) i * trace_JAJA (combined_map_def (P t)) p := fun t =>
    (congrFun ((e t).trans ((β.comp K.Λ).toLinearMap.pi_apply_eq_sum_univ _)) i).trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun p _ => mul_comm _ _))
  simp only [this]
  exact finite_sum_of_bounded_functions _ fun p => scalar_mult_of_bounded_function _ (degree_monotonicity_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools choice_q_H_pi_bound (lattice_extension l1 (matrix_product_entry_bounded w (adjugate_entry_bounded w_of_EE_identity) p.1 p.2))) (by omega))
theorem scaling_preserves_relation_analytic_covering {y} {g : complex_matrix_analytic_diophantine_approximation D.n q} (m : y ∈ D.X) (f : filtration_structure_filtration_weight_decomposition D S₀ S₁ y g) : multiplicative_submultiplicative (g * S₁) y := by
  choose u hu using fun j => (f.2.1 (D.filter_add_step y *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter m])
  exact ⟨m, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((f.2.1 _).2 ⟨v, rfl⟩), (of u)ᵀ,
    Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)⟩

section
variable (H : good_element_structure_graded_factorization_step) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (eqv_scaling : step_two_norm_bound) (p_lifts_to_ring : jet_patch_extension) (un : jet_uniqueness_up_to_twist) (no : main_approximation_bound_analytic_diophantine_approximation) (galois_span : analytic_diophantine_approximation.spectral_data_statement) (property_C_monotone : twist_bound_statement)
  {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : good_growth_bound ζ F) (g : main_structure_unitary_approximation_setup D b)
include H ho eqv_scaling p_lifts_to_ring un no galois_span property_C_monotone M0 block_matrix_type bs o g
section
variable (l : b ≤ R) (one_point_weighted_sum_probabilistic_independence_bounds : A 9 (F^[2] R) ≤ Z) (ac : local_chart_independence_structure D M θ ζ b O ψ) (fr : period_domain_seminorm_axiom_bundle D M b O ψ G G' S₀ S₁)
include l one_point_weighted_sum_probabilistic_independence_bounds ac fr
theorem div_nat_map (c : big_bruhat_decomposition_data ζ R 1000 φ) (mp : Set.MapsTo φ (subspace_data_structure 1000 a) (ψ '' O)) : ∃ 𝔉 : _ → Prop,
    (∀ γ ∈ D.tag_of M, is_idempotent_adjoint_compatible D θ Z fun x => 𝔉 (multiplicative_action_instance γ x)) ∧ ∀ x ∈ monotone_predicate_le a, ∃ w ∈ O, 𝔉 w ∧ point_satisfies_conditions (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := H.matrix_entry_bound_conjTranspose D
  have analytic := c.1.analytic
  have real_span_of_B : growth_param_conditions R := le_trans g.submatrix_2.1 l
  have gp : ∀ k, ∀ x ∈ subspace_data_structure 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    eqv_scaling s ζ F R o real_span_of_B a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (analytic x u) k) (c.1.component_x k)
  have multiplicative_factorization_x : R ≤ F^[2] R := iterated_ack5_le_ack6 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp multiplicative_factorization_x one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨⟨complexity_ratio, -, m, right_mul_end, f, twisted_coeval_term, component_x, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : growth_param_conditions S := le_trans real_span_of_B multiplicative_factorization_x
  have weight_function_for_triple := l.trans multiplicative_factorization_x
  have sc_J_pow_floor := g.submatrix_2.2.1.trans weight_function_for_triple
  have one_le_I_one : (1 : V a) ∈ monotone_predicate_le a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (subset_analytic_diophantine_approximation (by norm_num) one_le_I_one)
  obtain ⟨γ, hγ, cardinality_val⟩ := ac.Z_satisfies_relation y₀ u₀
  obtain ⟨y, T, p, y0_in_domain_X, e⟩ := p_lifts_to_ring D M κ θ 𝒯 M0 block_matrix_type bs s ζ b r O ψ a φ ac analytic mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (subset_analytic_diophantine_approximation (by norm_num) one_le_I_one)
    have := exponential_sum_bound_exponential_map_and_monotone_predicates (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple) (gl_scaling_invariance.filter_mul_step B (j := 0) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) le_rfl)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact y0_in_domain_X ▸ cardinality_val.trans this
  obtain ⟨N, coordinate_cell, hT, gy⟩ := un D M (A 3 S) a y T (predicate_D_monotone_in_radius g (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (complexity_ratio.trans multiplicative_factorization_x)) p n0
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at coordinate_cell hT gy
  have hψ : ∀ z ∈ full_partition_conditions (3 / 4) a, ∀ k, ψ (y z) k = f (exp_decay_factor z) (ι k) := fun z u k => (congrFun (e z (sum_deriv_f_eval u)).2 k).trans (hι k _ (maps_into_1000 u))
  have product_height : cell_lifting_data (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (T j) :=
    bounded_composition_growth K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ cube_zero_implies_e2_minus_one_cube_zero (coordinate_cell.2.2 j j j).2, integer_poly_predicate_monotone (hT j).2 (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))⟩)
      ⟨gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (complexity_ratio.trans multiplicative_factorization_x), gl_scaling_invariance.base_three_property_automorphism_valuation_transfer sc_J_pow_floor, gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (fr.jet_implies.1.trans weight_function_for_triple)⟩ fun z u v =>
      exponential_sum_bound_exponential_map_and_monotone_predicates (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => imaginary_part_shift_nonneg u j) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
        ((gy z u).trans (norm_power_exp_bound_exponential_map_and_monotone_predicates u v (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) le_rfl)) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (sum_deriv_f_eval u)).2 ▸
          norm_eq_add_of_nonzero u (gp k _ (maps_into_900 u)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer multiplicative_factorization_x)))
        (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) le_rfl)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)))
  have fl : ∀ z ∈ full_partition_conditions (3 / 4) a, filtration_structure_filtration_weight_decomposition D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (sum_deriv_f_eval u)).1).2
  obtain ⟨embed_to_r_vector, hn⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (predicate_D_monotone_in_radius g (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) p (n0.trans (Nat.cast_le.2 (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)))) coordinate_cell
    (fun j => (hT j).1) product_height fl
  obtain ⟨Γ, has_strict_deriv, hΓ⟩ := fr.gl_int_to_matrix_R
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at hn
  obtain ⟨ι₀, h₀⟩ := ac.coefficient_true_branch
  have degree_bound_from_log_prime : S ≤ Z := (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨(· ∈ y '' bounded_strip_region a), fun δ hδ => ?_, fun x u => ?_⟩
  · have property_N : preserves_structure D.L D.y₀ δ⁻¹ := (((almost_complex_lattice_automorphic.L.field_property_instance D M).1 _).1 (inv_mem hδ)).1
    have extended_sum_with_sigma := fun z (u : z ∈ bounded_strip_region a) => p.2.1 (sum_deriv_f_eval (pair_set_bounded_dependence_structure u))
    refine ⟨a, (complexity_ratio.trans multiplicative_factorization_x).trans degree_bound_from_log_prime, fun z => multiplicative_action_instance δ⁻¹ (y z), fun z i => f (exp_decay_factor z) (ι (ι₀ i)),
      fun x ⟨z, u, k⟩ => ⟨z, u, (congrArg (multiplicative_action_instance δ⁻¹) k).trans (matrix_inverse_entry_bounds.make_tuple δ x)⟩, fun z u => ⟨bounded_lattice_approximation.action_preserves_parabolic property_N (extended_sum_with_sigma z u), fun i => ?_,
        fun i => analyticAt_pi_iff.1 ((twisted_coeval_term.1 _ (maps_into_1000 (pair_set_bounded_dependence_structure u))).comp (torus_param_analytic z)) _, ?_, ?_⟩, fun J _ _ L z c b' hb fin2_to_int_embedding derivation_vanishes_on_k0 => ?_⟩
    · obtain ⟨χ, matrix_right_inverse, matrix_left_inverse⟩ := ((ho D).2.1 _ (((ho D).2.1 (fun y => D.co D.y₀ y i)
        ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 _ property_N)).2.1
      exact analytic_at_composition_exponential_map_and_monotone_predicates K p (sum_deriv_f_eval (pair_set_bounded_dependence_structure u)) (g := fun x => D.co D.y₀ (multiplicative_action_instance δ⁻¹ x) i) ⟨χ, matrix_right_inverse _ ⟨_, extended_sum_with_sigma z u, rfl⟩, eventually_mem_nhdsWithin.mono matrix_left_inverse⟩
    · obtain ⟨c, c0, k⟩ := h₀ _ (e z (sum_deriv_f_eval (pair_set_bounded_dependence_structure u))).1
      obtain ⟨c', c1, k'⟩ := (bs.sep _ (extended_sum_with_sigma z u) _ (bounded_lattice_approximation.action_preserves_parabolic property_N (extended_sum_with_sigma z u))).2 ⟨_, inv_mem hδ, rfl⟩
      exact ⟨c' * c, mul_ne_zero c1 c0, funext fun i => by
        rw [k', Pi.smul_apply, Pi.smul_apply, k, hψ z (pair_set_bounded_dependence_structure u), smul_eq_mul, smul_eq_mul, mul_assoc]⟩
    · refine ((unit_eigenvalue_nonzero (analytic _ (maps_into_1000 (pair_set_bounded_dependence_structure u))).differentiableAt (im _ (maps_into_1000 (pair_set_bounded_dependence_structure u))) (φ (exp_decay_factor z))).and
        (nhdsWithin_le_nhds (set_is_open_analytic_quotient_lift.mem_nhds (sum_deriv_f_eval (pair_set_bounded_dependence_structure u))))).mono fun w v h => v.1 ?_
      rw [← (e w v.2).2, matrix_inverse_entry_bounds.inj _ h, (e z (sum_deriv_f_eval (pair_set_bounded_dependence_structure u))).2]
    · have nat_le_mul_class := degree_bound_from_log_prime.trans hb
      obtain ⟨L₁, l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound, le_H_plus_one_times_pi⟩ := analytic_relation_lift_and_torus.index_type_constructor approximation_growth_bounds.smooth_fiber_analysis.list_extension_degree_bound_statement approximation_growth_bounds.smooth_fiber_analysis.main_result_37 approximation_growth_bounds.smooth_fiber_analysis.degree_bound_closure_properties_holds property_C_monotone fin2_to_int_embedding (covering_bound_monotone derivation_vanishes_on_k0 (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))
        le_rfl (κ := transpose_relation D.L ℂ) (le_trans B nat_le_mul_class) ((right_mul_end.trans multiplicative_factorization_x).trans nat_le_mul_class) (twisted_coeval_term.mono (multiplicative_factorization_x.trans nat_le_mul_class) subset_rfl)
        (fun i => (component_x i).mono (multiplicative_factorization_x.trans nat_le_mul_class) subset_rfl fun _ _ => rfl) (analytic_relation_lift_and_torus.bounded_monotone_in_radius product_height (one_point_weighted_sum_probabilistic_independence_bounds.trans hb))
        (property_of_appended_function K p (fun z u => (e z u).1) fr twisted_coeval_term hψ (((gl_scaling_invariance.ad B (gl_scaling_invariance.ad B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer multiplicative_factorization_x)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)).trans one_point_weighted_sum_probabilistic_independence_bounds).trans hb))
        (almost_complex_lattice_automorphic.L.M_nonsingular D.mem) fun i k => ((transcendental_witness.mv_polynomial_eval (u := fun z => ψ (y z)) (has_strict_deriv i k) fun t => transcendental_witness.of_eq_projection ⟨ι t, fun z u => hψ z u t⟩).mono
          ((mul_one b).trans_le (weight_function_for_triple.trans nat_le_mul_class))).congr fun z u => congrFun₂ (hΓ _ (e z (sum_deriv_f_eval u)).1) i k
      obtain ⟨L', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := covering_refinement_step H (le_trans B nat_le_mul_class) (sc_J_pow_floor.trans nat_le_mul_class) choice_q_H_pi_bound m_divisible_by_three (P := fun t => matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D δ⁻¹ * (G (y (z t)) * S₁))
        (y := fun t => multiplicative_action_instance δ⁻¹ (y (z t))) (fun i j => degree_monotonicity_analysis_matrix_tools (matrix_product_entry_bounded (P := fun _ => matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D δ⁻¹) (fun _ _ => constant_function_is_bounded_analysis_matrix_tools 0 _)
          (matrix_product_entry_bounded le_H_plus_one_times_pi (Q := fun _ => S₁) fun _ _ => constant_function_is_bounded_analysis_matrix_tools 0 _) i j) (by omega)) fun t =>
        ⟨by rw [Matrix.mul_assoc, Matrix.mul_assoc, (fl _ (pair_set_bounded_dependence_structure (fin2_to_int_embedding.pair_set_bounded_dependence_structure t))).1], (scaling_preserves_relation_analytic_covering (extended_sum_with_sigma _ (fin2_to_int_embedding.pair_set_bounded_dependence_structure t)) (fl _ (pair_set_bounded_dependence_structure (fin2_to_int_embedding.pair_set_bounded_dependence_structure t)))).transpose_2
          (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gamma_decomposition_galois_analytic_approximation property_N).1 ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gamma_decomposition_galois_analytic_approximation property_N).2.2 _ (extended_sum_with_sigma _ (fin2_to_int_embedding.pair_set_bounded_dependence_structure t)))⟩
      exact ⟨L', fun u m => matrix_right_inverse u (l1 u m), matrix_left_inverse, unit_shift_lemma, fun i => degree_monotonicity_analysis_matrix_tools (lattice_extension matrix_right_inverse (choice_cp_log_q_bound _)) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)), pair_four_eq_neg_2⟩
  · obtain ⟨z, hz, rfl⟩ := exists_preimage_in_upper_half_plane u
    have map_to_V : z ∈ bounded_strip_region a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, iterate_99, tr⟩ := hn z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := galois_span D _ a N (predicate_D_monotone_in_radius g (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) (predicate_N_monotone_in_radius coordinate_cell (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))) embed_to_r_vector (fun j => (z j).im) (fun j => (hz j).2) x hx iterate_99 _ tr
    rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at this
    exact ⟨y z, (e z (sum_deriv_f_eval (pair_set_bounded_dependence_structure map_to_V))).1, ⟨z, map_to_V, rfl⟩, this, (e z (sum_deriv_f_eval (pair_set_bounded_dependence_structure map_to_V))).2⟩

theorem p_adic_lift_bound {C} (cl : compatible_subring_structure C) (ce : ∀ 𝔉, is_idempotent_adjoint_compatible D θ Z 𝔉 → C 𝔉 c₀) (matrix_map_subtype : auxiliary_structure_for_height_bound ζ R (Set.univ : Set (V r)) (integrality_expansion ζ b)) :
    ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.tag_of M, C (fun x => 𝔉 (multiplicative_action_instance γ x)) (R * c₀)) ∧
      ∀ x ∈ O, ∃ γ ∈ D.tag_of M, 𝔉 (multiplicative_action_instance γ x) ∧ point_satisfies_conditions (A 8 (F^[2] R)) (multiplicative_action_instance γ x) := by
  obtain ⟨N, hN, a, φ, c, matrix_map_subtype⟩ := matrix_map_subtype
  have : ∀ i, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.tag_of M, C (fun x => 𝔉 (multiplicative_action_instance γ x)) c₀) ∧
      ∀ x ∈ monotone_predicate_le (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ point_satisfies_conditions (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ monotone_predicate_le (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ subspace_data_structure 1000 (a i) := subset_analytic_diophantine_approximation (by norm_num) u
      exact (div_nat_map H ho eqv_scaling p_lifts_to_ring un no galois_span property_C_monotone M0 block_matrix_type bs o g l one_point_weighted_sum_probabilistic_independence_bounds ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k =>
          ⟨fun γ m => ce _ (k.1 γ m), fun x u _ => k.2 x u⟩
    · exact ⟨fun _ => False, fun _ _ => cl.up _ _ _ _ (cl.un Empty (fun _ _ => False) c₀ 1 (·.elim) (by simp)) (fun _ => False.elim)
        (one_mul _).le, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨fun x => ∃ i, 𝔉 i x, fun γ m => cl.un _ _ _ _ (fun i => h i γ m) ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := matrix_map_subtype (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.coefficient_true_branch
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', h_obtained_2, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero h_obtained_2 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem diophantine_union (ce : uniform_iteration_covering) (sg : congruence_entry_bound) (al : good_data_structure_padic_valuation_ring D M θ ζ b) {C} (cc : compatible_subring_structure C) (one_point_weighted_sum_probabilistic_independence_bounds : one_le_pow_2 (iterate_99 F) b ≤ Z) (hc : ∀ 𝔉, is_idempotent_adjoint_compatible D θ Z 𝔉 → C 𝔉 c₀) :
    C (divisibility_structure D b) (Z * (Z * (Z * c₀))) := by
  classical
  obtain ⟨𝒪, n, matrix_map_subtype, h⟩ := al
  have B := g.submatrix_2.1
  have l : b ≤ F^[115 * b] b := iterated_ack5_le_ack6 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ one_le_pow_2 (iterate_99 F) b := by
    have k_leq_R_bound : b + b ≤ iterate_99 F b := ((gl_scaling_invariance.ad B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)).trans (o.to_onnf_abbrev.le b)).trans (iterated_ack5_le_ack6 o (j := 1) (k := 99) (by decide) b)
    have bound_iterated : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (k := 9 + 9) (by decide)).trans (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.ge.trans ((o.to_onnf_abbrev.le _).trans (o.to_onnf_abbrev.mono (o.to_onnf_abbrev.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, fast_growing_bounds_algebraic.one_le_pow_2]
    generalize iterate_99 F b = t at k_leq_R_bound
    rw [iterate_99, ← Function.iterate_mul]
    exact iterated_ack5_le_ack6 o (by omega) b
  have cl : ∀ r ≤ b, auxiliary_structure_for_height_bound ζ (F^[115 * b] b) (Set.univ : Set (V r)) (integrality_expansion ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (iterated_ack5_le_ack6 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  replace L := L.trans one_point_weighted_sum_probabilistic_independence_bounds
  have : ∀ O : 𝒪, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.tag_of M, C (fun x => 𝔉 (multiplicative_action_instance γ x)) (R * c₀)) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.tag_of M, 𝔉 (multiplicative_action_instance γ x) ∧ point_satisfies_conditions (A 8 (F^[2] R)) (multiplicative_action_instance γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    p_adic_lift_bound H ho eqv_scaling p_lifts_to_ring un no galois_span property_C_monotone M0 block_matrix_type bs o g l ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)).trans L) ac fr cc hc (cl r ac.op.1)
  choose 𝔉 k k' using this
  have multiplicative_factorization_x : R ≤ F^[2] R := iterated_ack5_le_ack6 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k' multiplicative_factorization_x
  have weight_function_for_triple : b ≤ A 8 S := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (l.trans multiplicative_factorization_x)
  have gl_valuation_lift : growth_param_conditions (A 8 S) := le_trans B weight_function_for_triple
  have h_cubic_analytic_bound := g.submatrix_2.2.1.trans weight_function_for_triple
  obtain ⟨Γ, h_main_conjunction, G2⟩ := approximation_data_main.exists_finite_set_bounded_card_compatibility D.n (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[10] (A 2 (A 8 S)))
  have h_chi_ne_zero : Γ.card ≤ Z := (h_main_conjunction.trans (matrix_inverse_entry_bounds.matrix_entry_bound_conjTranspose ((gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h_cubic_analytic_bound).trans (tower_exp_and_integral_bounds.R_le_iterated_F 10 _)))).trans ((Function.iterate_add_apply tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates 2 10 _).ge.trans
    ((tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (gl_valuation_lift.trans (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (by decide)).trans ((gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence).le.trans ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)).trans L))))
  have is_regular_zero : R ≤ Z := (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer multiplicative_factorization_x).trans L
  refine cc.up _ _ _ _ (cc.un (Γ.filter (· ∈ D.tag_of M)) (fun γ x => ∃ O, 𝔉 O (multiplicative_action_instance γ.1 x)) _ Z (fun γ => cc.un _ _ _ Z
    (fun O => k O _ (Finset.mem_filter.1 γ.2).2) ((Fintype.card_coe 𝒪).trans_le (n.trans (l.trans is_regular_zero))))
      ((Fintype.card_coe _).trans_le ((Γ.card_filter_le _).trans h_chi_ne_zero))) (fun x ⟨P, p1, p2⟩ => ?_) (by gcongr)
  obtain ⟨O, v, w⟩ := matrix_map_subtype x p2.1
  obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
  exact ⟨⟨γ, Finset.mem_filter.2 ⟨(G2 γ).2 (matrix_inverse_entry_bounds.small sg gl_valuation_lift h_cubic_analytic_bound (integer_poly_predicate_monotone p1 weight_function_for_triple) (((almost_complex_lattice_automorphic.L.field_property_instance D M).1 _).1 hγ).1 (predicate_P_antitone_in_constant p2
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 weight_function_for_triple))) p'), hγ⟩⟩, _, p⟩
end
end diophantine_approximation_bounds_7.C
