import Proofs.analytic_derivative_composition
import Proofs.implies_main_result
import Proofs.symmetric_matrix_parametrization
import Proofs.symmetric_matrix_coefficient_param

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g : ℕ}

theorem matrix_function_existence (weighted_step_sum : analytic_framework_hypotheses) (twisted_eval_hom : p_henselian_separation_property) (shift_deriv : ring_homomorphism_transfer) (alg : existence_of_algebraic_dependence_polynomial) {M b : ℕ} (h_mu_property : good_function_structure_probabilistic_independence_bounds g M b) :
    ∃ (φ : Option (triangular_action_conditions g M) → upper_triangle_function g → ℂ), ∃ δ s, (∀ a, φ (some a) = real_to_complex M a) ∧ structural_conditions M (E 2 b) φ (min_gap_nnreal M) δ (exists_renaming_subgroup M) s := by
  classical
  have hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M := ⟨h_mu_property.low, dvd_trans ⟨16, rfl⟩ h_mu_property.dvd⟩
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := twisted_eval_hom g M hM
  obtain ⟨analytic, d⟩ := shift_deriv g M hM
  have op : IsOpen (divisibility_structure g) := (weighted_step_sum g).2.2.2.2.1
  have f_preserves_bound := h_mu_property.tower_one_lower_bound
  have gb := h_mu_property.g_le_b
  set N := Fintype.card (finset_inr_univ g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have h_sc_reaches : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ iterated_power_tower_bounded_height_finiteness 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (iterated_op_monotone (show 2 ≤ 3 by norm_num) (g + 8)).trans (h_mu_property.low.trans h_mu_property.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have card_le_two_pow_T : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (le_one_of_le_enum f_preserves_bound (((Le.le_of_le_R le_rfl).mul Le.rational_num_bound).Le_antitone h))
  have index_three : 65536 ≤ b := f_preserves_bound
  let φ : Option (triangular_action_conditions g M) → upper_triangle_function g → ℂ := fun o => o.elim (fun v => (weighted_sum_construction_probabilistic_independence_bounds M v).det⁻¹) (real_to_complex M)
  have fin_n_vector : ∀ {k f}, transcendental_witness (real_to_complex M) k f → transcendental_witness φ k f := fun h => h.rename some fun _ => rfl
  have pd : transcendental_witness (real_to_complex M) (N * 200) fun v => (weighted_sum_construction_probabilistic_independence_bounds M v).det := transcendental_witness.det fun p k => (d p).2.1 k
  have w_field_2 : ∀ v ∈ divisibility_structure g, (weighted_sum_construction_probabilistic_independence_bounds M v).det ≠ 0 := fun v boolean_component_weight => (g_inverse_lipschitz v boolean_component_weight).2.2.1
  have project_onto_lie_g : ∀ k p, transcendental_witness φ (1 + N * 200) fun v => (weighted_sum_construction_probabilistic_independence_bounds M v)⁻¹ k p := fun k p =>
    ((transcendental_witness.projection_2 (φ := φ) none).mul (fin_n_vector (transcendental_witness.det (A := fun v => (weighted_sum_construction_probabilistic_independence_bounds M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [transcendental_witness.const _, (d i).2.1 j]))).congr fun v _ => inverse_entry_formula_theta_series_analytic_framework _ k p
  let δ : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g := fun k v => ∑ p, (weighted_sum_construction_probabilistic_independence_bounds M v)⁻¹ k p • shifted_basis_vector M p v
  have fd : ∀ (f : upper_triangle_function g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (weighted_sum_construction_probabilistic_independence_bounds M v)⁻¹ k p * fderiv ℂ f v (shifted_basis_vector M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analytic_derivative_composition (X := 0) (b' := 0) op analytic (fun a => (transcendental_witness.const 0).congr fun _ _ => by simp) pd).1
  choose Ω h_omega_exists sym_implies using fun p => (d p).2.2
  refine ⟨φ, δ, fun v => (spec_condition_a M v)⁻¹, fun _ => rfl, ?_, ?_, e1, fun k v boolean_component_weight => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (weighted_sum_construction_probabilistic_independence_bounds M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v boolean_component_weight i j => ?_⟩, fun v boolean_component_weight => ?_,
    fun i j v boolean_component_weight => ?_, ?_, fun c => ⟨some (.inl c), fun v boolean_component_weight => ⟨inv_ne_zero (nonvanishing_of_opaque_evaluation twisted_eval_hom hM boolean_component_weight 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact h_mu_property.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (le_one_of_le_enum f_preserves_bound ?_)
    repeat' first | exact Le.le_of_le_R hm | exact Le.le_of_le_R gb | (apply Le.self_2; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v boolean_component_weight => (ad v boolean_component_weight).fun_inv (w_field_2 v boolean_component_weight), analytic a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (w_field_2 v boolean_component_weight).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, transcendental_witness φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (shifted_basis_vector M p v) := fun p => by
      rcases a with _ | a
      · refine (((fin_n_vector (analytic_derivative_composition op analytic (d p).1 pd).2).mul ((transcendental_witness.projection_2 none).mul (transcendental_witness.projection_2 none))).neg_2).congr fun v boolean_component_weight => ?_
        exact (matrix_analytic_at.comp ⟨ad v boolean_component_weight, rfl⟩ (analyticAt_inv (w_field_2 v boolean_component_weight)) (hasDerivAt_inv (w_field_2 v boolean_component_weight))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (fin_n_vector ((d p).1 a)).mono (by omega)
    exact ((transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun p => (project_onto_lie_g k p).mul (this p)).mono (card_le_two_pow_T (by omega))).congr fun v _ => fd _ k v
  · exact ((transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun p => (project_onto_lie_g k p).mul (fin_n_vector (h_omega_exists p i j))).mono (card_le_two_pow_T (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [sym_implies p v boolean_component_weight, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have exponential_growth_bounds_4 := (g_inverse_lipschitz v boolean_component_weight).2.1
    have h2 := mul_nonsing_inv _ exponential_growth_bounds_4.isUnit
    have h3 : (shifted_basis_orthogonal M v)⁻¹ᵀ * (shifted_basis_orthogonal M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (factorial_power_bound_inductive_growth_and_conjugacy_bounds M v)ᵀ = factorial_power_bound_inductive_growth_and_conjugacy_bounds M v := by ext i j; simp [factorial_power_bound_inductive_growth_and_conjugacy_bounds, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, sym_transpose_eq_self]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [exists_renaming_subgroup, fromBlocks_multiply]
    · simpa [exists_renaming_subgroup, fromBlocks_multiply] using exponential_growth_bounds_4
  · obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := e2 i j v boolean_component_weight
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast card_le_two_pow_T (a := 4) (by omega)
    exact ⟨matrix_right_inverse, matrix_left_inverse.trans this, fun Δ => (unit_shift_lemma Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := alg g M b h_mu_property _ _ (transcendental_witness.const 1) (pd.mono h_sc_reaches) w_field_2
      exact ⟨P, matrix_right_inverse, up matrix_left_inverse, fun v boolean_component_weight => by have := unit_shift_lemma v boolean_component_weight; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := alg g M b h_mu_property _ _ ((transcendental_witness.projection_2 a).mono (by omega)) (transcendental_witness.const 1) fun _ _ => one_ne_zero
      exact ⟨P, matrix_right_inverse, up matrix_left_inverse, fun v boolean_component_weight => by have := unit_shift_lemma v boolean_component_weight; simp only [div_one] at this; exact this⟩
  · rw [← ((weighted_step_sum g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

theorem matrix_block_inverse_formula (M : ℕ) (v : upper_triangle_function g) (i j : Fin g) : shifted_basis_orthogonal M v i j = exists_renaming_subgroup M v (.inr j) (.inr i) ∧
    h_lift_zmod M v i j = (2 * Real.pi * I)⁻¹ * ((exists_renaming_subgroup M v).toBlocks₂₂.det⁻¹ * ((exists_renaming_subgroup M v).toBlocks₂₂.adjugate * (exists_renaming_subgroup M v).toBlocks₂₁) i j) := by
  have a : (exists_renaming_subgroup M v).toBlocks₂₂ = (shifted_basis_orthogonal M v)ᵀ := by simp [exists_renaming_subgroup, fromBlocks_multiply]
  have b : (exists_renaming_subgroup M v).toBlocks₂₁ = (2 * Real.pi * I : ℂ) • (factorial_power_bound_inductive_growth_and_conjugacy_bounds M v * (shifted_basis_orthogonal M v)⁻¹) := by simp [exists_renaming_subgroup, fromBlocks_multiply]
  refine ⟨(congrFun₂ a j i).symm, ?_⟩
  rw [a, b, h_lift_zmod, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.inv_def (shifted_basis_orthogonal M v)ᵀ, Ring.inverse_eq_inv', Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

end approximation_growth_bounds.P

namespace good_triples_height.C
open matrix_quadratic_form_bounds approximation_growth_bounds approximation_growth_bounds.P approximation_growth_bounds.analysis_matrix_tools Matrix
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym)

theorem sym_injective_analytic_parametrization {g : ℕ} {u v : upper_triangle_function g} (e : sym u = sym v) : u = v :=
  funext fun p => (sym_eq_v_of_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (sym_eq_v_of_le _ p.2))

theorem real_valued_map_in_remainder_component {g : ℕ} (t : analysis_matrix_tools.bound_predicate g → ℝ) : reindexed_product_function t ∈ divisibility_structure g := (close_to_implies_psd_and_diag_bound (Metric.mem_closedBall_self (by positivity))).1

theorem positive_sym_membership (g : ℕ) (v : upper_triangle_function g) (h : good_symmetric_matrix (sym v)) : v ∈ divisibility_structure g := by
  obtain ⟨t, e⟩ := surjectivity_onto_symm_matrices (ψ := fun _ => 0) (T := reindexed_product_function) (fun p u _ => ⟨analyticAt_const, by simp, fun Δ => by
    rw [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)⟩) (fun t => ⟨real_valued_map_in_remainder_component t, add_zero _⟩) h
  exact sym_injective_analytic_parametrization e ▸ real_valued_map_in_remainder_component t

theorem opaque_main_parametrization_existence (weighted_step_sum : analytic_framework_hypotheses) (twisted_eval_hom : p_henselian_separation_property) (shift_deriv : ring_homomorphism_transfer) (alg : existence_of_algebraic_dependence_polynomial) (fourier_coefficient_bound_from_nondegeneracy : quality_predicate_fourier_bounds) : main_parametrization_existence_analytic_parametrization_2 := by
  refine ⟨positive_sym_membership, fun g M b₀ h_mu_property => ?_⟩
  obtain ⟨derivation_vanishes_on_k0, adj, lin, -, h_degree_bound_3⟩ := smooth_fiber_analysis.all
  obtain ⟨φ, δ, s, hφ, h⟩ := matrix_function_existence weighted_step_sum twisted_eval_hom shift_deriv alg h_mu_property
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound⟩ := bound_consequences_from_degree (le_R_implies_le_E 2 (h_mu_property.low.trans h_mu_property.le.1))
  have f_preserves_bound : 65536 ≤ E 2 b₀ := h_mu_property.tower_one_lower_bound.E 2
  have block_matrix_assembly : E (1 + 2) b₀ ≤ E 4 b₀ := up le_rfl
  rw [E_add_cancel] at degree_triple square_cubic_bound
  change _ ≤ E 3 b₀ at degree_triple square_cubic_bound
  change E 3 b₀ ≤ _ at block_matrix_assembly
  generalize E 3 b₀ = B at degree_triple square_cubic_bound block_matrix_assembly ⊢
  generalize E 4 b₀ = B' at block_matrix_assembly ⊢
  generalize E 2 b₀ = b at h n1 shift_two degree_triple square_cubic_bound f_preserves_bound
  have bound_iterated : 500 * b ≤ B := by nlinarith
  obtain ⟨T, kernel_structure_data_valuation_integrality_spectral, lie_algebra_padic_definitions, intertwining_matrix_structure_galois_transfer_and_transition_matrices, Ti, subsequence_convergence, topologically_nilpotent_approx⟩ := jacobson_property_holds h.small h.dual
  obtain ⟨L₁, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := mixed_sub derivation_vanishes_on_k0 adj h_degree_bound_3 h n1 degree_triple kernel_structure_data_valuation_integrality_spectral lie_algebra_padic_definitions subsequence_convergence
  obtain ⟨L₂, c1, c2, abs_le_one_cases, main_result_step_three⟩ := matrix_inverse_approximation lin h_degree_bound_3 h n1 shift_two degree_triple square_cubic_bound kernel_structure_data_valuation_integrality_spectral lie_algebra_padic_definitions subsequence_convergence (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (height_bind_le g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    topologically_nilpotent_approx t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  have g2 : ∀ i j, re_im_in_power_of_W L₂ 4 fun t => (exists_renaming_subgroup M (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (lie_algebra_padic_definitions t).1).2
  obtain ⟨L₃, d1, d2, d3, D4_vec_mul_injective⟩ := extend_set_with_inverse_relation adj h_degree_bound_3 (by omega) (show 4 * b ≤ B by omega)
    (degree_monotonicity_analysis_matrix_tools (determinant_bounded g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) abs_le_one_cases main_result_step_three
  refine ⟨analysis_matrix_tools.bound_predicate g, inferInstance, inferInstance, L₃, T, by rw [Fintype.card_sum, two_mul], D4_vec_mul_injective, fun f hf => (d3 f hf).1,
    fun t => ⟨(lie_algebra_padic_definitions t).1, Ti t⟩, fun v boolean_component_weight => (intertwining_matrix_structure_galois_transfer_and_transition_matrices _ boolean_component_weight).imp fun _ => sym_injective_analytic_parametrization, fun p => ?_, fun a => ?_⟩
  · have e : ∀ t, T t p = ((exists_renaming_subgroup M (T t)).toBlocks₂₂.det)⁻¹ *
        ((exists_renaming_subgroup M (T t)).toBlocks₁₂ * (exists_renaming_subgroup M (T t)).toBlocks₂₂.adjugate) p.1.1 p.1.2 := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2, sym_eq_v_of_le _ p.2]
    rw [funext e]
    exact degree_monotonicity_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools d2 (lattice_extension d1 (matrix_product_entry_bounded (fun i j => c2 (.inl i) (.inr j)) (adjugate_entry_bounded g2) _ _)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨P, p1, p2⟩ := fourier_coefficient_bound_from_nondegeneracy g M ⟨h_mu_property.low, dvd_trans ⟨16, rfl⟩ h_mu_property.dvd⟩ a.1 a.2.1 a.2.2 none none
    have e : ∀ t, monomial_to_poly M a (T t, 0) = MvPolynomial.eval (fun c => case_split_complex_function M c (T t)) P := fun t => by
      rw [← p2 _ (lie_algebra_padic_definitions t).1]
      simp only [monomial_to_poly, int_weight_to_lie, dotProduct_zero, Complex.exp_zero, mul_one, show ∀ u, basis_product (g := g) none u = 1 from fun _ => rfl]
    rw [funext e]
    refine degree_monotonicity_analysis_matrix_tools ((h_degree_bound_3 _ L₃ (5 * b) 100 0 0).2.2.2.1 _ (fun c t => case_split_complex_function M c (T t)) P ?_ p1) (by omega)
    rintro (c | c | c)
    · exact degree_monotonicity_analysis_matrix_tools (lattice_extension d1 (lattice_extension c1 (hφ c ▸ a2 (some c)))) (by omega)
    · simp only [case_split_complex_function, Sum.elim_inr, Sum.elim_inl, (matrix_block_inverse_formula M _ c.1 c.2).1]
      exact degree_monotonicity_analysis_matrix_tools (lattice_extension d1 (c2 _ _)) (by omega)
    · simp only [case_split_complex_function, Sum.elim_inr, (matrix_block_inverse_formula M _ c.1 c.2).2]
      exact degree_monotonicity_analysis_matrix_tools (scalar_mult_of_bounded_function _ (product_of_bounded_functions_analysis_matrix_tools d2 (lattice_extension d1 (matrix_product_entry_bounded (adjugate_entry_bounded g2) (fun i j => c2 (.inr i) (.inl j)) _ _))))
        (by rw [Fintype.card_fin]; omega)

end good_triples_height.C
