import Proofs.lie_algebra_cone_structure
import Proofs.phragmen_lindelof_decay
import Proofs.lie_norm_main_result
import Proofs.approximation_covering

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
open Matrix Complex Filter Topology
open W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level image_density_property uniformly_expressible_family shift_le_out auxiliary_structure_parametric_polynomial_construction_3)
open N (is_good_transform is_fixed_point_condition)
open N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (inverse_branch_def inverse_branch_satisfies_equation co_exp_ad_eq_xi trace_via_single_entries hom_composition_action e2_is_unit norm_identity_upper_half_plane e2_at_zero_is_one family_in_subalgebra real_inverse_unique analytic_composition_real_to_complex indicator_nnreal_module_map_teichmuller)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (vector_x gamma_decomposition_galois_analytic_approximation zero_mem_V)
open U
open scoped N.special_point_condition
open Metric
open matrix_entrywise_analytic_complex_structure_analytic_matrices (main_arithmetic_geometry_results)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition group_action_preserves_subset)
open group_action_analytic_solution (chart_data_structure)
open W (prime_span_is_prime derivation_as_end)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k w : ℕ} {f g : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ}

theorem computable_pred_exists_mem_list_computable_function_closure_5 {δ : ℝ} (h : 0 < δ) (m : ℕ) : ∃ C, ∀ σ : ℝ, 0 ≤ σ → Real.exp (-(δ * σ)) * (1 + σ) ^ m ≤ C :=
  ⟨m.factorial * Real.exp δ / δ ^ m, fun σ z => by
    have := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (δ * (1 + σ)) (by positivity) m)
    rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_left_comm,
      ← Real.exp_add, mul_comm (1 + σ), show δ * σ + δ = δ * (1 + σ) by ring]
    exact this⟩
theorem bounded_on_compartment (M0 : 0 < M) (h : D.symplectic_change_of_basis M k f) (u : auxiliary_structure_parametric_polynomial_construction_3 D k f) (a : D.cone_data_approximation_admissibility) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, eta_pos, O, nhds_eventually, o', -, H⟩ := block_embed D M a a.K M0 a.annihilator_is_zero.1 a.annihilator_is_zero.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  obtain ⟨tiling_type, bound_iterated, k_leq_R_bound⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.analytic_factorization_by_coordinates (isOpen_ball.prod nhds_eventually) a1 (fun p m j e => a3 u p m ⟨j, e⟩) Finset.univ
  have δ0 : 0 < Real.pi / M := by positivity
  have block_extract_lower_right := Set.prod_mono (closedBall_subset_ball (x := (0 : Fin a.m → ℂ))
    (Real.one_lt_exp_iff.2 (show 0 < Real.pi * η / M by positivity))) o'
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.annihilator_is_zero.1.image_of_continuousOn (((prod_pow_units D).1 _ zero_mem_V).1.mono a.annihilator_is_zero.2))
    ).exists_bound_of_continuousOn (bound_iterated.continuousOn.mono block_extract_lower_right)
  obtain ⟨B, b, e_base_sequence, hB⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_norm_polynomial_bound a small_nats_distinct_mod_p_private
  obtain ⟨E, hE⟩ := computable_pred_exists_mem_list_computable_function_closure_5 δ0 (b * k)
  refine ⟨|C| * B ^ k * E, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have q : ∀ j, ‖matrix_quadratic_form_bounds.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi / M * t j)) := fun j => by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ex_norm_formula_analytic_inverse_branch M0, I_mul_im, ofReal_re]
  have m : ((fun j => matrix_quadratic_form_bounds.ex (I * t j / (2 * M))), D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (q j).trans_le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg δ0.le (t0 j))))), x, hx, rfl⟩
  have s0 : 0 ≤ ∑ j, t j := Finset.sum_nonneg fun j _ => t0 j
  have n : ‖fun j => I * t j‖ ≤ ∑ j, t j := (pi_norm_le_iff_of_nonneg s0).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (t0 j)]
    exact Finset.single_le_sum (fun j _ => t0 j) (Finset.mem_univ j)
  have shift_two := (hB _ x (a.annihilator_is_zero.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right n 1) b) e_base_sequence)
  rw [← a2 x (a.annihilator_is_zero.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => by rw [I_mul_im, ofReal_re]; linarith [t0 j]) tr, k_leq_R_bound _ (block_extract_lower_right m), norm_mul,
    norm_mul, norm_pow, norm_prod]
  simp only [q]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ((hC _ m).trans (le_abs_self C)) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) shift_two k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_left (hE _ s0) (by positivity)))
  rw [mul_pow, ← pow_mul]
  ring
theorem class_from_div3 (matrix_map_subtype : matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.covering_condition_graded_module_integrality) (M0 : 0 < M) (d : 3 ∣ M) (h : D.symplectic_change_of_basis M k f) (u : auxiliary_structure_parametric_polynomial_construction_3 D k f) : shift_le_out D k f := by
  obtain ⟨𝒞, f1, f2, -⟩ := matrix_map_subtype D M M0 d
  choose C hC using bounded_on_compartment M0 h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C' ^ 2, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← norm_sq_of_G_eq_j_times_v, ← function_invariant_under_group_action_phragmen_lindelof_decay h i m]
  exact pow_le_pow_left₀ weight_function_nonneg_phragmen_lindelof_decay ((ball_bounds (group_action_preserves_subset (membership_implies_condition i) m)).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))) 2
theorem pderiv_equals (c : chart_data_structure D) (h : D.smooth_decay_condition f) (hy : y ∈ D.X) (v : Fin c.N → ℂ) :
    prime_span_is_prime D (c.B *ᵥ v) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) v := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (differentiable_at_composition_phragmen_lindelof_decay c h m).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • v) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
theorem determinant_growth_class (product_height : group_action_analytic_solution.m_property) (matrix_map_subtype : matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.covering_condition_graded_module_integrality) (c : chart_data_structure D) (M0 : 0 < M) (d : 3 ∣ M) {N : ℕ} (e : N = c.N) {β : Fin N → vec_2 D.n ℂ}
    (hβ : ∀ i, D.pm D.y₀ *ᵥ β i = β i) {s : Fin (N + 1) → vec_2 D.n ℝ → ℂ} (h : ∀ i, D.symplectic_change_of_basis M k (s i))
    (hg : ∀ y, g y = (of fun j => (Fin.cons (s j y) fun i => prime_span_is_prime D (β i) (s j) y : Fin (N + 1) → ℂ)).det) :
    D.symplectic_change_of_basis M (k * (N + 1) + 1) g ∧ shift_le_out D (k * (N + 1) + 1) g := by
  subst e
  choose v boolean_component_weight using fun i => group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c adjoin_matrix e_is (β i)
  have F : D.symplectic_change_of_basis M ((c.N + 1) * k + 1) (W_x_T_l c s) := group_action_analytic_solution.bordered_matrix_and_killing_form.growth_rate_existence adjoin_matrix e_is product_height D c M k s h
  obtain ⟨C, b⟩ := class_from_div3 matrix_map_subtype M0 d F (wronskian_growth_bound c M0 h)
  have e : ∀ y ∈ D.X, g y = W_x_T_l c s y * (of v)ᵀ.det := fun y m => by
    rw [hg, W_x_T_l, group_action_analytic_solution.bordered_matrix_and_killing_form.det_bordered_scaling (s := 1) (μ := 0) (x := fun i => s i y) (l := fun i => (fderiv ℂ (fun v => s i (c.pt v)) (c.cd y)).comp
      (LinearMap.toContinuousLinearMap (of v)ᵀ.mulVecLin)) (fun i => (one_mul _).symm) fun i u => by
        rw [one_mul, Pi.zero_apply, mul_zero, add_zero]; rfl, one_pow, one_mul]
    refine congrArg det (congrArg of (funext fun j => congrArg _ (funext fun i => ?_)))
    rw [← hβ, ← boolean_component_weight, pderiv_equals c (h j).1.1 m]
    exact congrArg _ (mulVec_single_one (of v)ᵀ i).symm
  rw [mul_comm k]
  exact ⟨⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X (f := (of v)ᵀ.det • W_x_T_l c s) ((symplectic_family_condition D).smul_mem F.1 _) fun y m => (e y m).trans (mul_comm _ _),
    fun γ i y m => by rw [e _ (group_action_preserves_subset (membership_implies_condition i) m), e y m, F.2 γ i y m, mul_assoc]⟩, C * ‖(of v)ᵀ.det‖ ^ 2, fun y m => by
      rw [e y m, norm_mul, mul_pow, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (b y m) (sq_nonneg _)⟩
theorem tail_span (nm : ackermann_growth_bounds_3) (a : D.cone_data_approximation_admissibility) (S : ℝ) : ∃ R, ∀ t : vec_2 a.m ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ a.K, ∀ y, is_fixed_point_condition D (G a t I) x y →
    inner_product_of_Z_up D y * ‖D.twisted_determinant (G a t I) x‖ ^ 2 ≤ S → ‖y‖ ≤ R := by
  obtain ⟨c, c0, nm⟩ := nm D.n
  obtain ⟨C, e, b, -⟩ := (small_nats_distinct_mod_p_private D).2.2.2.2
  obtain ⟨R, hR⟩ := a.annihilator_is_zero.1.isBounded.exists_norm_le
  obtain ⟨μ, mu_is_nonzero, hμ⟩ := N.matrix_exponential_convergence.real_quadratic_operator D a.K a.annihilator_is_zero.2 a.annihilator_is_zero.1
  refine ⟨R + √(|C| * (1 + R) ^ e * S * c / μ), fun t t0 x m y tr s => ?_⟩
  have hx := a.annihilator_is_zero.2 m
  have r := hR x m
  have height_zero_real := (norm_nonneg x).trans r
  obtain ⟨n1, shift_two, -⟩ := nm D le_rfl y tr.1 x hx
  have kappa_injective : 1 ≤ |C| * (1 + R) ^ e * inner_product_of_Z_up D x := (b x hx).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg C)) (weight_positive_phragmen_lindelof_decay hx).le)
  have matrix_right_inverse := norm_monotone_on_imaginary_axis hx (option_elim_position_map hx t0) (t := 2 * I.im) zero_le_one (by simp)
  have matrix_left_inverse := reduce_mod_n_eq_map hx tr
  rw [ofReal_one, mul_one] at matrix_right_inverse
  rw [abs_le_one_cases hx tr] at s
  have p0 := (norm_pos_iff.2 (nonzero_phragmen_lindelof_decay hx tr)).trans_le matrix_right_inverse
  have unit_shift_lemma : inner_product_of_Z_up D x ≤ S * t_pow_r_eq D y x := (le_of_mul_le_mul_right (matrix_left_inverse.ge.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) matrix_right_inverse 2) n1.le).trans_eq (by ring))) p0).trans (mul_le_mul_of_nonneg_right s n1.le)
  have d := hμ x m (y - x)
  have c1 : (0 : ℝ) < c := by positivity
  have d0 : 0 ≤ coercion_difference D x y / c := div_nonneg (le_trans (by positivity) d) c1.le
  have spec_condition_a : 0 ≤ |C| * (1 + R) ^ e := by positivity
  generalize |C| * (1 + R) ^ e = T at kappa_injective spec_condition_a
  have pair_four_eq_neg_2 : coercion_difference D x y / c ≤ T * S := by
    linarith [mul_le_mul_of_nonneg_right (kappa_injective.trans (mul_le_mul_of_nonneg_left unit_shift_lemma spec_condition_a)) (add_nonneg zero_le_one d0),
      mul_le_mul_of_nonneg_left shift_two (mul_nonneg spec_condition_a (p0.le.trans s))]
  linarith [Real.le_sqrt_of_sq_le ((le_div_iff₀' mu_is_nonzero).2 (d.trans ((div_le_iff₀ c1).1 pair_four_eq_neg_2))), norm_sub_norm_le y x]
theorem bounded_sublevel_set_implies_bounded_domain (nm : ackermann_growth_bounds_3) {a : D.cone_data_approximation_admissibility} (p : w * k ≠ 0) (l : main_arithmetic_geometry_results a k f) {C' : ℝ} (h : ∀ y ∈ D.X, ‖f y ^ w‖ ≤ C' * ‖g y‖ ^ k) (C : ℝ) :
    ∃ R, ∀ y ∈ a.set, p_adic_norm_formula D w g y < C → ‖y‖ ≤ R := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨R, r⟩ := tail_span nm a (1 + (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2)
  refine ⟨R, fun y ⟨t, t0, x, m, tr⟩ s => r t t0 x m y tr ?_⟩
  have matrix_right_inverse := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
    (l x m _ y (fun j => by simpa using t0 j) tr) w).trans ((norm_pow _ _).ge.trans (h y tr.1))) 2
  have matrix_left_inverse := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ weight_function_nonneg_phragmen_lindelof_decay s.le 2) k
  have g_at_base := (weight_positive_phragmen_lindelof_decay tr.1).le
  rw [norm_sq_of_G_eq_j_times_v] at matrix_left_inverse
  change inner_product_of_Z_up D y * ‖D.twisted_determinant (D.e2 (a.cone_vector fun j => I * t j)) x‖ ^ 2 ≤ _
  generalize ‖D.twisted_determinant (D.e2 (a.cone_vector fun j => I * t j)) x‖ = J at matrix_right_inverse
  have unit_shift_lemma : (inner_product_of_Z_up D y * J ^ 2) ^ (w * k) ≤ (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2 := (le_div_iff₀ (by positivity)).2
    (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right matrix_right_inverse (pow_nonneg g_at_base (w * k))).trans
      (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left matrix_left_inverse (sq_nonneg C')).trans_eq (by ring)))))
  exact (le_total _ 1).elim (fun q => q.trans (le_add_of_nonneg_right (by positivity))) fun q =>
    ((le_self_pow₀ q p).trans unit_shift_lemma).trans (le_add_of_nonneg_left zero_le_one)

theorem coannihilator_map_to_series (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (product_height : group_action_analytic_solution.m_property) (matrix_map_subtype : matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.covering_condition_graded_module_integrality) (nm : ackermann_growth_bounds_3) : compact_escape_bound := fun D M w r z β J M0 d hz hβ => by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  refine and_assoc.1 ⟨determinant_growth_class product_height matrix_map_subtype c M0 d (smoothness_elimination_density.lie_algebra_main.lie_def_norm_eq adjoin_matrix e_is c) hβ.2 (fun j => hz (J j)) fun _ => rfl, fun C w_is_grade_zero h => ?_⟩
  obtain ⟨𝒞, f1, f2, l_fixes_vector_c⟩ := matrix_map_subtype D M M0 d
  have n : ∀ y, ‖(‖z y‖ : ℂ)‖ = ‖z y‖ := fun y => by rw [norm_real, norm_norm]
  have : ∀ a ∈ 𝒞, ∃ R, ∀ y ∈ a.set, p_adic_norm_formula D w (fun y => ‖z y‖) y < C → ‖y‖ ≤ R := fun a m => by
    obtain ⟨k, f, kappa_injective, hf, l⟩ := l_fixes_vector_c a m
    obtain ⟨C', b⟩ := h k (f ^ w) ⟨(symplectic_family_condition D).pow_mem hf.1 w, fun γ i y m => by
      rw [Pi.pow_apply, Pi.pow_apply, hf.2 γ i y m, mul_pow, ← pow_mul, mul_comm k]⟩
    exact bounded_sublevel_set_implies_bounded_domain nm (mul_pos w_is_grade_zero kappa_injective).ne' l (C' := C') (fun y m => by rw [n]; exact b y m) C
  choose! R hR using this
  obtain ⟨R', hR'⟩ := (f1.image R).bddAbove
  refine ⟨D.X ∩ closedBall 0 R', Set.inter_subset_left, (isCompact_closedBall _ _).inter_left (adjoin_matrix _ D.L _ D.mem).2.2.2.1,
    fun y m => not_lt.1 fun s => m.2 ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m.1
  refine ⟨γ⁻¹, inv_mem i, multiplicative_action_instance γ y, ⟨group_action_preserves_subset (membership_implies_condition i) m.1, mem_closedBall_zero_iff.2 ((hR a ha _ q ?_).trans (hR' ⟨a, ha, rfl⟩))⟩, by
    rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one]⟩
  rwa [equivariant_value_invariance (membership_implies_condition i) m.1 (by
    rw [n, n, show z (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w • z y from funext fun l => (hz l).2 γ i y m.1, norm_smul, norm_pow]), p_adic_norm_formula, n]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
