import Proofs.analytic_growth_bounds
import Proofs.ackermann_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Complex Filter Topology Metric MvPolynomial
open almost_complex_lattice_automorphic.group_action_analytic_solution (twisted_discriminant fderiv_x_eq_matrix_vec_mul)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (membership_preserved_on_X)

theorem hom {r d : ℕ} {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : V r) :
    eval (fun i => c * x i) P = c ^ d * eval x P := by
  simp only [eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by rw [← h (mem_support_iff.1 hm)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring
theorem rational_num_bound {b : ℕ} (h : growth_param_conditions b) : 2 ^ (400 * b) ≤ A 1 b := by
  have := Nat.two_mul_sq_add_one_le_two_pow_two_mul (b / 2 + 1)
  have l : 2 ^ (2 * (b / 2 + 1)) ≤ 2 ^ (b + 5) := Nat.pow_le_pow_right two_pos (by omega)
  have : 400 * b ≤ 2 * (b / 2 + 1) ^ 2 := by
    have a : b ≤ 2 * (b / 2 + 1) := by omega
    have c : 400 ≤ b / 2 + 1 := by unfold growth_param_conditions at h; omega
    nlinarith [Nat.mul_le_mul c a]
  exact (Nat.pow_le_pow_right two_pos (by omega)).trans (N.tower_one_lower_bound b)
theorem binomial_power_inequality {b c j : ℕ} {x : ℝ} (h : 1 ≤ b) (l : b ≤ c) (l' : j ≤ c) (x0 : 0 ≤ x) : (b * (1 + x)) ^ j ≤ nat_poly_bound_growth_bound_predicates c x := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast h
  have : (b : ℝ) ≤ c := by exact_mod_cast l
  exact (pow_le_pow_right₀ (by nlinarith) l').trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem base_structure_exists (K : galois_descent_framework.matrix_inverse_data D) {β : ℂ → vec_2 D.n ℝ} (m : ∀ᶠ u in 𝓝 0, β u ∈ D.X) (a : AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0) :
    DifferentiableAt ℂ (fun u => K.cd (β u)) 0 :=
  ((galois_descent_framework.matrix_flow_and_coordinate_transform.property_z_monotone_in_R K).differentiableAt.comp 0 a.differentiableAt).congr_of_eventuallyEq (m.mono fun u hu => by
    show K.cd (β u) = galois_descent_framework.matrix_flow_and_coordinate_transform.property_z_monotone_in_R K (D.co D.y₀ (β u)); rw [← (K.bij.2 _ hu).2.2, galois_descent_framework.matrix_flow_and_coordinate_transform.B_v_eq_v])

theorem lifted_char_poly_eval (ch : N.arc_relation_property) (property_N : N.structural_axioms) (product_height : group_action_analytic_solution.m_property) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (cast_to_complex : galois_descent_framework.trivial_spectrum) : analytic_torsor_property := by
  intro D K M b k r θ J hb submatrix_2 rho_commutes_with_smul kappa_injective bound_composed bool_flag_fin4 theta_specialization full nu W
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have wf : D.symplectic_change_of_basis M ((k + 1) * (K.N + 1) + 1) (unit_congruence_pair K θ J) := by rw [mul_comm]; exact wo D K.tochart_data_structure M _ _ fun i => theta_specialization (J i)
  refine ⟨wf, ?_⟩
  have iterated_growth : 65536 ≤ b := hb
  have N := (cell_dimension_bound K).trans submatrix_2.1
  have n := submatrix_2.1
  obtain ⟨s, block_extract_lower_right, h1, sU, sZ, sh, co, ht, nz, hd⟩ := existence_of_G0_under_T K J product_height (by omega) submatrix_2.1 rho_commutes_with_smul bound_composed (fun i => (theta_specialization i).1) wf.1 nu
  obtain ⟨e, Ψ, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure⟩ := rho_commutes_with_smul.mid
  have m : approx_condition_D e Ψ := ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩
  have sign_form : (b : ℝ) ≤ s.b := by rw [block_extract_lower_right]; exact_mod_cast b.le_succ
  obtain ⟨matrix_conjugate, cG, h_computable_3, c_in_o, h_chi_ne_zero⟩ := main_smoothness_estimates K (ε := e) (Ψ := Ψ) (by omega) (by omega) (by omega) (fun i j l => by
    rw [norm_intCast]; exact le_trans (by exact_mod_cast submatrix_2.2 i j l) sign_form) (fun i p => ⟨(rho_commutes_with_smul.sz.2 i p).1.trans sign_form,
      (rho_commutes_with_smul.sz.2 i p).2.trans sign_form⟩) (fun i j => ⟨(transfer_integral_closure i j).1.trans sign_form, (transfer_integral_closure i j).2.trans sign_form⟩) co ht hd
  have U : ∀ v, v ∈ s.U ↔ v ∈ K.Ω ∧ unit_factor_of_two K (k + 1) θ J (K.pt v) ≠ 0 := fun v => by rw [sU]; rfl
  have param_bound : ∀ y ∈ D.X, unit_factor_of_two K (k + 1) θ J y ≠ 0 → K.cd y ∈ s.U := fun y hy h =>
    (U _).2 ⟨(K.bij.2 y hy).1, by rwa [(K.bij.2 y hy).2.1]⟩
  have C_r2_times_combined_plus_T_pow : ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, K.cd y ∈ s.U := fun y h =>
    param_bound y h.1 (mul_ne_zero h.2.1 (pow_ne_zero _ h.2.2))
  have P := fun v boolean_component_weight => scaled_y0 K property_N m (nz v boolean_component_weight)
  have vec_concat : ∀ γ ∈ D.tag_of M, ∀ y ∈ D.X, multiplicative_action_instance γ y ∈ D.X ∧ D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ≠ 0 ∧ unit_factor_of_two K (k + 1) θ J (multiplicative_action_instance γ y) =
      D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ ((k + 1) * ((k + 1) * (K.N + 1) + 1 + 1)) * unit_factor_of_two K (k + 1) θ J y := fun γ g y hy => by
    obtain ⟨integer_matrix_one, -, power_p_minus_one_in_closure⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gamma_decomposition_galois_analytic_approximation (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition g)
    refine ⟨(power_p_minus_one_in_closure y hy).1, galois_descent_framework.matrix_flow_and_coordinate_transform.nonvanishing_on_orbit ch property_N hy integer_matrix_one (power_p_minus_one_in_closure y hy), ?_⟩
    rw [unit_factor_of_two, unit_factor_of_two, wf.2 γ g y hy, show θ (multiplicative_action_instance γ y) (J 0) = _ from (theta_specialization (J 0)).2 γ g y hy, matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level]; ring
  have mv : ∀ γ ∈ D.tag_of M, ∃ z, (∀ v ∈ s.U, K.cd (multiplicative_action_instance γ (K.pt v)) ∈ s.U ∧ ((matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ - 1) ^ 3 = 0 → z = matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) ∧
      dominates_via K (trace_norm_weight K θ J) e (K.cd (multiplicative_action_instance γ (K.pt v))) = z * dominates_via K (trace_norm_weight K θ J) e v ∧
      extended_transition_def K (trace_norm_weight K θ J) e Ψ (K.cd (multiplicative_action_instance γ (K.pt v))) * z = extended_transition_def K (trace_norm_weight K θ J) e Ψ v ∧ zᵀ * transpose_relation D.L ℂ * z = transpose_relation D.L ℂ) ∧
      ∀ v ∈ s.U, ∀ q, saturation_set K (trace_norm_weight K θ J) e Ψ (K.cd (multiplicative_action_instance γ (K.pt v))) q = saturation_set K (trace_norm_weight K θ J) e Ψ v q := fun γ g => by
    have a := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition g
    have integer_matrix_one := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gamma_decomposition_galois_analytic_approximation a).1
    have u := mul_nonsing_inv _ integer_matrix_one.1
    have denominator_nonzero_modular_units_actions : ∀ v ∈ s.U, K.cd (multiplicative_action_instance γ (K.pt v)) ∈ s.U := fun v boolean_component_weight => by
      obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := vec_concat γ g _ (K.bij.1 v ((U v).1 boolean_component_weight).1).1
      exact param_bound _ delta_x_expansion_sum (h_main_implication ▸ mul_ne_zero (pow_ne_zero _ delta_eq_difference) ((U v).1 boolean_component_weight).2)
    have sc_inv_lam_pow_c : ∀ q : Fin K.N, ∀ x ∈ D.X, θ (multiplicative_action_instance γ x) (J q.succ) / θ (multiplicative_action_instance γ x) (J 0) = θ x (J q.succ) / θ x (J 0) := fun q x hx => by
      rw [show θ (multiplicative_action_instance γ x) (J 0) = _ from (theta_specialization _).2 γ g x hx, show θ (multiplicative_action_instance γ x) (J q.succ) = _ from (theta_specialization _).2 γ g x hx]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (vec_concat γ g x hx).2.1)
    have δ := fun v (boolean_component_weight : v ∈ s.U) => @evaluate_group_homomorphism_at_point D K (trace_norm_weight K θ J) v _ (K.jet_implies γ a v ((U v).1 boolean_component_weight).1).differentiableAt
      (fun q => ((ht q).analytic _ (denominator_nonzero_modular_units_actions v boolean_component_weight)).differentiableAt) (by
        filter_upwards [K.op.1.mem_nhds ((U v).1 boolean_component_weight).1] with w hw q
        have hx := (K.bij.1 w hw).1
        rw [trace_norm_weight, (K.bij.2 _ (vec_concat γ g _ hx).1).2.1, sc_inv_lam_pow_c q _ hx, trace_norm_weight]) (nz v boolean_component_weight) (nz _ (denominator_nonzero_modular_units_actions v boolean_component_weight))
    have property_embedding_monotone_in_R : ∀ v ∈ s.U, e2_matrix_product K (trace_norm_weight K θ J) (K.cd (multiplicative_action_instance γ (K.pt v))) = matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ * e2_matrix_product K (trace_norm_weight K θ J) v := fun v boolean_component_weight =>
      analytic_continuity_derivative_scaling K property_N cast_to_complex (τ := fun q y => θ y (J q.succ) / θ y (J 0)) a sc_inv_lam_pow_c ((U v).1 boolean_component_weight).1 (fun q => (ht q).analytic v boolean_component_weight) fun q => (ht q).analytic _ (denominator_nonzero_modular_units_actions v boolean_component_weight)
    have nat_literal_bound := fun v (boolean_component_weight : v ∈ s.U) => rel K m (P v boolean_component_weight) (P _ (denominator_nonzero_modular_units_actions v boolean_component_weight)) integer_matrix_one.2 u (by
      rw [matrix_mul_right_cancel (transition_factorization K).1, matrix_mul_right_cancel (transition_factorization K).1, Matrix.mul_assoc, Matrix.mul_assoc]; exact property_embedding_monotone_in_R v boolean_component_weight) (by
      rw [u_expansion K property_N (matrix_conjugate.good_dim (denominator_nonzero_modular_units_actions v boolean_component_weight)) (nz _ (denominator_nonzero_modular_units_actions v boolean_component_weight)), u_expansion K property_N (matrix_conjugate.good_dim boolean_component_weight) (nz v boolean_component_weight), mulVec_smul, mulVec_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [δ v boolean_component_weight (combine_tori K property_N (d := 0) (matrix_conjugate.good_dim boolean_component_weight)).1 (combine_tori K property_N (d := 0) (matrix_conjugate.good_dim (denominator_nonzero_modular_units_actions v boolean_component_weight))).1
        (mem_of_superset (s.op.mem_nhds boolean_component_weight) property_embedding_monotone_in_R) i, vec_single_of_vanishing])
    refine ⟨_, fun v boolean_component_weight => ⟨denominator_nonzero_modular_units_actions v boolean_component_weight, fun h => ?_, (nat_literal_bound v boolean_component_weight).2⟩, fun v boolean_component_weight q => ?_⟩
    · rw [mul_sub, z_e_equals_e_under_conditions m.c m.y0_in_domain_X (r := γ.1.map Int.cast) (by ext i j; simp [matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level]) (parabolic_automorphism_structure.transpose_relation integer_matrix_one.2 u) (nat_literal_bound v boolean_component_weight).1 h, mul_one,
        sub_add_cancel]
    · rw [saturation_set, δ v boolean_component_weight (cG.good_dim boolean_component_weight) (cG.good_dim (denominator_nonzero_modular_units_actions v boolean_component_weight)) (mem_of_superset (s.op.mem_nhds boolean_component_weight) fun w hw => (nat_literal_bound w hw).2.1) q]
      exact matrix_mul_right_cancel (nat_literal_bound v boolean_component_weight).2.2.1 _
  have Y : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have nm := rational_num_bound hb
  have poly : ∀ F, compatible_subring_structure s 0 (300 * s.b) F → (∀ γ ∈ D.tag_of M, ∀ v ∈ s.U, F (K.cd (multiplicative_action_instance γ (K.pt v))) = F v) →
      ∃ Q : MvPolynomial (Fin (r + 1)) ℂ, Q.totalDegree ≤ A 1 b ∧
        ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, F (K.cd y) = eval (embed_to_r_vector K (k + 1) θ J y) Q := fun F c i => by
    obtain ⟨H, hH, q⟩ := c.2.1
    have q' : ∀ y ∈ D.X, unit_factor_of_two K (k + 1) θ J y ≠ 0 → H (K.cd y) = F (K.cd y) * unit_factor_of_two K (k + 1) θ J y ^ 2 ^ (300 * s.b) := fun y hy h => by
      rw [← q _ (param_bound y hy h), (sh _).1, (K.bij.2 y hy).2.1]
    generalize hc : 2 ^ (300 * s.b) = c at q'
    obtain ⟨Q, bad_prime_condition, matrix_auxiliary_linear_relation_existence⟩ := full (((k + 1) * (K.N + 1) + 1 + 1) * (c + 1)) (fun y => H (K.cd y) * unit_factor_of_two K (k + 1) θ J y)
      ⟨membership_preserved_on_X ((h1 _).1 (mul_mem hH s.hh.1)) fun y hy => by rw [Pi.mul_apply, (sh _).1, (K.bij.2 y hy).2.1], fun γ g y hy => by
        obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := vec_concat γ g y hy
        by_cases h : unit_factor_of_two K (k + 1) θ J y = 0
        · simp only [h_main_implication, h, mul_zero]
        · have := i γ g _ (param_bound y hy h)
          rw [(K.bij.2 y hy).2.1] at this
          show H _ * _ = _ * (H _ * _)
          rw [q' y hy h, q' _ delta_x_expansion_sum (h_main_implication ▸ mul_ne_zero (pow_ne_zero _ delta_eq_difference) h), this, h_main_implication, ← mul_assoc (k + 1), pow_mul, matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level]; ring⟩
    refine ⟨rename Fin.succ Q * X 0 ^ (c + 1), (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_rename_le _ _).trans
      bad_prime_condition.totalDegree_le) (totalDegree_X_pow _ _).le).trans (le_trans ?_ nm)), fun y h => ?_⟩
    · have c1 : c + 1 ≤ 2 ^ (390 * b) := hc ▸ Nat.pow_lt_pow_right one_lt_two (by omega)
      have c2 : (k + 1) * (K.N + 1) + 1 + 1 + 1 ≤ 2 ^ (10 * b) := (evaluation_norm_bound (by omega) bound_composed N).1.trans (Nat.pow_le_pow_right two_pos (by omega))
      rw [← Nat.succ_mul, show 400 * b = 10 * b + 390 * b by omega, pow_add]
      exact Nat.mul_le_mul c2 c1
    · obtain ⟨hy, n0, n1 : unit_congruence_pair K θ J y ≠ 0⟩ := h
      have a := matrix_auxiliary_linear_relation_existence y hy
      have a' := hom bad_prime_condition (θ y (J 0)) fun i => θ y i / θ y (J 0)
      simp only [mul_div_cancel₀ _ n0] at a'
      rw [q' y hy (mul_ne_zero n0 (pow_ne_zero _ n1)), a', unit_factor_of_two, mul_assoc, ← pow_succ, pow_mul, pow_succ' (θ y (J 0)), mul_pow,
        mul_pow, mul_left_comm, mul_assoc, mul_right_inj' (pow_ne_zero _ n0)] at a
      rw [map_mul, eval_rename, map_pow, eval_X, embed_to_r_vector, Fin.cons_zero, div_pow, ← mul_div_assoc,
        eq_div_iff (pow_ne_zero _ (pow_ne_zero _ n1)), a, mul_comm]
      rfl
  have to_onnf_abbrev : ∀ F, compatible_subring_structure s 0 (300 * s.b) F → ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, galois_descent_framework.analytic_at_point_galois_descent_framework D (fun x => F (K.cd x)) y ∧
      ‖F (K.cd y)‖ ≤ nat_poly_bound_growth_bound_predicates (A 1 b) (‖y‖ + ‖embed_to_r_vector K (k + 1) θ J y‖) := fun F c y h => by
    refine ⟨(galois_descent_framework.matrix_flow_and_coordinate_transform.analyticity_equiv K h.1).2 ((c.analytic _ (C_r2_times_combined_plus_T_pow y h)).congr ?_), (c.2.2 _ (sZ ▸ C_r2_times_combined_plus_T_pow y h) _ (mem_closedBall_self (by simp))).trans ?_⟩
    · filter_upwards [K.op.1.mem_nhds (K.bij.2 y h.1).1] with w hw
      rw [(K.bij.1 w hw).2]
    · rw [(sh _).2, (K.bij.2 y h.1).2.1, ← pow_mul, ← pow_mul, ← pow_add]
      refine binomial_power_inequality (by omega) (le_trans (by omega) ((Nat.lt_two_pow_self (n := 400 * b)).le.trans nm)) (le_trans ?_ nm) (by positivity)
      exact (Nat.mul_le_mul_right _ Y).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  choose! z local_transfer h_closed_mul using mv
  choose Ω h_omega h_omega_2 using fun q i j => poly _ (c_in_o q i j) fun γ g v boolean_component_weight => congrFun (congrFun (h_closed_mul γ g v boolean_component_weight q) i) j
  choose Γ h_eval_ne_zero_12 h_rho_eq_on_g2 using fun i j => poly _ (h_chi_ne_zero i j) fun γ g v boolean_component_weight => congrFun (congrFun (by
    obtain ⟨-, -, a, -, c⟩ := local_transfer γ g v boolean_component_weight
    rw [mul_assoc] at c
    simp only [a, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (transpose_relation D.L ℂ), matrix_mul_right_cancel c] :
      (dominates_via K (trace_norm_weight K θ J) e (K.cd (multiplicative_action_instance γ (K.pt v))))ᵀ * transpose_relation D.L ℂ * dominates_via K (trace_norm_weight K θ J) e (K.cd (multiplicative_action_instance γ (K.pt v))) =
        (dominates_via K (trace_norm_weight K θ J) e v)ᵀ * transpose_relation D.L ℂ * dominates_via K (trace_norm_weight K θ J) e v) i) j
  let σ := (Fintype.equivFin (algebraic_element K.N ⊕ Fin D.n)).symm
  refine ⟨_, fun y => (dominates_via K (trace_norm_weight K θ J) e (K.cd y)).submatrix id σ, fun y => (extended_transition_def K (trace_norm_weight K θ J) e Ψ (K.cd y)).submatrix σ id,
    (root_set_union K).submatrix σ σ, (zero_block_matrix K).submatrix σ id, ⟨?_, fun y h i j => ⟨(to_onnf_abbrev _ (cG i (σ j)) y h).1, (to_onnf_abbrev _ (h_computable_3 (σ j) i) y h).1⟩⟩,
    fun γ g u y h => ?_, fun y h => ⟨?_, congrArg (·.submatrix σ id) (mul_eq_2 K), fun v => ?_, fun v => ?_⟩,
    ⟨fun l => of fun i j => ∑ q with (J q.succ).succ = l, Ω q (σ i) (σ j), fun l i j => totalDegree_finsetSum_le
      (s := Finset.univ.filter fun q : Fin K.N => (J q.succ).succ = l) (f := fun q => Ω q (σ i) (σ j)) fun q _ => h_omega _ _ _,
      fun β e1 e2 i j => ?_⟩, ⟨of fun i j => Γ (σ i) (σ j), fun i j => h_eval_ne_zero_12 (σ i) (σ j), fun y h => Matrix.ext fun i j => h_rho_eq_on_g2 (σ i) (σ j) y h⟩,
    fun y h i j => ⟨(to_onnf_abbrev _ (cG i (σ j)) y h).2, (to_onnf_abbrev _ (h_computable_3 (σ j) i) y h).2⟩⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.add_le_add_left n _).trans ((evaluation_norm_bound (by omega) bound_composed N).2.1.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans nm))
  · obtain ⟨-, a1, a2, a3, -⟩ := local_transfer γ g _ (C_r2_times_combined_plus_T_pow y h)
    rw [(K.bij.2 y h.1).2.1, a1 u] at a2 a3
    exact ⟨congrArg (·.submatrix id σ) a2, congrArg (·.submatrix σ id) a3⟩
  · exact (submatrix_mul_equiv _ _ _ σ _).trans (one_2 K m (P _ (C_r2_times_combined_plus_T_pow y h)))
  · beta_reduce
    rw [submatrix_mul_equiv]
    exact (to_module_map K property_N ch h.1 v).1.trans (shifted_value K m (P _ (C_r2_times_combined_plus_T_pow y h)) v).1
  · beta_reduce
    rw [submatrix_mul_equiv]
    refine ((to_module_map K property_N ch h.1 v).2.trans (shifted_value K m (P _ (C_r2_times_combined_plus_T_pow y h)) v).2).trans ⟨fun ⟨u, a⟩ => ⟨u ∘ σ, ?_⟩, fun ⟨u, a⟩ => ⟨u ∘ σ.symm, ?_⟩⟩
    · rw [submatrix_mulVec_equiv, Function.comp_assoc u, σ.self_comp_symm]; exact a
    · rw [submatrix_mulVec_equiv] at a; exact a
  · have h := e1.self_of_nhds
    have boolean_component_weight := C_r2_times_combined_plus_T_pow _ h
    have dvd_map := (base_structure_exists K (e1.mono fun _ => And.left) e2).hasDerivAt
    generalize deriv (fun u => K.cd (β u)) 0 = d at dvd_map
    have dt : ∀ q : Fin K.N, deriv (fun u => embed_to_r_vector K (k + 1) θ J (β u) (J q.succ).succ) 0 = (twisted_discriminant (trace_norm_weight K θ J) (K.cd (β 0)) *ᵥ d) q :=
      fun q => by
        rw [← fderiv_x_eq_matrix_vec_mul, ← (((ht q).analytic _ boolean_component_weight).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dvd_map).deriv]
        refine EventuallyEq.deriv_eq (e1.mono fun u hu => ?_)
        show _ = trace_norm_weight K θ J q (K.cd (β u))
        rw [trace_norm_weight, (K.bij.2 _ hu.1).2.1]; rfl
    have submatrix_2 : (∑ l, deriv (fun u => embed_to_r_vector K (k + 1) θ J (β u) l) 0 • (of fun i j => ∑ q with (J q.succ).succ = l,
        Ω q (σ i) (σ j)).map (eval (embed_to_r_vector K (k + 1) θ J (β 0)))) =
        (extended_transition_def K (trace_norm_weight K θ J) e Ψ (K.cd (β 0)) * matrix_fderiv (dominates_via K (trace_norm_weight K θ J) e) (K.cd (β 0)) d).submatrix σ σ := by
      have indicator_vec : matrix_fderiv (dominates_via K (trace_norm_weight K θ J) e) (K.cd (β 0)) d = ∑ q, (twisted_discriminant (trace_norm_weight K θ J) (K.cd (β 0)) *ᵥ d) q •
          matrix_fderiv (dominates_via K (trace_norm_weight K θ J) e) (K.cd (β 0)) ((twisted_discriminant (trace_norm_weight K θ J) (K.cd (β 0)))⁻¹ᵀ q) := by
        ext i j
        conv_lhs => rw [← one_mulVec d, ← nonsing_inv_mul _ (nz _ boolean_component_weight).isUnit, ← mulVec_mulVec, mulVec_eq_sum]
        simp only [matrix_fderiv, of_apply, map_sum, Matrix.sum_apply, op_smul_eq_smul, map_smul, Matrix.smul_apply]
      ext i j
      rw [indicator_vec, Matrix.mul_sum, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply,
        ← Finset.sum_fiberwise Finset.univ fun q : Fin K.N => (J q.succ).succ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_apply, map_apply, of_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← (Finset.mem_filter.1 hq).2, dt, ← h_omega_2 q _ _ _ h, Matrix.mul_smul]; rfl
    refine ((cG.good_dim boolean_component_weight i (σ j)).hasFDerivAt.comp_hasDerivAt 0 dvd_map).deriv.trans (Eq.symm ?_)
    refine (congrArg (fun X : algebraic_structure_data_centralizer_adjoin_approximation _ => ((dominates_via K (trace_norm_weight K θ J) e (K.cd (β 0))).submatrix id σ * X : complex_matrix_analytic_diophantine_approximation _ _) i j) submatrix_2).trans ?_
    beta_reduce
    rw [submatrix_mul_equiv, matrix_mul_right_cancel (show dominates_via K _ e _ * extended_transition_def K _ e Ψ _ = 1 from one_2 K m (P _ boolean_component_weight)), Matrix.one_mul]; rfl

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
