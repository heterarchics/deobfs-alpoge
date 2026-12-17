import Proofs.weighted_assignment_bound
import Proofs.padic_lipschitz_reduction
import Proofs.coefficient_update_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem field_element_polynomial_bound (h : K.parameter_constraints_decaying_lambda_parameters) {ℓ N X₀ w_param_2 : ℝ} (hN : 1 ≤ N)
    (ell_le_l : ℓ ≤ K.scaled_J_constant) (h_x_nonneg : 0 ≤ X₀)
    (h_6 : K.scaled_J_constant * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam_constant * K.J / 2) (h_nonneg_10 : 0 ≤ w_param_2)
    (error_upper_bound : w_param_2 ≤ N * (K.Q * K.lam_constant)) :
    ℓ * (N * K.decaying_lambda 50 * X₀ + K.decaying_lambda 60 * (w_param_2 + 2 * (N * K.decaying_lambda 50)) + 1) ≤
      N * ((K.decaying_lambda 9 - 2 * K.decaying_lambda 10) * K.lam_constant * K.J) := by
  have left_kernel_of_one_minus_eps := h.j_positive
  have is_homogeneous_2 := h.lam_constant_positive
  have valuation_bound_submodule_2 : 0 ≤ N := zero_le_one.trans hN
  set P := N * (K.lam_constant * K.J) with hP
  have hP0 : 0 ≤ P := by positivity
  have power_shift_identity : (K.Q : ℝ) ^ 8 * K.decaying_lambda 50 = K.decaying_lambda 42 := h.Q_pow_mul_cancel rfl
  have h_power_shift_2 : (K.Q : ℝ) ^ 31 * K.decaying_lambda 73 = K.decaying_lambda 42 := h.Q_pow_mul_cancel rfl
  have eL : K.scaled_J_constant * K.decaying_lambda 60 = K.decaying_lambda 73 * K.J := K.sequence_shift_identity 60
  have scaled_lambda_le_2 := (h.pos_constant_q_pow_bounds_2 50).le
  have h_div_le_self := (h.pos_constant_q_pow_bounds_2 60).le
  have b₁ : ℓ * (N * K.decaying_lambda 50 * X₀) ≤ K.decaying_lambda 42 * P / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam_constant * K.J / 2 :=
      (mul_le_mul_of_nonneg_right ell_le_l h_x_nonneg).trans h_6
    calc ℓ * (N * K.decaying_lambda 50 * X₀) = N * K.decaying_lambda 50 * (ℓ * X₀) := by ring
      _ ≤ N * K.decaying_lambda 50 * ((K.Q : ℝ) ^ 8 * K.lam_constant * K.J / 2) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg valuation_bound_submodule_2 scaled_lambda_le_2)
      _ = K.decaying_lambda 42 * P / 2 := by rw [← power_shift_identity]; ring
  have b₂ : ℓ * (K.decaying_lambda 60 * (w_param_2 + 2 * (N * K.decaying_lambda 50))) ≤ K.decaying_lambda 42 * P := by
    have height_bound_le_lam : K.decaying_lambda 50 ≤ K.lam_constant := K.sequence_at_zero ▸ h.antitone_constant_q_pow_bounds (by norm_num)
    have card_lower_bound_2 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have := h.Q_pow_gap_exceeds_100 (i := 1) (j := 31) (by norm_num)
      linarith [h.Q_lower_bound_1, pow_one (K.Q : ℝ)]
    calc ℓ * (K.decaying_lambda 60 * (w_param_2 + 2 * (N * K.decaying_lambda 50)))
        ≤ K.scaled_J_constant * (K.decaying_lambda 60 * (N * (K.Q * K.lam_constant) + 2 * (N * K.lam_constant))) :=
          mul_le_mul ell_le_l (mul_le_mul_of_nonneg_left (by nlinarith) h_div_le_self)
            (mul_nonneg h_div_le_self (add_nonneg h_nonneg_10 (mul_nonneg zero_le_two (mul_nonneg valuation_bound_submodule_2 scaled_lambda_le_2))))
            h.pos_constant_q_pow_bounds_3.le
      _ = K.decaying_lambda 73 * ((K.Q : ℝ) + 2) * P := by
          linear_combination (K.Q + 2) * (N * K.lam_constant) * eL
      _ ≤ K.decaying_lambda 73 * (K.Q : ℝ) ^ 31 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card_lower_bound_2 (h.pos_constant_q_pow_bounds_2 73).le) hP0
      _ = K.decaying_lambda 42 * P := by rw [← h_power_shift_2]; ring
  have b₃ : ℓ ≤ K.decaying_lambda 42 * P := by
    have length_le_diam : K.scaled_J_constant ≤ K.J := div_le_self left_kernel_of_one_minus_eps.le (h.Q_pow_ge_one 13)
    have h1 : 1 ≤ K.decaying_lambda 42 * N * K.lam_constant :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.ge_one_bounded (by norm_num)) hN) h.lam_constant_at_least_one
    calc ℓ ≤ K.J := ell_le_l.trans length_le_diam
      _ ≤ K.decaying_lambda 42 * N * K.lam_constant * K.J := le_mul_of_one_le_left left_kernel_of_one_minus_eps.le h1
      _ = K.decaying_lambda 42 * P := by ring
  have hm : 2 * K.decaying_lambda 10 + 3 * K.decaying_lambda 42 ≤ K.decaying_lambda 9 := by
    have c₁ := h.gap_exceeds_100 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.gap_exceeds_100 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.antitone_constant_q_pow_bounds (i := 9) (j := 41) (by norm_num)
    linarith [h.pos_constant_q_pow_bounds_2 10, h.pos_constant_q_pow_bounds_2 42]
  have mul_le_mul_right_5 := mul_le_mul_of_nonneg_right hm hP0
  have scaled_lambda_nonneg_2 := mul_nonneg (h.pos_constant_q_pow_bounds_2 42).le hP0
  clear_value P
  subst hP
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem loc_composition_with_integer_function {σ : Type} [Finite σ] (Z : σ → integer_field_index) (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  have := Fintype.ofFinite σ
  (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp f

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_currying_pointwise (z : ι → ℤ) (E : is_norm_on_R2 dep → integer_field_index) (α : is_norm_on_R2 dep) (ω : product_finite_type) :
    G.step_update dep z E α ω = G.step_update dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_currying_eta (z : ι → ℤ) (E : is_norm_on_R2 dep → integer_field_index) :
    G.step_update dep z E = fun α ω => G.step_update dep z (fun α' => E α' ω) α :=
  funext₂ (eval_currying_pointwise z E)

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_commutes_with_map_diophantine_approximation_construction (g : exists_renaming_subgroup) (z : ι → ℤ) (E : is_norm_on_R2 dep → integer_field_index) :
    apply_function_to_family g (G.step_update dep z E) = G.step_update dep z (apply_function_to_family g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

namespace step_condition_diophantine_approximation_construction
variable {R : approximation_data_diophantine_approximation_construction K dep τ} {q : Nat.Primes} {m : ℕ}

theorem main_result_composition_distance_bound_composition (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (hg : step_condition_diophantine_approximation_construction R q m) :
    weight_comparison_diophantine_approximation_construction K q (R.scaled_base_element q m) R.promoted_Z (node_weight_diophantine_approximation_construction K dep ∘ promote_node K dep τ) := by
  intro N s t y hN hst hy
  have nonvanishing_log_representation := Real.log_natCast_nonneg (q : ℕ)
  have hℓ : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := mul_nonneg m.cast_nonneg nonvanishing_log_representation
  have ell_le_l : (m : ℝ) * Real.log (q : ℕ) ≤ K.scaled_J_constant := hg.hi.trans (by linarith [h.good_seq_iterated_bound.1])
  obtain ⟨a, h_exists, witness_component, obtained_witness, h_last_component_6⟩ :=
    existence_of_bounded_weighted_assignment h hs N s t (m * Real.log (q : ℕ)) hst hg.lo
  have hya : K.representative_condition R.Z a y (N * K.decaying_lambda 50) 10 (K.Q ^ 10) :=
    hy.injective_reindexing h (encoding_map_injective_diophantine_approximation_construction hs) h_exists witness_component
  have weighted_monomial_function := (K.level_bound_and_transfer_existence h (Z' := R.Z) 1 R.indexed_family_indep (fun x => (level_size_membership h x).2)
    (card_bound_Q15 h hs).1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have := h.Q_pow_gap_exceeds_100_nat (i := 10) (j := 59) (by norm_num)
    have := h.Q_pow_nat_ge_one 10
    omega
  have hip := (abs_le.1 (hya.approximation_distance_estimates h weighted_monomial_function R.lie_algebra_data_2 le_rfl (by norm_num) hc).2.1).1
  have h_parallelogram := ((A.pl q).parallelogram_and_inner_product_inequality y ((m : ℝ≥0) • R.y₀)).1
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.bregman_smul_right, NNReal.coe_natCast] at h_parallelogram
  have h_sum_bound_2 := field_element_polynomial_bound h (Nat.one_le_cast.2 hN) ell_le_l (X₀ := lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level
      (full_weighted_coefficient K dep τ) 0)
    (Real.sqrt_nonneg _) (scaled_bilinear_form_bound h hs) (w_param_2 := lattice_approximation.sqrt_bilinear_difference_lattice_approximation
        K.level a 0)
    (Real.sqrt_nonneg _) obtained_witness
  have := mul_le_mul_of_nonneg_left h_parallelogram nonvanishing_log_representation
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ
  unfold approximation_data_diophantine_approximation_construction.scaled_base_element
  linarith

theorem main_result_scaled (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (hg : step_condition_diophantine_approximation_construction R q m) :
    small_move_existence K q (fun l => m * degree_bound_diophantine_approximation_construction K τ l) (R.scaled_base_element q m) R.promoted_Z := by
  obtain ⟨-, -, -, -, h_covariance, -, -, -, -, h_extra_23, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_axioms_conj,
    h_theta_transform_2, -, -, -, -, -⟩ := main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨defect_function, term_ackcuv, h_theta_3⟩ := hg.reduction_property_main h hs
  have morphism_evaluation_at_points : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have hπ := h.normalized_squared_norm.1
  have h_last_2 : valid_tree_structure (fun β : partition_block dep => (.inr (β, false) : extended_index_type_diophantine_approximation_construction K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_size_param : ∀ β : partition_block dep, |((y (G.partition_block.fst_2 β) : ℤ) : ℝ)| *
      Real.exp (node_weight_diophantine_approximation_construction K dep (.inr (β, true)) + K.dist_approx) ≤
        Real.exp (node_weight_diophantine_approximation_construction K dep (.inr (β, false))) := by
    intro β
    calc |((y (G.partition_block.fst_2 β) : ℤ) : ℝ)| * Real.exp (K.dist_approx + K.dist_approx)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.dist_approx + K.dist_approx) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.dist_approx) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.scale_param_2 := Real.exp_le_exp.2 h.good_seq_iterated_bound.2.2.2.1
  obtain ⟨inverse_and_lift_in_subring, h_lift_exists⟩ := h.main_existence_with_bound (fun β => y (G.partition_block.fst_2 β)) h_last_2
    hs.partition_card_le R.indexed_family_indep h_size_param
  change disagreement_probability_le _ (compose_integer_map (lifted_operator_y K dep y) R.Z) _ at h_lift_exists
  have twisted_steps_complement : disagreement_probability_le (apply_function_to_family inverse_and_lift_in_subring (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π / 4) := by
    have := h_covariance _ _ _ h_lift_exists fun (x : index_type_with_power K dep) v => v (.inl x)
    simp only [compose_integer_map, inl_equals_v] at this
    exact this
  have zero_le_w_mul_d : dist (inverse_and_lift_in_subring • R.scaled_base_element q m) (R.scaled_base_element q m) ≤ m * (3 * K.decaying_lambda 60) :=
    hg.group_action_distance_bound_distance_bound_composition h hs inverse_and_lift_in_subring (twisted_steps_complement.trans (by linarith))
  refine ⟨defect_function⁻¹ * inverse_and_lift_in_subring * defect_function, ?_, ?_⟩
  ·
    set Λ := R.scaled_base_element q m
    have hdist : dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • Λ) Λ ≤ 2 * dist (defect_function • Λ) Λ + dist (inverse_and_lift_in_subring • Λ) Λ := by
      calc dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • Λ) Λ = dist (inverse_and_lift_in_subring • defect_function • Λ) (defect_function • Λ) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul defect_function, smul_inv_smul]
        _ ≤ dist (inverse_and_lift_in_subring • defect_function • Λ) (inverse_and_lift_in_subring • Λ) + dist (inverse_and_lift_in_subring • Λ) Λ + dist Λ (defect_function • Λ) :=
            dist_triangle4 _ _ _ _
        _ = 2 * dist (defect_function • Λ) Λ + dist (inverse_and_lift_in_subring • Λ) Λ := by
            rw [_root_.dist_smul, dist_comm Λ]; ring
    have h_log_norm_bound : (m : ℝ) * Real.log (q : ℕ) ≤ K.scaled_J_constant :=
      hg.hi.trans (by linarith [h.good_seq_iterated_bound.1])
    have h_block_one : K.scaled_J_constant * ((K.Q : ℝ) ^ 2 * K.lam_constant) = K.decaying_lambda 11 * K.J := by
      have h1 := K.sequence_shift_identity 0
      have h2 : (K.Q : ℝ) ^ 2 * K.decaying_lambda 13 = K.decaying_lambda 11 := h.Q_pow_mul_cancel rfl
      rw [K.sequence_at_zero] at h1
      linear_combination (K.Q : ℝ) ^ 2 * h1 + K.J * h2
    have h_power_shift_2 := K.sequence_shift_identity 60
    have h_pos_le : K.decaying_lambda 73 ≤ K.decaying_lambda 11 := h.antitone_constant_q_pow_bounds (by norm_num)
    have hd_one_one : 100 * K.decaying_lambda 11 ≤ K.decaying_lambda 10 := h.gap_exceeds_100 (by norm_num)
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam_constant) + 3 * K.decaying_lambda 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (h.Q_pow_positive 2).le h.lam_constant_positive.le))
        (mul_nonneg (by norm_num) (h.pos_constant_q_pow_bounds_2 60).le)
    calc Real.log (q : ℕ) * dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • Λ) Λ
        ≤ Real.log (q : ℕ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam_constant)) +
            m * (3 * K.decaying_lambda 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam_constant) + 3 * K.decaying_lambda 60) := by
          ring
      _ ≤ K.scaled_J_constant * (4 * ((K.Q : ℝ) ^ 2 * K.lam_constant) + 3 * K.decaying_lambda 60) :=
          mul_le_mul_of_nonneg_right h_log_norm_bound hB
      _ = (4 * K.decaying_lambda 11 + 3 * K.decaying_lambda 73) * K.J := by
          linear_combination 4 * h_block_one + 3 * h_power_shift_2
      _ ≤ K.decaying_lambda 10 * K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.pos_constant_q_pow_bounds_2 11]) h.j_positive.le
  ·
    set u : ℤ := ((q : ℕ) : ℤ) ^ m with hu
    have modular_form_fourier_parity : disagreement_probability_le (apply_function_to_family defect_function R.promoted_Z)
        (fun α ω => g_interpolation_def K dep τ u (fun α' => R.Z α' ω) (promote_node K dep τ α)) (K.π / 4) :=
      h_covariance _ _ _ term_ackcuv fun α v => v (promote_node K dep τ α)
    have h_loc_transformed : ∀ α, Loc (apply_function_to_family defect_function R.promoted_Z α) := fun α => (morphism_evaluation_at_points _).loc_rename defect_function
    have h_poly_eval_loc : ∀ α, Loc ((fun α ω => g_interpolation_def K dep τ u (fun α' => R.Z α' ω)
        (promote_node K dep τ α) : is_norm_on_R2 dep → integer_field_index) α) :=
      fun α => loc_composition_with_integer_function R.Z morphism_evaluation_at_points fun v => g_interpolation_def K dep τ u v (promote_node K dep τ α)
    have E2 := h_extra_23 _ _ _ inverse_and_lift_in_subring h_loc_transformed h_poly_eval_loc modular_form_fourier_parity
    have weight_decomposition_proximity : disagreement_probability_le (apply_function_to_family inverse_and_lift_in_subring
        fun α ω => g_interpolation_def K dep τ u (fun α' => R.Z α' ω) (promote_node K dep τ α))
        (fun α ω => g_interpolation_def K dep τ u (lifted_operator_y K dep y fun α' => R.Z α' ω) (promote_node K dep τ α))
        (K.π / 4) :=
      h_covariance _ _ _ h_lift_exists fun α v => g_interpolation_def K dep τ u v (promote_node K dep τ α)
    have valuation_integrality_spectral : (fun α (ω : product_finite_type) => g_interpolation_def K dep τ u (lifted_operator_y K dep y fun α' => R.Z α' ω)
          (promote_node K dep τ α)) =
        G.step_update dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * degree_bound_diophantine_approximation_construction K τ l))
          (fun α ω => g_interpolation_def K dep τ u (fun α' => R.Z α' ω) (promote_node K dep τ α)) := by
      funext α ω
      rw [eval_currying_pointwise]
      simp only [pow_mul, ← hu]
      exact congrFun (compose_identity hs u y fun α' => R.Z α' ω) α
    rw [valuation_integrality_spectral] at weight_decomposition_proximity
    have E6 := h_covariance _ _ _ (h_axioms_conj _ _ _ modular_form_fourier_parity) fun α v =>
      G.step_update dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * degree_bound_diophantine_approximation_construction K τ l)) v α
    rw [← eval_currying_eta, ← eval_currying_eta] at E6
    have T := h_theta_transform_2 _ _ _ _ _ (h_theta_transform_2 _ _ _ _ _ E2 weight_decomposition_proximity) E6
    have h_loc_transformed_2 : ∀ α, Loc (apply_function_to_family inverse_and_lift_in_subring (apply_function_to_family defect_function R.promoted_Z) α) :=
        fun α => ((morphism_evaluation_at_points _).loc_rename defect_function).loc_rename inverse_and_lift_in_subring
    have h_loc_all : ∀ α, Loc (G.step_update dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * degree_bound_diophantine_approximation_construction K τ l))
        (apply_function_to_family defect_function R.promoted_Z) α) := by
      intro α
      rw [eval_currying_eta]
      exact loc_composition_with_integer_function (apply_function_to_family defect_function R.promoted_Z) h_loc_transformed fun v =>
        G.step_update dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * degree_bound_diophantine_approximation_construction K τ l)) v α
    have E7 := h_extra_23 _ _ _ defect_function⁻¹ h_loc_transformed_2 h_loc_all T
    have hInv : apply_function_to_family defect_function⁻¹ (apply_function_to_family defect_function R.promoted_Z) = R.promoted_Z := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : apply_function_to_family (defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) R.promoted_Z = apply_function_to_family defect_function⁻¹ (apply_function_to_family inverse_and_lift_in_subring (apply_function_to_family defect_function
        R.promoted_Z)) := by
      rw [hComp, hComp]
    rw [eval_commutes_with_map_diophantine_approximation_construction, hInv, ← hH] at E7
    exact E7.trans (by linarith)

end step_condition_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
