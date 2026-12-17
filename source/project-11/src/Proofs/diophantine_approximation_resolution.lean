import Proofs.diophantine_weight_bounds
import Proofs.diophantine_approx_construction
import Proofs.measure_total_variation

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem weighted_sum_nonneg_implies_zero_bound_diophantine_approximation_construction {β : Type} [Fintype β] {V : β → integer_field_index} {w : β → ℝ}
    {I : Finset pair_index_type_entropy_decomposition_determinant} (h : dependent_family_with_product_measure V w I) : gaussian_tail_bound_condition_multivariate_polynomial_homogeneous V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self_zero])⟩

private theorem parameter_data_structure.parameter_constraints_decaying_lambda_parameters.level_plus_degree_bound (hK : K.parameter_constraints_decaying_lambda_parameters) :
    K.dist_approx + K.level.homog_poly_degree ≤ K.scaled_J_constant := by
  have h1 := hK.good_seq_iterated_bound.2.2.1
  have h2 := hK.div_Q_pow_anti_le hK.j_positive.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_positive.le (hK.Q_pow_positive 60).le
  unfold parameter_data_structure.scaled_J_constant
  linarith

theorem parameter_data_structure.all_hypotheses_bundle_decaying_lambda_parameters.existence_of_resolution_diophantine_approximation_construction (h : K.all_hypotheses_bundle_decaying_lambda_parameters)
    (hs : valid_dependency_structure K dep τ) : Nonempty (approximation_data_diophantine_approximation_construction K dep τ) := by
  have hN := h.from_parameter_inequality_bounds_2
  obtain ⟨h_opaque_property, I₁, -, poly_degree_bound⟩ := exists_disjoint_split_proved (∅ : Finset pair_index_type_entropy_decomposition_determinant) (node_weight_diophantine_approximation_construction K dep ∘ Sum.inl)
  obtain ⟨h_disjoint, I₂, hdisj, h_disj_property⟩ := exists_disjoint_split_proved I₁ (node_weight_diophantine_approximation_construction K dep ∘ Sum.inr)
  have approx_sum_combo := main_result_combined_approximation_bound h_opaque_property (node_weight_diophantine_approximation_construction K dep ∘ Sum.inl) 0 0 h_disjoint
      (fun _ _ => 0)
    (node_weight_diophantine_approximation_construction K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ h_disj_property hdisj (by intro b x y h; rfl) poly_degree_bound.1
    (weighted_sum_nonneg_implies_zero_bound_diophantine_approximation_construction poly_degree_bound) (fun _ => le_rfl) (by simp [probability_x])
  have h_trans_basis : gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (Sum.elim h_opaque_property h_disjoint) (node_weight_diophantine_approximation_construction K dep) 0 := by
    convert approx_sum_combo using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have transcendence_basis_structure := probabilistic_invariance_under_embedding_main _ _ _ h_trans_basis ⟨_, encoding_map_injective_diophantine_approximation_construction hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h.predicate_implies_property (Sum.elim h_opaque_property h_disjoint ∘ Sum.inl)
    (node_weight_diophantine_approximation_construction K dep ∘ Sum.inl) (truncated_coefficient_diophantine_approximation_construction K dep τ)
    (fun x => ⟨(level_size_membership hN _).1,
      probabilistic_marginal_property_main _ _ _ (probabilistic_invariance_under_embedding_main _ _ _ h_trans_basis ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (card_bound_Q15 hN hs).2.1 (three_sums_bounded_by_Q28 hN hs).1
  obtain ⟨yp, y_exists, hyp, -⟩ := h.predicate_implies_property (Sum.elim h_opaque_property h_disjoint) (node_weight_diophantine_approximation_construction K dep)
    (root_weighted_coefficient K dep τ)
        (fun x => ⟨(level_size_membership hN x).1, probabilistic_marginal_property_main _ _ _ h_trans_basis x⟩)
    (card_bound_Q15 hN hs).1 (three_sums_bounded_by_Q28 hN hs).2.1
  choose Θ hΘ using fun ω => h.predicate_implies_property (Sum.elim h_opaque_property h_disjoint ∘ promote_node K dep τ)
    (node_weight_diophantine_approximation_construction K dep ∘ promote_node K dep τ) (terminal_weighted_coefficient K dep τ ω)
    (fun x => ⟨(level_size_membership hN _).1, probabilistic_marginal_property_main _ _ _ transcendence_basis_structure x⟩)
    (card_bound_Q15 hN hs).2.2 ((three_sums_bounded_by_Q28 hN hs).2.2 ω)
  have hw : ∀ x : extended_index_type_diophantine_approximation_construction K dep × Fin n, x.1 ∉ Set.range Sum.inl →
      full_weighted_coefficient K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim h_opaque_property h_disjoint
    y₀ := y₀
    yp := yp
    Θ := Θ
    disjoint_spans_preserved := hdisj
    depends_on_inl := fun x => poly_degree_bound.1 x
    depends_on_z := fun x => h_disj_property.1 x
    indexed_family_indep := h_trans_basis
    transcendence_basis := transcendence_basis_structure
    lie_algebra_data := hy₀
    lie_algebra_data_2 := hy₀.injective_reindexing hN Sum.inl_injective (fun _ _ => rfl) hw
    det_power_times_gamma := ⟨y_exists, hyp⟩
    lie_algebra_data_field := fun ω => (hΘ ω).2.1
    lie_algebra_bound := fun ω => (hΘ ω).2.1.injective_reindexing hN (encoding_map_injective_diophantine_approximation_construction hs)
      (weight_extension_property ω).1 (weight_extension_property ω).2 }⟩

private theorem approximation_data_diophantine_approximation_construction.resolution_step_property (hK : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (R : approximation_data_diophantine_approximation_construction K dep τ) (β : partition_block dep) (i : ℕ) (hi : i + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)) :
    K.separation_hypothesis R.Z (node_weight_diophantine_approximation_construction K dep) (index_split_def K dep β (i + 1)) (index_split_def K dep β i)
      (root_weighted_coefficient K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (weight_two_sided_bounds hs _).2.1
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≤ K.Q ^ 13 + 1 := i.le_succ.trans hi1
  refine ⟨R.indexed_family_indep, fun δ => (level_size_membership hK δ).2, (card_bound_Q15 hK hs).1, ?_, ?_,
    R.det_power_times_gamma.1, R.det_power_times_gamma.2, ?_, (three_sums_bounded_by_Q28 hK hs).2.1⟩
  · intro he
    have := (successor_map_injective hi1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi he).2
    omega
  · rw [weight_linear_in_index β kernel_preservation_bounded_height_polynomials_and_eigenform_exi, weight_linear_in_index β hi1]
    have h1 := hK.level_plus_degree_bound
    have h2 := hK.good_seq_iterated_bound.2.1
    push_cast
    linarith
  · have e1 : (fun j => root_weighted_coefficient K dep τ (index_split_def K dep β (i + 1), j)) =
        indicator_nnr (G.partition_block.snd_2 β) (i + 1) := funext (coordinate_formula_via_successor hs β hi)
    have e0 : (fun j => root_weighted_coefficient K dep τ (index_split_def K dep β i, j)) =
        indicator_nnr (G.partition_block.snd_2 β) i := funext (coordinate_formula_via_successor hs β (i.le_succ.trans hi))
    rw [e1, e0]
    exact consecutive_values_ordered hs β i

theorem parameter_data_structure.all_hypotheses_bundle_decaying_lambda_parameters.prime_avoidance_existence (h : K.all_hypotheses_bundle_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (R : approximation_data_diophantine_approximation_construction K dep τ) (triangle_inequality_preserved_by_linear_functional : List (ι → ℝ≥0)) (M : ℤ) (h_extra_22 : triangle_inequality_preserved_by_linear_functional.length ≤ K.Q)
    (hM : M ≠ 0) (place_log_norm_bound : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), step_condition_diophantine_approximation_construction R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ triangle_inequality_preserved_by_linear_functional, R.small_residual_bound q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := lattice_approximation.main_conjunction_holds_lattice_approximation
  have hN := h.from_parameter_inequality_bounds_2
  have hμ := hN.lattice_mu_nonneg
  have matrix_reduction := approx_finite_intersection_proof K.level (Finset.univ : Finset (index_type_with_power K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + node_weight_diophantine_approximation_construction K dep (index_split_def K dep x.1 x.2) + K.dist_approx ≤
        node_weight_diophantine_approximation_construction K dep (index_split_def K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → approximation_existence_diophantine_approximation_construction (A := A) (q := P) R.Z
        ((A.pl P).scale_selection ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (index_split_def K dep x.1 ((x.2 : ℕ) + 1))
          (v (index_split_def K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (index_split_def K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.decaying_lambda 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 x.1)
      · exact approx_monotone_in_threshold_proof K.level _ _ _ _
          (h.key_approximation_step (R.resolution_step_property hN hs x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact approx_monotone_in_threshold_proof K.level 0 _ _ _
          (approx_trivial_zero_multivariate_polynomial_homogeneous_3 K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.is_meet_generated (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.lie_algebra_data_2.1.le_integer_shift hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.q_lower_bound; omega) (by norm_num))
  have h_zero_locus_line := approx_finite_intersection_proof K.level triangle_inequality_preserved_by_linear_functional.toFinset K.level.alpha_real_definition
    (fun ω P => A.Sub_scaled P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => approx_monotone_in_threshold_proof K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.lie_algebra_data_field ω).1.low hN (hN.Q_pow_nat_ge_one 60))) le_rfl
      fun P _ hP => hP.1
  have h_smooth_coprime := approx_from_integer_bound_trivial K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using place_log_norm_bound)
  have evaluate_at_infty := approx_additive_proof K.level _ _ _ _ (approx_additive_proof K.level _ _ _ _ matrix_reduction h_zero_locus_line) h_smooth_coprime
  have hU : ((Finset.univ : Finset (index_type_with_power K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (card_bound_Q15 hN hs).2.1
  have q_leq_pow : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.Q_pow_monotone (show 1 ≤ 15 by norm_num)
  have hC : (triangle_inequality_preserved_by_linear_functional.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le triangle_inequality_preserved_by_linear_functional).trans h_extra_22) q_leq_pow
  have qj_le_mu : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.Q_pow_monotone (show 1 ≤ 20 by norm_num))
      hN.j_positive.le).trans hN.q_pow_20_times_J_le_mu
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.Q_lower_bound_100]) hμ
  have mul_u_le_mul_mu := mul_le_mul_of_nonneg_right hU hμ
  have h_span_ideal := mul_le_mul hC hN.sieve_constant.2.1 hN.sieve_constant.1 (hN.Q_pow_positive 15).le
  have lam_ge_hundred := mul_le_mul_of_nonneg_right (hN.Q_pow_gap_exceeds_100 (show 15 < 60 by norm_num)) hμ
  have q_pow_mu_nonneg : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.Q_pow_positive 15).le hμ
  obtain ⟨q, hq, ⟨q_in_set, h_smooth_bound⟩, q_in_span_2, -⟩ :=
    approx_nonempty_below_card_multivariate_polynomial_homogeneous_3 K.level _ _ evaluate_at_infty (hN.x_lt_card_of_le_q60_mu (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.level.homog_poly_degree := (K.level.prime_factor_log_bound q hq).2
  have h_log_pos_4 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have z_not_in_lattice := hN.level_plus_degree_bound
  have h_root_in_subfield := hN.good_seq_iterated_bound.2.1
  have hzJ := hN.good_seq_iterated_bound.2.2.1
  have length_le_diam : K.scaled_J_constant ≤ K.J := div_le_self hN.j_positive.le (hN.Q_pow_ge_one 13)
  set m := ⌊(K.scaled_J_constant - K.dist_approx) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.scaled_J_constant - K.dist_approx) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) h_log_pos_4.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.scaled_J_constant - K.dist_approx :=
    (le_div_iff₀ h_log_pos_4).1 (Nat.floor_le hpos)
  have hlo : K.scaled_J_constant - K.dist_approx < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ h_log_pos_4).1 (Nat.lt_floor_add_one _)
  have floor_log_pos : 0 < m := Nat.floor_pos.2 ((one_le_div h_log_pos_4).2 (by linarith))
  refine ⟨q, m, ⟨hq, floor_log_pos, by linarith, hhi, fun β i hi => ?_⟩, q_in_span_2,
    fun ω hω => h_smooth_bound ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (weight_two_sided_bounds hs _).2.1)
  have sieve_nonzero_cond : (m : ℝ) * Real.log (q : ℕ) + node_weight_diophantine_approximation_construction K dep (index_split_def K dep β i) + K.dist_approx ≤
      node_weight_diophantine_approximation_construction K dep (index_split_def K dep β (i + 1)) := by
    rw [weight_linear_in_index β hi1.le, weight_linear_in_index β hi1]
    push_cast
    linarith
  exact q_in_set ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ sieve_nonzero_cond (by linarith [hN.good_seq_iterated_bound.1])

end multivariate_polynomial_homogeneous.scale_params
