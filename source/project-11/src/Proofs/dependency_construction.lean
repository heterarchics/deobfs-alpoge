import Proofs.diophantine_approximation_resolution
import Proofs.exp_log_power_bound
import Proofs.twisted_action_evaluation
import Proofs.sqrt_distance_bound
import Proofs.adelic_sum_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem dependent_type_construction_main (hs : valid_dependency_structure K dep τ) :
    valid_tree_structure (fun β : partition_block dep => promote_node K dep τ (β, false))
      fun β => (.inr (β, true) : extended_index_type_diophantine_approximation_construction K dep) :=
  ⟨fun _ _ e => congrArg Prod.fst (encoding_map_injective_diophantine_approximation_construction hs e),
    fun β β' => successor_never_inr (K := K) β β' (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β))⟩

omit [DecidableEq ι] in
private theorem function_equality_under_agreement (hs : valid_dependency_structure K dep τ) (ω : ι → ℝ≥0) (β : partition_block dep)
    (hω : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)) :
    (fun j => (full_weighted_coefficient K dep τ + extended_weighted_coefficient K dep τ ω) (promote_node K dep τ (β, false), j)) =
      fun j => (full_weighted_coefficient K dep τ + extended_weighted_coefficient K dep τ ω) (.inr (β, true), j) := by
  funext j
  simp only [Pi.add_apply, false_case_composition hs, (weight_extension_property ω).1]
  simp [full_weighted_coefficient, extended_weighted_coefficient, terminal_weighted_coefficient, hω]

namespace step_condition_diophantine_approximation_construction
variable {R : approximation_data_diophantine_approximation_construction K dep τ} {q : Nat.Primes} {m : ℕ}

theorem log_q_distance_bound_distance_bound_composition (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (hg : step_condition_diophantine_approximation_construction R q m) (ω : ι → ℝ≥0) (z : ι → ℤ) (g : exists_renaming_subgroup) (hz : ∀ l, ω l ≠ τ l → z l = 0)
    (hoff : disagreement_probability_le (apply_function_to_family g R.Z) (compose_integer_map (lifted_operator_z K dep τ z) R.Z) K.π) :
    Real.log (q : ℕ) * dist (g • R.scaled_weighted_element q m ω) (R.scaled_weighted_element q m ω) ≤
      K.decaying_lambda 10 * K.J := by
  have antitone_bound := h.ge_one_bounded (i := 60) (by norm_num)
  have hQ (j : ℕ) : 100 ≤ K.Q ^ (j + 1) := by
    simpa using h.Q_pow_gap_exceeds_100_nat (i := 0) (j := j + 1) j.succ_pos
  have hw := R.lie_algebra_data_2.partial_sum_in_set h (R.lie_algebra_bound ω) (le_trans (by norm_num) (hQ 59))
  have h_approx_bound_5 := (hw.smul h g R.indexed_family_indep.1).decrease_index_under_perturbation (i := 99) h hoff
  have h_update_preserves_decaying := (parameter_data_structure.update_preserves_predicate_decaying_lambda_parameters _ _ _ _ _ _ _
    (dependent_type_construction_main hs) fun β => ?_).1 h_approx_bound_5
  · have weighted_monomial_function := (parameter_data_structure.level_bound_and_transfer_existence h (Z' := R.Z) g R.indexed_family_indep (fun x => (level_size_membership h x).2)
      (card_bound_Q15 h hs).1).2.1
    have hd := h_update_preserves_decaying.approximation_distance_estimates h weighted_monomial_function hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.decaying_lambda 60 := by
      have := (abs_le.1 hd.1).2
      rw [hd.2.2.2.2, sub_zero] at this
      linarith
    have intro_2 : dist (g • R.scaled_weighted_element q m ω) (R.scaled_weighted_element q m ω) ≤ m * (7 * K.decaying_lambda 60) := by
      unfold approximation_data_diophantine_approximation_construction.scaled_weighted_element
      rw [← (A.embed_equivariant q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 chain_of_boxes.o).1]
      refine ((A.pl q).embed_is_lipschitz _ _).trans ?_
      rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, ← admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm : m * Real.log (q : ℕ) ≤ K.scaled_J_constant := hg.hi.trans (sub_le_self _ h.good_seq_iterated_bound.1)
    have h_power_shift_2 := h.gap_exceeds_100 (i := 10) (j := 73) (by norm_num)
    calc Real.log (q : ℕ) * dist (g • R.scaled_weighted_element q m ω) (R.scaled_weighted_element q m ω)
        ≤ (m * Real.log (q : ℕ)) * (7 * K.decaying_lambda 60) := by
          nlinarith [mul_le_mul_of_nonneg_left intro_2 nonvanishing_log_representation]
      _ ≤ K.scaled_J_constant * (7 * K.decaying_lambda 60) := by gcongr
      _ = 7 * (K.decaying_lambda 73 * K.J) := by rw [mul_left_comm, K.sequence_shift_identity]
      _ ≤ K.decaying_lambda 10 * K.J := by nlinarith [h.j_positive, h.pos_constant_q_pow_bounds_2 73]
  · by_cases hω : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)
    · exact .inr fun l => (congrArg (tag_of · l) (function_equality_under_agreement hs ω β hω)).le
    · exact .inl (hz _ hω)

end step_condition_diophantine_approximation_construction

theorem parameter_data_structure.all_hypotheses_bundle_decaying_lambda_parameters.existence_nondivisible_element (h : K.all_hypotheses_bundle_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (triangle_inequality_preserved_by_linear_functional : List (ι → ℝ≥0)) (M : ℤ) (h_extra_22 : triangle_inequality_preserved_by_linear_functional.length ≤ K.Q) (hM : M ≠ 0)
    (place_log_norm_bound : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ a : construction_data_diophantine_approximation_construction K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ triangle_inequality_preserved_by_linear_functional, (∀ l, ω l = τ l ∨ ω l = 0) → a.weight_optimality ω := by
  have hu := h.from_parameter_inequality_bounds_2
  obtain ⟨R⟩ := h.existence_of_resolution_diophantine_approximation_construction hs
  obtain ⟨q, m, hg, hdvd, app_top_compat⟩ := h.prime_avoidance_existence hs R triangle_inequality_preserved_by_linear_functional M h_extra_22 hM place_log_norm_bound
  obtain ⟨exp_nilpotent_intertiner, move, homogeneous_component_preserved_under_move, hoff⟩ := hg.exists_equiv_data hu hs
  have distance_p1X_2L (β : partition_block dep) : node_weight_diophantine_approximation_construction K dep (promote_node K dep τ (β, true)) + K.dist_approx ≤
      node_weight_diophantine_approximation_construction K dep (promote_node K dep τ (β, false)) := by
    have htop := (weight_two_sided_bounds hs (G.partition_block.fst_2 β)).2.1
    have : 0 ≤ (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) : ℝ) * K.scaled_J_constant := by
      have := hu.pos_constant_q_pow_bounds_3; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.j_positive; positivity
    change K.dist_approx + K.dist_approx ≤ node_weight_diophantine_approximation_construction K dep (index_split_def K dep β (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)))
    rw [weight_linear_in_index β htop]
    linarith [hu.good_seq_iterated_bound.2.2.2.1]
  refine ⟨⟨q, R.scaled_base_element q m, R.promoted_Z, node_weight_diophantine_approximation_construction K dep ∘ promote_node K dep τ,
    fun l => m * degree_bound_diophantine_approximation_construction K τ l, move, hg.mem, ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1, R.transcendence_basis,
    fun _ => level_size_membership hu _, distance_p1X_2L, exp_nilpotent_intertiner, homogeneous_component_preserved_under_move, fun z hz => (hoff z hz).2, hg.distance_bound_under_constraints hu hs,
    hg.top_level_bound_under_valid_dependency hu hs, hg.main_result_composition_distance_bound_composition hu hs, hg.main_result_scaled hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.scaled_weighted_element q m ω, ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1, hg.main_construction_property_distance_bound_composition hu hs ω hτ (app_top_compat ω hω),
      fun z hz h_weight_2 => hg.log_q_distance_bound_distance_bound_composition hu hs ω z _ h_weight_2 (hoff z hz).1⟩⟩

end multivariate_polynomial_homogeneous.scale_params
