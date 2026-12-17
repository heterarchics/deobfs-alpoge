module
public import Proofs.witt_vector_teichmuller_lift
public import Proofs.valuation_height_cone
public import Proofs.det_truncation_invariance
public import Proofs.cone_decomposition_validity
public import Proofs.cone_set_integrability
public import Proofs.lattice_eval_orthogonal
public import Proofs.convex_cone_partial_sums
public import Proofs.probabilistic_independence_bounds_4
import Proofs.zmod_coeff_map_surjective
import Proofs.teichmuller_rep_linear_map

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.convergence_vanishing_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem outer_measure_bound_by_p (hUI : U ⊆ open_interval_one_to_p p) (μ : ℝ) : combined_subspace U μ ≤ (p : ℝ≥0) := by
  unfold combined_subspace
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

omit [NeZero p] in
theorem smul_sequence_properties_and_bounds_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun k => (hm k).const_smul t, ⟨t * B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show t • a k μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB k μ)
  · show t • a (k + 1) μ ≤ t • a k μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd k μ)
  · show t • a k = 0
    rw [hz k hk, _root_.smul_zero]

theorem function_satisfies_property_convergence_vanishing_estimates : uniform_random_variable fun ω (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
  have h := measurable_split_coordinates (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l) ω) =
      fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [lift_to_zmod_power]
    rw [scaled_grid_lattice.identity_coeff_at_index]
  rwa [e] at h

theorem vanishing_of_two_components_under_conditions (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) :
    (mapped_polynomial_element hφ (X := X) r).up.step_mean = 0 ∧ (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero.step_mean = 0 := by
  have hT : all_satisfy_predicate (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) := by
    intro i
    have hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop (m + 1) (additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) :=
      additive_combinatorics_sieve.Cone.cone_unit_satisfies (measurable_real_toNNReal.indicator hU.measurableSet)
        ⟨p, outer_measure_bound_by_p hUI⟩ le_rfl
    show additive_combinatorics_sieve.decreasing_truncated_sequence_prop (m + 1) ((r - (i : ℕ)) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    exact smul_sequence_properties_and_bounds_2 hb _
  have hd : (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero.step_mean = 0 := by
    rw [(cone_base_point_characterization S ι hφ (X := X) (r := r) hU hUI ok hX).2]
    exact ((additive_combinatorics_sieve.Cone.transform_preserves_validity S (fun i => hT (Fin.rev i))).apply_satisfies _ (function_satisfies_property_convergence_vanishing_estimates ι)).step_mean
  refine ⟨?_, hd⟩
  have h := (mapped_polynomial_element hφ (X := X) r).top_relation.negation_sum_is_zero
  linarith

theorem component_vanishing_at_level_m_plus_one (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (hc : antitone_finitely_supported (m + 1) c) :
    (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power ι r α ω) 1).step_mean = 0 := by
  have hT : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence c U) := by
    intro i
    refine ⟨fun k => (measurable_real_toNNReal.indicator hU.measurableSet).const_smul (c i k),
      ⟨c i 0 * p, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · show c i k • combined_subspace U μ ≤ c i 0 * p
      rw [smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.zero_le k)) (outer_measure_bound_by_p hUI μ)
    · show c i (k + 1) • combined_subspace U μ ≤ c i k • combined_subspace U μ
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.le_succ k)) le_rfl
    · show c i k • combined_subspace U = 0
      rw [hc.2 i k hk, _root_.zero_smul]
  exact ((additive_combinatorics_sieve.Cone.transform_preserves_validity S hT).apply_satisfies _ (finsupp_weight_graded_submodule.elementary_map_preserves_property (function_satisfies_property_convergence_vanishing_estimates ι) _)).step_mean

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.convergence_vanishing_estimates

end
