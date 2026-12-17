module

public import Proofs.cone_pairing_bounds
public import Proofs.witt_coefficient_section_valuation
public import Proofs.abel_summation_truncation
public import Proofs.gauge_function_additivity
import Proofs.zmod_coeff_map_surjective
import Proofs.teichmuller_rep_linear_map
import Proofs.inner_product_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem teichmuller_map_is_measurable : uniform_random_variable fun ω (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
  have h := measurable_split_coordinates (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l) ω) =
      fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [lift_to_zmod_power]
    rw [scaled_grid_lattice.identity_coeff_at_index]
  rwa [e] at h

omit [NeZero p] in
theorem cofinite_onepoint_nonunit_implies_frequently {P : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → Prop}
    (h : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 → P ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} :
    Set (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem valuation_bound_and_norm_properties (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c)
    {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η) :
    (∀ y, antitone_finitely_supported (m + 1) y → approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U) →
      cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0) η) ∧
    (approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence c U) →
      η.support_pair ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0) ∧
    norm_from_origin η ^ 2 = cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c U) ∧
    (∀ s, stabilizer_of_coloring (fun (ω : product_finite_type) (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω) (η.support_pair s)) ∧
    (∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η) ∧
    ∀ B : partition_block, -cone_self_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (B.tag_negate W)) η := by
  classical
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω := teichmuller_map_is_measurable ι
  haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hcon := cone_pairing_bounds.main_bound_estimate_cone_pairing_bounds S ι hφ hU hUI ok hξ hX hc hη
  have h_red : norm_from_origin η ^ 2 = cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c U) := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
    have h0 : t ≠ 0 := fun h => ht (by simp [h])
    have h1 : t ≠ 1 := fun h => ht (by simp [h])
    have hf := hη.fib (Units.mk0 t h0) h1
    simp only [Units.val_mk0] at hf
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 η ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ← norm_sq_eq_sq_norm, hf]
    exact inner_product_xi_same_x S hU hUI ok hξ hc hc one_point_weighted_sum_probabilistic_independence_bounds _
  have hT : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence c U) := binomial_matrix_interpolation_properties.single_term_is_good hc hU.measurableSet hUI
  refine ⟨hcon, fun hg => ?_, h_red, cone_pairing_bounds.span_implies S ι hφ hU hUI ok hξ hX hc hη, fun u hu => ?_, fun B => ?_⟩
  · have h := hcon c hc hg
    have h2 := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound η ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
      (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0)
    have iterated_tower_bounds_2 : norm_from_origin (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0) ^ 2 =
        cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c U) := by
      rw [← norm_sq_eq_sq_norm]
      exact cross_eval_same_residue S hT hT one_point_weighted_sum_probabilistic_independence_bounds (some 0)
    have hf : norm_from_origin (η.support_pair ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) ^ 2 = cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c U) := by
      rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
      exact h_red
    apply normed_smul_metric_space.inner_product_identities.eq_of_norm_sum_le_inner
    rw [hf, iterated_tower_bounds_2, inner_symm_normed_cone_structure]
    linarith
  · refine ge_of_tendsto (martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η) (cofinite_onepoint_nonunit_implies_frequently fun s hs => ?_)
    rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, hη.fib s hs, inner_symm_normed_cone_structure]
    exact nonneg_of_smoothed_sum S hU hUI ok hξ hc one_point_weighted_sum_probabilistic_independence_bounds _ hu
  · refine ge_of_tendsto (martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (B.tag_negate W)) η) (cofinite_onepoint_nonunit_implies_frequently fun s hs => ?_)
    rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, hη.fib s hs, inner_symm_normed_cone_structure]
    exact general_lower_bound S hU hUI ok hξ hc one_point_weighted_sum_probabilistic_independence_bounds _ B

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
