module
public import Proofs.onepoint_measure_construction
public import Proofs.sieve_pair_existence

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem main_asymptotic_existence_distance_bound_and_measure_construction (good_points_density : zeta_measure_structure D) (hw : prime_interval_and_condition_prop) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)} (hU : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg))
    {V : Fin 2 → product_finite_type → ℤ} (hV : ∀ i, DependsOn (V i) (I₀ : Set pair_index_type_entropy_decomposition_determinant)) {τ₀ : ℝ} (exists_good_approximation : valid_modular_assignment τ₀ ![convolution_arg_2, convolution_arg] V)
    {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J] {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ}
    {Lv : Λ → product_finite_type → ℤ} {η δ ζ ρ : ℝ} (hL : domination_data_structure W n convolution_arg_2 convolution_arg I₀ N' η ζ ρ S ν a a' sl Lv) (hcard : N'.card = k)
    (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S) (hnp : n * Real.log p ≤ S) (h_obtain_5 : norm_from_origin (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) + 1 ≤ S)
    (ht : 1 ≤ t) (hζ : ζ ≤ 1) (zeta_nonneg : 0 ≤ ζ) (k_at_least_three : 3 ≤ k) (theorem_implies : k * t ≤ p) (hτ : τ₀ ≤ 1 / 8)
    (h_nonneg_36 : 8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * τ₀) + 4 * τ₀ * (n * Real.log p)) ≤ δ ^ 2 / 4)
    (hη : 0 ≤ η) (sieve_error_bound_3 : δ ^ 2 / 4 + 2 * η + parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1) (h_delta_nonneg_3 : 0 < δ) :
    ∀ᶠ I in atTop, ∀ [Fintype (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds I₀) I)],
      Nonempty (main_hypothesis_structure_distance_bound_and_measure_construction good_points_density n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds I₀) I) N' ν a a' sl Lv
        (parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound S k) (1 / k) δ S η (δ ^ 2 / 4) ζ ρ) := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_kernel_cond : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_entropy_bound_7 := main_entropy_dependence_bound good_points_density hV exists_good_approximation hτ h_kernel_cond
  have hHN : diophantine_approximation_condition_additive_combinatorics_sieve good_points_density n I₀ ![convolution_arg_2, convolution_arg] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (h_entropy_bound_7 a c ha hc ha' hc' v).mono h_nonneg_36
  have card_filter_bound : (additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition.image_of_integer_map N').card = k := by
    classical
    unfold additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition.image_of_integer_map
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact hcard
  have h_k_delta_bound_2 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := main_additive_combinatorics_sieve (good_points_density := good_points_density) hw h hU (N' := additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition.image_of_integer_map N') (by omega) h_k_delta_bound_2 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition.image_of_integer_map N').card : ℝ)⁻¹ + 1 / k) = parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound S k := by
    rw [card_filter_bound]
    simp [parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound, one_div]
  rw [eT] at T
  have h_delta_prime_bound : 1 / (k : ℝ) ≤ parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 transition_matrix_existence.le
    simp only [parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound, one_div]
    nlinarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.proj_fixed_points (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds I₀) I)
        (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (cone_construction_cone_evaluation_decomposition_2 good_points_density n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexed_module_construction W I₀))
        (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (cone_construction_cone_evaluation_decomposition_2 good_points_density n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n)
          (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexed_module_construction W I₀)) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.projection_convergence (independent_family_measure.reindex_is_local _) _ (by positivity)
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      unit_interval_measure := hU
      T := T
      h_delta_prime_bound := h_delta_prime_bound
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      h_norm_bound_21 := h_obtain_5
      ht := ht
      hH := hHN
      lifts := hL
      hcard := hcard
      hζ := hζ
      k_at_least_three := k_at_least_three
      theorem_implies := theorem_implies
      hG := fun g hg => hg.1
      hpr := hI
      hη := hη
      h_nonneg_36 := by positivity
      sieve_error_bound_3 := sieve_error_bound_3
      hδ1 := hδ1
      h_delta_nonneg_3 := h_delta_nonneg_3.le
      delta_nonneg := h_k_delta_bound_2.le
      zeta_nonneg := zeta_nonneg }

end additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition
