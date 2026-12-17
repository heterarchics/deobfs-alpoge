module
public import Proofs.witt_vector_teichmuller_lift
public import Proofs.valuation_height_cone
public import Proofs.roots_of_unity_algebraic_integer
public import Proofs.constructed_object_bounds
public import Proofs.filtration_complement_evaluation
public import Proofs.teichmuller_rep_linear_map
public import Proofs.teichmuller_lift_properties
public import Proofs.gamma_bound_majorant
public import Proofs.cone_isometry_preservation
public import Proofs.conditional_lift_independence
public import Proofs.periodic_norm_bounds
public import Proofs.step_function_symmetry
public import Proofs.level_set_submodule

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.convergence_vanishing_estimates.binomial_transform_predicate_preservation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

theorem finprod_congr_binomial_transform_predicate_preservation {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {σ : Type} {s : Finset σ} {u v : σ → M.F}
    (h : ∀ i ∈ s, u i = v i) : span_of_finset_pairwise s u = span_of_finset_pairwise s v := by
  unfold span_of_finset_pairwise
  rw [List.map_congr_left (fun i hi => h i (Finset.mem_toList.1 hi))]

theorem hom_map_finprod {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K} {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ)
    {σ : Type} (s : Finset σ) (u : σ → M.F) : transported_element h (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => transported_element h (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => exact finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ _ _ _).trans (congrArg (transported_element h (u i) ⊞₂ ·) ih)

variable {p : ℕ} [Fact p.Prime]

theorem zero_satisfies_order_relation {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : filtration_pair Ω) : N.good_matrix_predicate 0 := (N.top_relation.step_partition_characterization 0).2 (by simp)

theorem norm_scaling_nonneg {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.bounded_lattice_approximation p D c y) (hc : 0 ≤ c)
    (a : ℝ≥0) : N.bounded_lattice_approximation p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using filtration_pair.bounded_lattice_approximation.zero_base_norm_bound_properties (N := N) (p := p) (D := D) (zero_satisfies_order_relation N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ha, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ha, e]
    exact h1

theorem norm_scaling_family_nonneg {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair Ω} {y : Ω.F} (h : eventually_bounded_family N p fun _ (_ : Unit) => y) (a : ℝ≥0) :
    eventually_bounded_family N p fun _ (_ : Unit) => a • y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => norm_scaling_nonneg ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem finite_sum_preserves_predicate_binomial_transform_predicate_preservation {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair Ω} {σ : Type} (s : Finset σ) {u : σ → Ω.F}
    (h : ∀ i, eventually_bounded_family N p fun _ (_ : Unit) => u i) : eventually_bounded_family N p fun _ (_ : Unit) => span_of_finset_pairwise s u := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => exact eventually_bounded_family.zero_base_norm_bound_properties fun _ _ => zero_satisfies_order_relation _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (h i).box ih

theorem map_preserves_predicate {M M' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair M} {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) {y : M.F}
    (hy : eventually_bounded_family N p fun _ (_ : Unit) => y) : eventually_bounded_family (N.map h) p fun _ (_ : Unit) => transported_element h y := by
  obtain ⟨c, hc⟩ := hy
  exact ⟨c, hc.mono fun D hD i => (filtration_pair.bounded_lattice_approximation.equivariant_norm_bound_properties h).2 (hD i)⟩

def binomial_transform_element {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : finsupp_zmod_p_pow p m :=
  ∑ l : Fin (r + 1), (((l : ℕ).choose (i : ℕ) : ℕ) : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)

theorem binomial_transform_diagonal_is_one {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : (binomial_transform_element (p := p) (m := m) r i) i = 1 := by
  simp [binomial_transform_element, Finsupp.finset_sum_apply, Finsupp.single_apply, Fin.val_inj]

theorem binomial_transform_embedding_compat {m : ℕ} (ι : ℕ ↪ ℕ) (r : ℕ) (i : Fin (r + 1)) :
    (fun ω => binomial_power_matrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => lift_to_zmod_power (p := p) (m := m) ι r β ω) i) =
      teichmuller_rep_eval ι (binomial_transform_element (p := p) (m := m) r i) := by
  funext ω
  rw [binomial_transform_element, teichmuller_rep_eval, conditional_lift_independence.binary_form_sum]
  simp [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct, lift_to_zmod_power, entropy_decomposition_determinant.probabilistic_independence_bounds.integral_step_def]

theorem difference_of_is_scalar {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (i : Fin (r + 1)) (k : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (scalar_multiple_of_set_sequence c U i k - scalar_multiple_of_set_sequence c U i (k + 1)) = (c i k - c i (k + 1)) • entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U := by
  funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, scalar_multiple_of_set_sequence, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have hU : μ ∉ U := fun h => hμ (hUI h)
    simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ, entropy_decomposition_determinant.module_map_teichmuller.combined_subspace, hU]

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.convergence_vanishing_estimates.binomial_transform_predicate_preservation

namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.convergence_vanishing_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem main_convergence_result_convergence_vanishing_estimates (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c) :
    eventually_bounded_family (mapped_polynomial_element hφ (X := X) r) p fun _ (_ : Unit) => cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power ι r α ω) 1 := by
  classical
  have hcell : ∀ α : Fin (r + 1), ∀ k ∈ Finset.range (m + 1),
      S.G (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (scalar_multiple_of_set_sequence c U α k - scalar_multiple_of_set_sequence c U α (k + 1))) (m + 1) (k + 1)
          (fun ω => binomial_power_matrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => lift_to_zmod_power ι r β ω) α) =
        transported_element hφ ((c α k - c α (k + 1)) • X.ζ (span_scaled_element (binomial_transform_predicate_preservation.binomial_transform_element (p := p) (m := m) r α) (k + 1))) := by
    intro α k hk
    have hk' : k + 1 ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    have hu : is_initial_value (binomial_transform_predicate_preservation.binomial_transform_element (p := p) (m := m) r α) := unit_digit_implies_property (binomial_transform_predicate_preservation.binomial_transform_diagonal_is_one r α)
    have hfg : (span_scaled_element (binomial_transform_predicate_preservation.binomial_transform_element (p := p) (m := m) r α) (k + 1)).FG := Submodule.fg_span_singleton _
    rw [binomial_transform_predicate_preservation.difference_of_is_scalar hUI, binomial_transform_predicate_preservation.binomial_transform_embedding_compat]
    show _ = finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) _
    rw [finite_strict_complete_distance.map_preserves_smul, hX _ (Or.inl hfg), S.fg_case_simplifies hfg, S.constructed_object_at_coordinate_equals_G ok.pf hu hk',
      S.g_homogeneous_in_gamma ok.pf _ hk' (coordinate_of_element_is_polynomial (ι := ι) hu)]
  have key : cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power ι r α ω) 1 =
      transported_element hφ (span_of_finset_pairwise Finset.univ fun α : Fin (r + 1) => span_of_finset_pairwise (Finset.range (m + 1)) fun k =>
        (c α k - c α (k + 1)) • X.ζ (span_scaled_element (binomial_transform_predicate_preservation.binomial_transform_element (p := p) (m := m) r α) (k + 1))) := by
    rw [binomial_transform_predicate_preservation.hom_map_finprod, cone_with_integer_shift, additive_combinatorics_sieve.Cone.cone_module_from_family]
    refine binomial_transform_predicate_preservation.finprod_congr_binomial_transform_predicate_preservation fun α _ => ?_
    rw [binomial_transform_predicate_preservation.hom_map_finprod, additive_combinatorics_sieve.mollifier_function_construction]
    exact binomial_transform_predicate_preservation.finprod_congr_binomial_transform_predicate_preservation (hcell α)
  rw [key]
  exact binomial_transform_predicate_preservation.map_preserves_predicate (N := X.sum_inr_zero_extension (-graded_weight_vector r)) hφ
    (binomial_transform_predicate_preservation.finite_sum_preserves_predicate_binomial_transform_predicate_preservation _ fun α => binomial_transform_predicate_preservation.finite_sum_preserves_predicate_binomial_transform_predicate_preservation _ fun k => binomial_transform_predicate_preservation.norm_scaling_family_nonneg (spectral_character_approximation.cone_evaluation_bounds.zeta_multiplicativity X _ _ _) _)

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.convergence_vanishing_estimates

end
