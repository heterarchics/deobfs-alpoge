module
public import Proofs.valuation_height_cone
public import Proofs.witt_vector_modular_forms
public import Proofs.binomial_matrix_approximation
public import Proofs.equidistribution_valuation_norm
public import Proofs.cone_truncation_bounds
public import Proofs.onepoint_smul_compat
public import Proofs.gl2_action_invariance
public import Proofs.witt_vector_teichmuller_2
public import Proofs.measure_cone_scalar_action
public import Proofs.det_truncation_invariance
public import Proofs.full_level_solution
public import Proofs.modular_filter_zeta
public import Proofs.modular_pair_splitting
public import Proofs.zmod_coeff_map_surjective

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

namespace reindexing_main_estimate

omit [W.IsDense] in
theorem teichmuller_map_is_measurable (ι : ℕ ↪ ℕ) (m r : ℕ) :
    uniform_random_variable (fun ω (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω) := by
  have h := measurable_split_coordinates (p := p) (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l) ω) =
      fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [lift_to_zmod_power]
    rw [scaled_grid_lattice.identity_coeff_at_index]
  rwa [e] at h

theorem main_estimate_with_shifted_index [NeZero p] {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) {lam : ℝ≥0} (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
    {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported (m + 1) c) {η : linear_recurrence_and_polynomial_bounds p W.M}
    (hη : witt_vector_modular_form_construction.mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η) :
    height_bound_structure_cone_evaluation_bounds_3 S (m + 1) U (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 c η := by
  obtain ⟨hcon, last_component_7, h_red, hfix, hpos, hneg⟩ := witt_vector_modular_form_construction.valuation_bound_and_norm_properties S ι hφ hU hUI ok hξ hX hc hη
  have hinf := witt_vector_modular_form_construction.main_iterative_bound S ι hφ hU hUI ok hξ hX hc hη
  have cubic_diophantine_bound_for_helper_fn := witt_vector_modular_form_construction.inductive_step_bound_and_agreement S ι hφ hU hUI ok hξ hX hc hη
  have h0 : option_int_type.def_height_bounds_and_constructions_3 p (some (0 : ℤ)) = ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
    simp [option_int_type.def_height_bounds_and_constructions_3, option_int_type.mk_word, onepoint_embedding_zmodp_to_k]
  refine ⟨hη.property_2, hfix, hpos, hneg, h_red, fun y hy hg => ?_, fun hg => ?_, fun hf => (hinf hf).1,
    fun hf => (hinf hf).2.1, fun hf => (hinf hf).2.2.1, fun hf => (hinf hf).2.2.2, fun hi => (cubic_diophantine_bound_for_helper_fn hi).1,
    fun hi => (cubic_diophantine_bound_for_helper_fn hi).2⟩
  · rw [h0]
    exact hcon y hy hg
  · rw [h0]
    exact last_component_7 hg

end reindexing_main_estimate

theorem interval_existence (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) {lam : ℝ≥0}
    (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hn : 1 ≤ n) :
    ∃ η : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → linear_recurrence_and_polynomial_bounds p W.M,
      (∀ v₀ c, antitone_finitely_supported n c → height_bound_structure_cone_evaluation_bounds_3 S n U Z v₀ c (η v₀ c)) ∧
      ∀ v₀ c h_coeff_bound_6 c', antitone_finitely_supported n c → antitone_finitely_supported n c' → nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c' U) →
        inner_product_form (η v₀ c) (η h_coeff_bound_6 c') = cone_pairing_sum p n (scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c' U) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ι⟩ : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.extension_homomorphism_existence hU hUI ok m ι
  obtain ⟨ξ, hξ⟩ := spectral_character_approximation.witt_vector_p_adic_framework.exists_solution p W D S U lam m hU hUI ok
  have hN : ∀ c : Fin (r + 1) → ℕ → ℝ≥0, ∃ η : linear_recurrence_and_polynomial_bounds p W.M,
      antitone_finitely_supported (m + 1) c → witt_vector_modular_form_construction.mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η := by
    intro c
    by_cases hc : antitone_finitely_supported (m + 1) c
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · obtain ⟨η, h⟩ := binomial_matrix_approximation.existence_of_approximation_eta S ι hφ hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
      · obtain ⟨η, h⟩ := witt_vector_modular_form_construction.exists_mf_satisfying_conditions S ι hφ hr hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
    · exact ⟨martingale_type_via_monotone_linear_growth.c_of_sub_eval _ 0, fun h => absurd h hc⟩
  choose h_complexity_nn h_nonneg_36 using hN
  have hL := reindexing_main_estimate.teichmuller_map_is_measurable (p := p) ι m r
  have hG : ∀ v₀ : ℤ, ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (fun ω α => lift_to_zmod_power (m := m) ι r α ω) =
      fun ω => binomial_power_matrix (v₀ : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v₀ => probabilistic_independence_bounds.modular_pair_constructions.equiv_basis_exists hL (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)
  choose g hg using hG
  refine ⟨fun v₀ c => martingale_type_via_monotone_linear_growth.gamma_order_equiv (witt_vector_modular_form_construction.unipotent_matrix (-(v₀ : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
      (martingale_type_via_monotone_linear_growth.hom (W.act.hom (g v₀)) (W.log_bound_invariant (g v₀) Unit) (h_complexity_nn c)), fun v₀ c hc => ?_,
    fun v₀ c h_coeff_bound_6 c' hc hc' hi => ?_⟩
  · exact witt_vector_modular_form_construction.sum_shift_congruence S hW hU hUI one_point_weighted_sum_probabilistic_independence_bounds hc
      (witt_vector_modular_form_construction.invariant_under_group_action_witt_vector_modular_form_construction S hU.measurableSet hUI hL (hg v₀) hc (reindexing_main_estimate.main_estimate_with_shifted_index S hU hUI ok ι hφ hξ hX hc (h_nonneg_36 c hc)))
  · exact witt_vector_modular_form_construction.witt_vector_group_action_equality S ι hφ hU hUI ok hξ hX hc hc' hi (h_nonneg_36 c hc) (h_nonneg_36 c' hc') one_point_weighted_sum_probabilistic_independence_bounds (hg v₀) (hg h_coeff_bound_6)

end spectral_character_approximation.cone_evaluation_bounds
