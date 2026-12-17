module

public import Proofs.diophantine_approximation_stability
public import Proofs.approximation_error_transfer_2
public import Proofs.diophantine_approximation_close_points
public import Proofs.threshold_existence_c_top
public import Proofs.crt_zmod_gauss_sum_2
public import Proofs.approximation_distance_bound_2
public import Proofs.approximation_weighted_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_refinement_diophantine_approximation_main_10 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a s : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a → bounded_measurable_function.is_pull_family E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.closeness_condition m r (E.Z ^ k')⁻¹ s →
      E.closeness_condition m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨k₁, c₁, cubic_diophantine_bound_for_helper_fn⟩ := approximation_error_transfer_diophantine_approximation_main_10 (L := L) k
  obtain ⟨k₂, c₂, multi_index_state_construction⟩ := main_contradiction_theorem (L := L) 0 k₁
  obtain ⟨k₃, c₃, cl_plus_aj_bound⟩ := approximation_bounds_and_height_estimates.defect_term (L := L) k₂
  obtain ⟨c₄, box_extension_bound⟩ := approximation_bounds_and_height_estimates.Z_satisfies_relation (L := L) k₂
  obtain ⟨h_witness_20, hframe⟩ := approximation_bounds_and_height_estimates.param_matrix (L := L)
  obtain ⟨c₆, h_good_regime⟩ := approximation_bounds_and_height_estimates.existence_of_threshold_c_top (L := L)
  refine ⟨k₃, max c₁ (max c₂ (max c₃ (max c₄ (max h_witness_20 c₆)))), ?_⟩
  intro E hE m r a s hm witt_map_eq hmn ha hs hr hle chi_exists
  have h₁ : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h₂ : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h₄ : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _))
  have h₅ : E.valid_encoding_structure_conditional_midpoint_protocol h_witness_20 := hE.mono (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  have h₆ : E.valid_encoding_structure_conditional_midpoint_protocol c₆ := hE.mono (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  refine cubic_diophantine_bound_for_helper_fn E h₁ m r a hm witt_map_eq hmn ha hr ?_
  intro depth_bound_hypothesis
  obtain ⟨D, D₁, D₂, A₁, A₂, W, Ê, H₁, H₂, hU, hA₁, hA₂, h_exists_14, h_lift_bound, hD, h_intro_19, h_decomp_condition, w_extra, h_decomp_10, term_kucbey, uniform_independent_approx,
    h_frame_result⟩ := hframe E h₅ m r a hm witt_map_eq hmn ha hr depth_bound_hypothesis
  have bilinear_form_sub_left : E.parameter_size_constraints_complexity_degree_bounds m s E.top := (h_good_regime E h₆ m r s hm witt_map_eq hmn hs hr depth_bound_hypothesis).1
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (0 : ℕ) := by simp
  exact multi_index_state_construction E h₂ m r a (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) Ê H₁ H₂ A₁ A₂
    (E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D) hcard hm witt_map_eq hmn ha hr (fun _ => bilinear_form_sub_left) hU hA₁ hA₂ h_exists_14 h_lift_bound
    (box_extension_bound E h₄ m r a s hm witt_map_eq hmn ha hs hr depth_bound_hypothesis D W h_intro_19)
    (cl_plus_aj_bound E h₃ m r a s hm witt_map_eq hmn ha hs hr hle chi_exists depth_bound_hypothesis D D₁ A₁ W hD h_decomp_condition hA₁ h_decomp_10 uniform_independent_approx)
    (cl_plus_aj_bound E h₃ m r a s hm witt_map_eq hmn ha hs hr hle chi_exists depth_bound_hypothesis D D₂ A₂ W hD w_extra hA₂ term_kucbey h_frame_result) depth_bound_hypothesis

end spectral_character_approximation.main_structure_spectral_character_approximation

end
