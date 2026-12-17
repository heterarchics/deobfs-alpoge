module
public import Proofs.witt_vector_teichmuller_lift
public import Proofs.valuation_height_cone
public import Proofs.unit_scalar_interpolation
public import Proofs.roots_of_unity_algebraic_integer
public import Proofs.vanishing_component_estimates
public import Proofs.binomial_transform_predicate
public import Proofs.cone_isometry_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

def unipotent_matrix (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two_of])

def witt_vector_mf_construction (c : Fin (r + 1) → ℕ → ℝ≥0) : W.M.F := cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power ι r α ω) 1

structure mf_interpolation_conditions (ξ : encoding_function_type W (m + 1)) (c : Fin (r + 1) → ℕ → ℝ≥0) (η : linear_recurrence_and_polynomial_bounds p W.M) : Prop where
  property_2 : η.martingale_integrable
  fib : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 →
    η.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = ξ (lift_to_zmod_power ι r) (binomial_lower_triangular_matrix r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (core_morphism_map (m + 1) c)
  main_bound_estimate_cone_pairing_bounds : martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (mapped_polynomial_element hφ (X := X) r).up η =
    -inner_product_form (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero (witt_vector_mf_construction (U := U) (m := m) S ι c)
  eval_bound_eq : martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero η = -inner_product_form (mapped_polynomial_element hφ (X := X) r).up (witt_vector_mf_construction (U := U) (m := m) S ι c)
  dg : η.sup_value ≤ -inner_product_form (mapped_polynomial_element hφ (X := X) r).up (witt_vector_mf_construction (U := U) (m := m) S ι c) - inner_product_form (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero (witt_vector_mf_construction (U := U) (m := m) S ι c)

theorem exists_mf_satisfying_conditions (hr : 1 ≤ r) (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c) :
    ∃ η : linear_recurrence_and_polynomial_bounds p W.M, mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η := by
  have hκ : 0 < inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := ok.pos
  have h1 : (graded_weight_vector r) 1 = 1 := by
    unfold graded_weight_vector
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (r + 1))]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hk : -graded_weight_vector r ≠ 0 := by
    intro h
    have h' := congrArg (fun f : ℕ →₀ ℤ => f 1) h
    simp [Finsupp.neg_apply, h1] at h'
  have hat : ∀ a, (mapped_polynomial_element hφ (X := X) r).up.pushforward_measure {a} = 0 := fun a => by
    show (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-graded_weight_vector r)).up).pushforward_measure {a} = 0
    rw [finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4]
    exact spectral_character_approximation.cone_evaluation_bounds.up_vanishes_on_singleton X hκ hk a
  obtain ⟨h_nu_in_lattice, h_det_nonzero⟩ := convergence_vanishing_estimates.vanishing_of_two_components_under_conditions S ι hφ (r := r) hU hUI ok hX
  obtain ⟨η, hfin, last_component_7, h0, hinf, main_theorem_assembly_3⟩ := spectral_character_approximation.cone_evaluation_bounds.existence_of_interpolating_function_cone_evaluation_bounds_3 (N := mapped_polynomial_element hφ (X := X) r) hat h_nu_in_lattice h_det_nonzero
    (convergence_vanishing_estimates.component_vanishing_at_level_m_plus_one S ι hU hUI hc) (convergence_vanishing_estimates.main_convergence_result_convergence_vanishing_estimates S ι hφ hU hUI ok hX hc)
    (fun s => ξ (lift_to_zmod_power ι r) (binomial_lower_triangular_matrix r (WittVector.teichmuller p s)) (core_morphism_map (m + 1) c))
    (fun s => cone_evaluation_bound S ι hφ hU hUI ok hξ hX hc s)
  exact ⟨η, hfin, fun s hs => last_component_7 s (Units.ne_zero s) hs, h0, hinf, main_theorem_assembly_3⟩

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
