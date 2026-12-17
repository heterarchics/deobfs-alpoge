module
public import Proofs.norm_sum_approx_bound
public import Proofs.isometric_norm_quadratic_bounds
public import Proofs.approximation_lower_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.density_estimate_extension
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_density_estimate_density_estimate_extension (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r F → ∀ h_filtration_3 : ℕ, cF ≤ h_filtration_3 → ∀ (K : extension_data_structure E m r F h_filtration_3) (j : Fin 2)
      (A : product_finite_type → vec_mod_q E.w.D E.top), uniform_random_variable A →
      probability_x (fun ω => E.w.twisted_module_map 1 A ω ≠
        E.w.twisted_module_map 1 (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) ω) ≤ E.sc.τ / 4 →
      automorphism_family_distance m (E.mk_word (F r)) (E.mk_word (F r)) - (E.Z ^ k)⁻¹ ≤
        inner_product_form (E.S.residual_map (build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) (E.eval_S (E.mk_word (F r)) E.top A) := by
  intro k
  obtain ⟨c₁, f₁, h₁⟩ := bilinear_form_root_geometry.main_approximation_bound_approximation_perturbation_bounds hH k
  obtain ⟨c₂, f₂, h₂⟩ := bilinear_form_root_geometry.main_approximation_inequality_approximation_perturbation_bounds hH k
  obtain ⟨c₃, f₃, h₃⟩ := bilinear_form_root_geometry.main_lower_bound_approximation_perturbation_bounds hH k
  refine ⟨max c₁ (max c₂ c₃), max f₁ (max f₂ f₃), ?_⟩
  intro E hE m r F hm witt_map_eq hmn hr h_lin_indep_3 hF h_filtration_3 hcF K j A hA hpr
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r F hm witt_map_eq hmn hr h_lin_indep_3 hF h_filtration_3
    (le_trans (le_max_left _ _) hcF) K j A hA hpr
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r F hm witt_map_eq hmn hr h_lin_indep_3 hF h_filtration_3
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcF) K j
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r F hm witt_map_eq hmn hr h_lin_indep_3 hF h_filtration_3
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcF) K j
  linarith

end spectral_character_approximation.density_estimate_extension

end
