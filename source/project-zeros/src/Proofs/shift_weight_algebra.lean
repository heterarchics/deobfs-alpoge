module
public import Proofs.residue_sieve_approximation
public import Proofs.tower_projection_smul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem bundle_section_ext {y y' : approximation_data_field_sieve_construction w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

theorem distance_triangle {y y' y'' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : matrix_word_data.corner_distance_structure y y' e) (h' : matrix_word_data.corner_distance_structure y' y'' e') :
    matrix_word_data.corner_distance_structure y y'' (e + e') := by
  intro X hX
  exact (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem approx_error_monotone {y y' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : matrix_word_data.corner_distance_structure y y' e) (he : e ≤ e') : matrix_word_data.corner_distance_structure y y' e' := by
  intro X hX
  exact (h X hX).trans he

theorem shift_smul_commute (c ρ : ℝ≥0) (φ : Γ → Θ) (y : approximation_data_field_sieve_construction w Γ) :
    approximation_data_field_sieve_construction.smul c (matrix_word_data.perturbed_element_construction ρ φ y) = matrix_word_data.perturbed_element_construction (c * ρ) φ (approximation_data_field_sieve_construction.smul c y) := by
  apply bundle_section_ext
  funext X
  show c • (y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) =
    c • y.Y X ⊞₂ (c * ρ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)
  rw [normed_smul_metric_space.smul_dist_add, smul_smul]

theorem shift_composition_additive_shift_weight_algebra (ρ ρ' : ℝ≥0) (φ : Γ → Θ) (y : approximation_data_field_sieve_construction w Γ) :
    matrix_word_data.perturbed_element_construction ρ φ (matrix_word_data.perturbed_element_construction ρ' φ y) = matrix_word_data.perturbed_element_construction (ρ' + ρ) φ y := by
  apply bundle_section_ext
  funext X
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.add_smul_iterate _ _ _ _

theorem shift_id_equals_add_constant (ρ : ℝ≥0) (u : approximation_data_field_sieve_construction w Γ) : matrix_word_data.perturbed_element_construction ρ id u = matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ρ) u := by
  apply bundle_section_ext
  funext X
  exact normed_smul_metric_space.op_commutativity _ _

theorem constant_as_shift_of_zero (ρ : ℝ≥0) : (approximation_data_field_sieve_construction.scaled_cycle ρ : approximation_data_field_sieve_construction w Γ) = matrix_word_data.perturbed_element_construction ρ id matrix_word_data.zero_2 := by
  apply bundle_section_ext
  funext X
  exact (normed_smul_metric_space.midpoint_zero_left _).symm

theorem add_smul_distributive (P Q : approximation_data_field_sieve_construction w Γ) (a b : ℝ≥0) :
    matrix_word_data.add (matrix_word_data.add P (approximation_data_field_sieve_construction.smul a Q)) (approximation_data_field_sieve_construction.smul b Q) = matrix_word_data.add P (approximation_data_field_sieve_construction.smul (a + b) Q) := by
  apply bundle_section_ext
  funext X
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.add_smul_iterate _ _ _ _

theorem split_shift_decomposition (θ ρ : ℝ≥0) (hθ : 0 < θ) (h_theta_rho_pos : θ ≤ ρ) (y : approximation_data_field_sieve_construction w Γ) :
    matrix_word_data.corner_distance_structure (matrix_word_data.scale_tower θ (matrix_word_data.perturbed_element_construction ρ id y)) (matrix_word_data.perturbed_element_construction (ρ - θ) id y) 0 := by
  set Z := matrix_word_data.perturbed_element_construction (ρ - θ) id y with one_point_weighted_sum_probabilistic_independence_bounds
  have hY : ∀ X, (approximation_data_field_sieve_construction.smul θ (approximation_data_field_sieve_construction.smul θ⁻¹ Z)).Y X = Z.Y X := by
    intro X
    show θ • θ⁻¹ • Z.Y X = Z.Y X
    rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
  have h1 : matrix_word_data.perturbed_element_construction ρ id y = matrix_word_data.add (approximation_data_field_sieve_construction.smul θ (approximation_data_field_sieve_construction.smul θ⁻¹ Z)) (approximation_data_field_sieve_construction.scaled_cycle θ) := by
    apply bundle_section_ext
    funext X
    show _ = (approximation_data_field_sieve_construction.smul θ (approximation_data_field_sieve_construction.smul θ⁻¹ Z)).Y X ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X
    rw [hY X]
    show y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => id (X o)) =
      (y.Y X ⊞₂ (ρ - θ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => id (X o))) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => id (X o))
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.add_smul_iterate, tsub_add_cancel_of_le h_theta_rho_pos]
  have key := spectral_character_approximation.Filter.filter_operator_projection.smul_add_triangle_inequality (approximation_data_field_sieve_construction.smul θ⁻¹ Z) θ
  rw [h1]
  intro X hX
  have h := key X hX
  rw [hY X] at h
  exact h

end spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra
