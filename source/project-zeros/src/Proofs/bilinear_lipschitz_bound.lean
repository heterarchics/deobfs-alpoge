module

public import Proofs.radon_nikodym_approximation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.bilinear_lipschitz_and_group_action

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds spectral_character_approximation.matroid_extension
open scoped NNReal

variable {𝔏 : Type*} [valued_complete_lattice 𝔏] {X : Type*} [MetricSpace X]

theorem add_closed_bilinear_lipschitz_and_group_action {p q : step_function_structure_entropy_decomposition_determinant 𝔏} (hp : is_zero_element p) (hq : is_zero_element q) : is_zero_element (p ⊞₂ q) := by
  have h1 := normed_smul_metric_space.additive_pairing (step_function_structure_entropy_decomposition_determinant.const (1 : ℝ) : step_function_structure_entropy_decomposition_determinant 𝔏) p q
  have h2 := normed_smul_metric_space.additive_pairing (step_function_structure_entropy_decomposition_determinant.const (-1 : ℝ) : step_function_structure_entropy_decomposition_determinant 𝔏) p q
  simp only [step_function_structure_entropy_decomposition_determinant.pairing_const_left] at h1 h2
  unfold is_zero_element at hp hq ⊢
  exact le_antisymm (by linarith) (by linarith)

theorem norm_subadditive_norm_group_action_properties (x y : step_function_structure_entropy_decomposition_determinant 𝔏) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h1 : dist (x ⊞₂ y) x = norm_from_origin y := by
    rw [dist_comm]
    exact normed_smul_metric_space.dist_op_right x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + norm_from_origin y
  linarith

theorem bilinear_lipschitz_y (S : retraction_structure 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.term_index_type) {y y' x : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y)
    (hy' : is_zero_element y') (hx : is_zero_element x) :
    |S.defect_term Λ y (S.R Λ x) - S.defect_term Λ y' (S.R Λ x)| ≤ dist y y' * norm_from_origin x := by
  have hm := S.mem_z Λ hΛ x hx
  have h := S.b_lipschitz _ hm _ (S.cartan_matrix_subset hΛ) y y' hy hy'
  rw [S.dist_eq_norm_2 Λ hΛ x hx] at h
  have e : S.defect_term Λ y (S.R Λ x) - S.defect_term Λ y' (S.R Λ x) =
      (S.b y (S.R Λ x) - S.b y' (S.R Λ x)) - (S.b y Λ - S.b y' Λ) := by
    unfold retraction_structure.defect_term
    ring
  rw [e]
  exact h

theorem bilinear_lipschitz_in_second_arg (S : retraction_structure 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.term_index_type) {y x x' : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y)
    (hx : is_zero_element x) (hx' : is_zero_element x') :
    |S.defect_term Λ y (S.R Λ x) - S.defect_term Λ y (S.R Λ x')| ≤ norm_from_origin y * dist x x' := by
  have hm := S.mem_z Λ hΛ x hx
  have hm' := S.mem_z Λ hΛ x' hx'
  have h := S.b_lipschitz _ hm _ hm' y 0 hy step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  rw [S.prime_pl_coeff_zero _ hm, S.prime_pl_coeff_zero _ hm', sub_zero, sub_zero] at h
  have hd := S.retraction_lipschitz_2 Λ hΛ x x' hx hx'
  have e : S.defect_term Λ y (S.R Λ x) - S.defect_term Λ y (S.R Λ x') = S.b y (S.R Λ x) - S.b y (S.R Λ x') := by
    unfold retraction_structure.defect_term
    ring
  rw [e]
  calc _ ≤ dist y 0 * dist (S.R Λ x) (S.R Λ x') := h
    _ ≤ dist y 0 * dist x x' := mul_le_mul_of_nonneg_left hd dist_nonneg

theorem bilinear_approximation_error_bound (S : retraction_structure 𝔏 X) {is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)} {Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏)}
    {P : Finset (step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏)} {e ε κ r r' : ℝ} {Λ : X} (hΛ : Λ ∈ S.term_index_type)
    (hst : S.descent_target_property is_admissible_packing Y P e ε Λ) (hL : good_pair_set_condition Y P r) (normalized_cross_term : approximation_set_condition Y r' κ is_admissible_packing) {A : ℝ≥0}
    {ρ θ : ℝ} {u₀ u₁ z₁ w₁ z₂ w₂ : step_function_structure_entropy_decomposition_determinant 𝔏} (lex_value_group : A • u₀ ∈ Y) (h_u0_le_u : is_zero_element u₀) (hu₁ : is_zero_element u₁)
    (hz₁ : is_zero_element z₁) (hw₁ : is_zero_element w₁) (hz₂ : z₂ ∈ is_admissible_packing) (hw₂ : is_zero_element w₂) (smul_good_sequence : A • w₂ ∈ is_admissible_packing)
    (hdu : dist u₁ u₀ ≤ θ) (det_nonzero : dist z₁ z₂ ≤ θ) (diagonal_neg_x : dist w₁ w₂ ≤ θ) (norm_sq_eq_3 : norm_from_origin u₀ ≤ ρ)
    (hnz : norm_from_origin z₁ ≤ ρ) (norm_sq_bound_6 : norm_from_origin w₁ ≤ ρ) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.defect_term Λ z₁ (S.R Λ (A • (u₁ ⊞₂ w₁))) - S.defect_term Λ z₁ (S.R Λ (A • w₁))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (6 * ρ + 4 * θ) := by
  have hθ : 0 ≤ θ := dist_nonneg.trans hdu
  have hρ : 0 ≤ ρ := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _).trans norm_sq_eq_3
  have hA : (0 : ℝ) ≤ A := A.2
  have h_approx_17 : is_zero_element z₂ := (normalized_cross_term z₂ hz₂).1
  have ha₁ : is_zero_element (A • (u₁ ⊞₂ w₁)) := retraction_structure.scalar_mul_preserves_regular (add_closed_bilinear_lipschitz_and_group_action hu₁ hw₁) A
  have hb₁ : is_zero_element (A • (u₀ ⊞₂ w₂)) := retraction_structure.scalar_mul_preserves_regular (add_closed_bilinear_lipschitz_and_group_action h_u0_le_u hw₂) A
  have hc₁ : is_zero_element (A • w₁) := retraction_structure.scalar_mul_preserves_regular hw₁ A
  have hc₂ : is_zero_element (A • w₂) := retraction_structure.scalar_mul_preserves_regular hw₂ A
  have h_norm_bound_36 : norm_from_origin u₁ ≤ ρ + θ := by
    have := dist_triangle u₁ u₀ 0
    change dist u₀ 0 ≤ ρ at norm_sq_eq_3
    change dist u₁ 0 ≤ ρ + θ
    linarith
  have h_norm_bound_60 : norm_from_origin z₂ ≤ ρ + θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at det_nonzero
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + θ
    linarith
  have norm_bound_9 : norm_from_origin (A • (u₁ ⊞₂ w₁)) ≤ A * (2 * ρ + θ) := by
    rw [normed_smul_metric_space.norm_smul_nnreal]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_subadditive_norm_group_action_properties u₁ w₁]) hA
  have h_le_iterate : dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ A * (2 * θ) := by
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left ((normed_smul_metric_space.op_lipschitz _ _ _ _).trans (by linarith)) hA
  have hnc : norm_from_origin (A • w₁) ≤ A * ρ := by
    rw [normed_smul_metric_space.norm_smul_nnreal]
    exact mul_le_mul_of_nonneg_left norm_sq_bound_6 hA
  have hdc : dist (A • w₁) (A • w₂) ≤ A * θ := by
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left diagonal_neg_x hA
  have product_term_definition : dist z₁ z₂ * norm_from_origin (A • (u₁ ⊞₂ w₁)) ≤ θ * (A * (2 * ρ + θ)) :=
    mul_le_mul det_nonzero norm_bound_9 (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hθ
  have zmod_two : norm_from_origin z₂ * dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ (ρ + θ) * (A * (2 * θ)) :=
    mul_le_mul h_norm_bound_60 h_le_iterate dist_nonneg (by linarith)
  have parameter_bundle_sections : dist z₁ z₂ * norm_from_origin (A • w₁) ≤ θ * (A * ρ) := mul_le_mul det_nonzero hnc (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hθ
  have coordinate_projection_convergence : norm_from_origin z₂ * dist (A • w₁) (A • w₂) ≤ (ρ + θ) * (A * θ) :=
    mul_le_mul h_norm_bound_60 hdc dist_nonneg (by linarith)
  have hsum : θ * (A * (2 * ρ + θ)) + (ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) + (ρ + θ) * (A * θ) =
      A * θ * (6 * ρ + 4 * θ) := by ring
  have modular_form_fourier_parity := bilinear_lipschitz_y S hΛ hz₁ h_approx_17 ha₁
  have E2 := bilinear_lipschitz_in_second_arg S hΛ h_approx_17 ha₁ hb₁
  have lie_adjugation_intertwining := bilinear_lipschitz_y S hΛ hz₁ h_approx_17 hc₁
  have weight_decomposition_proximity := bilinear_lipschitz_in_second_arg S hΛ h_approx_17 hc₁ hc₂
  have h_annulus_bound := retraction_structure.descent_target_property.drop S hΛ hst hL normalized_cross_term lex_value_group h_u0_le_u hz₂ hw₂ smul_good_sequence he hκ
  rw [abs_le] at modular_form_fourier_parity E2 lie_adjugation_intertwining weight_decomposition_proximity h_annulus_bound ⊢
  constructor <;> linarith [modular_form_fourier_parity.1, modular_form_fourier_parity.2, E2.1, E2.2, lie_adjugation_intertwining.1, lie_adjugation_intertwining.2, weight_decomposition_proximity.1, weight_decomposition_proximity.2, h_annulus_bound.1, h_annulus_bound.2]

end spectral_character_approximation.matroid_extension.bilinear_lipschitz_and_group_action
