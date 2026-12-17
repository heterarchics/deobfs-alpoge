module

public import Proofs.filtration_measure_construction
public import Proofs.crt_entropy_approximation
public import Proofs.add_bound_growth
public import Proofs.box_product_decomposition
public import Proofs.asymptotic_bound_exists
public import Proofs.poincare_encoding_injective

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_bounding_exponent (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point F.sigma_weighted_sum) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point F.sigma_plus_vertex) := by
  intro k
  obtain ⟨ceiling_quotient_formula, c1, h1⟩ := asymptotic_growth_and_weighted_sums.entropy_growth_bound hH (k + 2)
  obtain ⟨degree_formula_local_embedding_approximation, c2, h2⟩ := asymptotic_growth_and_weighted_sums.add hH (k + 2)
  obtain ⟨unit_shift_lemma, matrix_divisibility_implies_subspace_preservation, h3⟩ := asymptotic_growth_and_weighted_sums.upper_set hH (k + 2)
  refine ⟨max ceiling_quotient_formula (max degree_formula_local_embedding_approximation unit_shift_lemma), max c1 (max c2 matrix_divisibility_implies_subspace_preservation), ?_⟩
  intro E hE F hF
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_closeness_mono : ∀ {m r : ℕ} {a : bounded_measurable_function L} {δ δ' : ℝ}, δ ≤ δ' → E.closeness_condition m r δ a → E.closeness_condition m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication
    exact (h q q' X X' e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication).trans hδ
  have projection_preserves_inverse : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  obtain ⟨m, C, hC, hCf, strong_kernel_prop⟩ := modular_action_structure.modular_frame_parameters.poincare_encoding_2.exists_injective_lifting F.X
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (h_closeness_mono (projection_preserves_inverse (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (h_closeness_mono (projection_preserves_inverse (le_max_of_le_right (le_max_left _ _))) hF) C hC hCf strong_kernel_prop
  have eval_rename_sum_inr_eq_aeval_map := h3 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (h_closeness_mono (projection_preserves_inverse (le_max_of_le_right (le_max_right _ _))) hF)
  rw [asymptotic_growth_and_weighted_sums.box_product_decomposition F C hC hCf strong_kernel_prop] at e2
  have hk : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.beta_pos_x
    have e : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    have h_coeff_eq_5 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 3 * (E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹))
        = 3 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
