module
public import Proofs.weighted_sum_construction
public import Proofs.recursive_inequality_bounds
public import Proofs.bilinear_form_lower_bound_3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem add (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      ∀ {m : ℕ} (C : product_finite_type → Fin m), uniform_random_variable (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)) →
      measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.base_point (weighted_sum_from_structure F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point (weighted_sum_from_structure F ⊞₂ shifted_weighted_sum_with_extra F C)) := by
  intro k
  obtain ⟨ceiling_quotient_formula, c1, h1⟩ := filtration_vanishing_and_bilinear_bound.main_lower_bound_on_bilinear_form hH (k + 1)
  obtain ⟨degree_formula_local_embedding_approximation, c2, h2⟩ := filtration_vanishing_and_bilinear_bound.bilinear_form_lower_bound_filtration_vanishing_and_bilinear_bound hH (k + 1)
  refine ⟨max ceiling_quotient_formula degree_formula_local_embedding_approximation, max c1 c2, ?_⟩
  intro E hE F hF m C hC hCf strong_kernel_prop
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_closeness_mono : ∀ {m r : ℕ} {a : bounded_measurable_function L} {δ δ' : ℝ}, δ ≤ δ' → E.closeness_condition m r δ a → E.closeness_condition m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication
    exact (h q q' X X' e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication).trans hδ
  have projection_preserves_inverse : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (h_closeness_mono (projection_preserves_inverse (le_max_left _ _)) hF) C hC hCf strong_kernel_prop
  have e2 := h2 E (hE.mono (le_max_right _ _)) F (h_closeness_mono (projection_preserves_inverse (le_max_right _ _)) hF) C hC hCf strong_kernel_prop
  have hk : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.beta_pos_x
    have e : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have h_coeff_eq_5 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 2 * (E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹))
        = 2 * E.Z⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums

end
