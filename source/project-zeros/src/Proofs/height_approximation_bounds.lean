module

public import Proofs.energy_increment_bound_2
public import Proofs.sigma_height_lower_bound
import Proofs.equidistribution_independence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pair_projection_from_triple {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {a : product_finite_type → Γ} {b : product_finite_type → Δ}
    {c : product_finite_type → Θ} (h : uniform_random_variable fun ω => (a ω, b ω, c ω)) : uniform_random_variable (shifted_pair b a) := by
  let e : Γ × Δ × Θ ≃ (Δ × Γ) × Θ :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun q => (q.1.2, q.1.1, q.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : uniform_random_variable (shifted_pair (shifted_pair b a) c) := modular_pair_constructions.bijective_map_preserves_independent h e.bijective
  exact uniform_random_variable.fst_2 h2

theorem eval_monotone_step_function_integral {E : main_structure_spectral_character_approximation L} {m r : ℕ} {δ δ' : ℝ} {a : bounded_measurable_function L} (h : E.closeness_condition m r δ a) (hδ : δ ≤ δ') :
    E.closeness_condition m r δ' a := by
  intro q q' _ _ X X' hs hs' hX hX' hp
  exact (h q q' X X' hs hs' hX hX' hp).trans hδ

theorem height_bound_with_sigma_term (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (E.S.base_point F.sigma_plus_vertex) - F.σ 0 * H F.X.V - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.top_element_construction_elements_and_measures (E.S.base_point F.sigma_plus_vertex) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := energy_increment_sigma_height_bounds.sup_2 hH k
  obtain ⟨k₂, c₂, h₂⟩ := energy_increment_sigma_height_bounds.sigma_height_lower_bound_uniform hH k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE F hR => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_div : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds
  have hR₁ : E.closeness_condition F.m F.r (E.Z ^ k₁)⁻¹ (E.weighted_step_function F.v) :=
    eval_monotone_step_function_integral hR (inv_anti₀ (pow_pos h_div _) (pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds (le_max_left _ _)))
  have hR₂ : E.closeness_condition F.m F.r (E.Z ^ k₂)⁻¹ (E.weighted_step_function F.v) :=
    eval_monotone_step_function_integral hR (inv_anti₀ (pow_pos h_div _) (pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds (le_max_right _ _)))
  have hU : uniform_random_variable (shifted_pair F.X.V F.X.select_vector) := pair_projection_from_triple F.X.unit_interval_measure
  obtain ⟨u', hp, h_le_two_s_minus_t, hfix, h_weyl_norm⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) hU 1
  rw [one_smul] at h_le_two_s_minus_t hfix h_weyl_norm
  have a := h₁ E (hE.mono (le_max_left _ _)) F hR₁ u' hp h_le_two_s_minus_t hfix h_weyl_norm
  have b := h₂ E (hE.mono (le_max_right _ _)) F hR₂ u' hp h_le_two_s_minus_t hfix h_weyl_norm
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds

end
