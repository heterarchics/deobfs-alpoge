module

public import Proofs.zmod_tuple_bijections
public import Proofs.free_lattice_independence
public import Proofs.tower_projection_smul
public import Proofs.filter_operator_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem le_le_transitivity_bound {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (u v : approximation_data_field_sieve_construction w Γ)
    (v₁ : approximation_data_field_sieve_construction w Δ) (K : ℝ≥0) {δ₁ δ₂ δ₃ h_complexity_nn : ℝ} (h₁ : Le act u (approximation_data_field_sieve_construction.scaled_cycle K) δ₁)
    (h₂ : Le act v v₁ δ₂) (h₃ : matrix_word_data.y_common_value (matrix_word_data.scale_tower 1 v) ≤ δ₃)
    (h₄ : ∀ X : product_finite_type → Γ, uniform_random_variable X → inner_product_form (u.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) - h_complexity_nn ≤ inner_product_form (u.Y X) (v.Y X)) :
    Le act u (approximation_data_field_sieve_construction.smul K v₁)
      (δ₁ + K * δ₂ + 2 * √(2 * K * h_complexity_nn + 2 * K * δ₃ * matrix_word_data.y_common_value u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  have hA := matrix_word_data.le_additivity (matrix_word_data.smul_le_mono h₂ K) h₁
  have hC := matrix_word_data.le_truncation hA K
  have hR := matrix_word_data.le_approximate_triangle_y hC (filter_operator_projection.smul_add_triangle_inequality v₁ K)
  have hL := matrix_word_data.le_approximate_triangle hR (filter_operator_projection.filter_operator_approximation_bound u v K h₃ h₄)
  exact matrix_word_data.le_monotone_in_delta hL (le_of_eq (by ring))

end spectral_character_approximation.Filter
