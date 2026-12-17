module

public import Proofs.product_equivariance_map
import Proofs.uniform_random_var_equiv
import Proofs.independent_family_props
import Proofs.renaming_agreement_properties
import Proofs.projection_norm_lipschitz
import Proofs.joint_measure_shifts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace approximation_data_field_sieve_construction

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

open Classical in
def conditional_operator (y : approximation_data_field_sieve_construction w (Γ × Δ)) (X : product_finite_type → Δ) : w.A.M.F :=
  if h : ∃ C : product_finite_type → Γ, uniform_random_variable (shifted_pair C X) then preserves_truncation X (y.Y (shifted_pair h.choose X)) else 0

theorem proj_y_action_decomp (y : approximation_data_field_sieve_construction w (Γ × Δ)) (C : product_finite_type → Γ) (X : product_finite_type → Δ) (h : uniform_random_variable (shifted_pair C X)) :
    conditional_operator y X = preserves_truncation X (y.Y (shifted_pair C X)) := by
  have hex : ∃ C : product_finite_type → Γ, uniform_random_variable (shifted_pair C X) := ⟨C, h⟩
  rw [conditional_operator, dif_pos hex]
  obtain ⟨g, g_plus_two_le_error, h_g_le_x⟩ := uniform_random_variable.conj_pair_local hex.choose_spec h
  have hfix : stabilizer_of_coloring X (preserves_truncation X (y.Y (shifted_pair hex.choose X))) := field_lifting_and_implicit_function.holds_for_shifted X _
  have hp : loc_action g (shifted_pair hex.choose X) = shifted_pair (loc_action g hex.choose) (loc_action g X) := rfl
  calc preserves_truncation X (y.Y (shifted_pair hex.choose X))
      = g • preserves_truncation X (y.Y (shifted_pair hex.choose X)) := (hfix g h_g_le_x).symm
    _ = preserves_truncation (loc_action g X) (g • y.Y (shifted_pair hex.choose X)) := barycenter_equivariance_probabilistic_independence_bounds_3 g X _
    _ = preserves_truncation X (y.Y (shifted_pair C X)) := by rw [y.eqv g _ hex.choose_spec, hp, g_plus_two_le_error, h_g_le_x]

theorem proj_y_is_equivalence (y : approximation_data_field_sieve_construction w (Γ × Δ)) : Eqv (conditional_operator y) := by
  intro g X hX
  by_cases hex : ∃ C : product_finite_type → Γ, uniform_random_variable (shifted_pair C X)
  · obtain ⟨C, hC⟩ := hex
    have hp : loc_action g (shifted_pair C X) = shifted_pair (loc_action g C) (loc_action g X) := rfl
    have hC' : uniform_random_variable (shifted_pair (loc_action g C) (loc_action g X)) := by rw [← hp]; exact hC.loc_action g
    rw [proj_y_action_decomp y C X hC, proj_y_action_decomp y _ _ hC', barycenter_equivariance_probabilistic_independence_bounds_3, y.eqv g _ hC, hp]
  · have hex' : ¬ ∃ C : product_finite_type → Γ, uniform_random_variable (shifted_pair C (loc_action g X)) := by
      rintro ⟨C', hC'⟩
      apply hex
      refine ⟨loc_action g⁻¹ C', ?_⟩
      have hu := hC'.loc_action g⁻¹
      have hp : loc_action g⁻¹ (shifted_pair C' (loc_action g X)) = shifted_pair (loc_action g⁻¹ C') (loc_action g⁻¹ (loc_action g X)) := rfl
      rwa [hp, kernel_distance_bounds.group_action_cancel] at hu
    rw [conditional_operator, dif_neg hex, conditional_operator, dif_neg hex', smul_zero_eq_zero_indexed_family_kernel_3]

theorem proj_y_mean_zero (y : approximation_data_field_sieve_construction w (Γ × Δ)) (X : product_finite_type → Δ) (hX : uniform_random_variable X) : (conditional_operator y X).step_mean = 0 := by
  by_cases hex : ∃ C : product_finite_type → Γ, uniform_random_variable (shifted_pair C X)
  · obtain ⟨C, hC⟩ := hex
    rw [proj_y_action_decomp y C X hC]
    exact field_lifting_and_implicit_function.zero_component_preserved X (y.mean _ hC)
  · rw [conditional_operator, dif_neg hex]
    exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero

theorem proj_y_fix_property (y : approximation_data_field_sieve_construction w (Γ × Δ)) (X : product_finite_type → Δ) (hX : uniform_random_variable X) : stabilizer_of_coloring X (conditional_operator y X) := by
  by_cases hex : ∃ C : product_finite_type → Γ, uniform_random_variable (shifted_pair C X)
  · obtain ⟨C, hC⟩ := hex
    rw [proj_y_action_decomp y C X hC]
    exact field_lifting_and_implicit_function.holds_for_shifted X _
  · rw [conditional_operator, dif_neg hex]
    intro g _
    exact smul_zero_eq_zero_indexed_family_kernel_3 g

def proj (y : approximation_data_field_sieve_construction w (Γ × Δ)) : approximation_data_field_sieve_construction w Δ where
  Y := conditional_operator y
  eqv := proj_y_is_equivalence y
  mean := proj_y_mean_zero y
  fix := proj_y_fix_property y

theorem proj_y_action_decomp_via_proj (y : approximation_data_field_sieve_construction w (Γ × Δ)) (C : product_finite_type → Γ) (X : product_finite_type → Δ) (h : uniform_random_variable (shifted_pair C X)) :
    (proj y).Y X = preserves_truncation X (y.Y (shifted_pair C X)) :=
  proj_y_action_decomp y C X h

end approximation_data_field_sieve_construction

end spectral_character_approximation
