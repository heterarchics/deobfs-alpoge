module
public import Proofs.step_sum_formula
public import Proofs.matrix_map_height_identities
public import Proofs.vandermonde_perm_height
public import Proofs.nonneg_constant_existence
public import Proofs.field_extension_coefficients
public import Proofs.step_projection_volume

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace energy_bounds_and_matrix_moves
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem energy_bound_with_logarithmic_correction : ∃ c : ℝ, ∀ {k : ℕ} (E : h.matrix_family_structure k), E.bounded_prime_predicate (0, 1) →
    h.conductor_sum (E.box_sum_over_finite_set (0, 1)) ≤ ∑ v, h.conductor_sum (E.z v) + c * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * (E.is_real_vector + 1)) := by
  obtain ⟨c₁, hc₁, reduce_polynomial_identity_to_S⟩ := vandermonde_permutation_height_bounds.height_increment_bound h
  obtain ⟨c₂, hc₂, htop⟩ := nonneg_constant_height_bound.existence_of_nonneg_constant h
  refine ⟨c₂ + 8 * c₁, fun {k} E h₀ => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.is_real_vector + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have r_nonneg : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have hA : 2 * ((E.is_real_vector : ℝ) + 1) ≤ 2 * E.H * (E.is_real_vector + 1) := by nlinarith
  have hB : (0 : ℝ) ≤ 2 * ((E.is_real_vector : ℝ) + 1) := by positivity
  have hsq := pow_le_pow_left₀ hB hA 2
  have hsum : h.conductor_sum (E.box_sum_over_finite_set (0, 1)) =
      ∑ j ∈ Finset.range (2 * E.is_real_vector), -h.normalized_degree ((E.atom_collection (j + 1)).map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) (j + 1))) := by
    have h1 := field_error_bound_existence.step_sum_formula h E h₀.1
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure h₀] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matrix_submodule_construction.step_as_level_map E.tomatrix_step_function_data_structure h₀ j]
  have h0 : h.normalized_degree (E.atom_collection 0) = 0 := by
    have : E.atom_collection 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
    exact Ext.height_top_submodule_zero h.toExt
  have log_height_bound_2 : ∀ j ∈ Finset.range (2 * E.is_real_vector),
      -h.normalized_degree ((E.atom_collection (j + 1)).map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) (j + 1))) ≤
        (h.normalized_degree (E.atom_collection j) - h.normalized_degree (E.atom_collection (j + 1))) + c₁ * (2 * (E.is_real_vector : ℝ)) * (2 * X) := by
    intro j hj
    have hj' : j + 1 ≤ 2 * E.is_real_vector := Finset.mem_range.1 hj
    have h_j_lt_bound : (j : ℝ) + 1 ≤ 2 * (E.is_real_vector : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hpos : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have nonvanishing_log_representation : Real.log (2 * ((j : ℝ) + 1)) ≤ 2 * X := by
      calc Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log ((2 * E.H * (E.is_real_vector + 1)) ^ 2) :=
            Real.log_le_log hpos (by nlinarith)
        _ = 2 * X := by rw [Real.log_pow, hX]; push_cast; ring
    have h_last_bound_4 : 0 ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hm : c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1)) ≤ c₁ * (2 * (E.is_real_vector : ℝ)) * (2 * X) := by
      have hmm := mul_le_mul h_j_lt_bound nonvanishing_log_representation h_last_bound_4 (by positivity)
      calc c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))
          = c₁ * (((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))) := by ring
        _ ≤ c₁ * ((2 * (E.is_real_vector : ℝ)) * (2 * X)) := mul_le_mul_of_nonneg_left hmm hc₁
        _ = c₁ * (2 * (E.is_real_vector : ℝ)) * (2 * X) := by ring
    have hs := reduce_polynomial_identity_to_S E h₀ j
    linarith
  have h_telescope_result : ∑ j ∈ Finset.range (2 * E.is_real_vector), (h.normalized_degree (E.atom_collection j) - h.normalized_degree (E.atom_collection (j + 1))) =
      h.normalized_degree (E.atom_collection 0) - h.normalized_degree (E.atom_collection (2 * E.is_real_vector)) :=
    Finset.sum_range_sub' (fun j => h.normalized_degree (E.atom_collection j)) _
  have hle := Finset.sum_le_sum log_height_bound_2
  rw [Finset.sum_add_distrib, h_telescope_result, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0] at hle
  have hcast : ((2 * E.is_real_vector : ℕ) : ℝ) = 2 * (E.is_real_vector : ℝ) := by push_cast; ring
  rw [hcast] at hle
  have ht := htop E
  have e1 : 2 * (E.is_real_vector : ℝ) * (c₁ * (2 * (E.is_real_vector : ℝ)) * (2 * X)) = 8 * c₁ * ((E.is_real_vector : ℝ) ^ 2 * X) := by ring
  have e2 : (c₂ + 8 * c₁) * (E.is_real_vector : ℝ) ^ 2 * X = c₂ * ((E.is_real_vector : ℝ) ^ 2 * X) + 8 * c₁ * ((E.is_real_vector : ℝ) ^ 2 * X) := by
    ring
  have g_inverse_lipschitz : c₂ * (E.is_real_vector : ℝ) ^ 2 * X = c₂ * ((E.is_real_vector : ℝ) ^ 2 * X) := by ring
  rw [hsum, e2]
  rw [e1] at hle
  rw [g_inverse_lipschitz] at ht
  linarith

end energy_bounds_and_matrix_moves
end additive_combinatorics_sieve.Field
