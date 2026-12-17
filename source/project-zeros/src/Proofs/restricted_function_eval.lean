module

public import Proofs.weighted_sum_distributivity
public import Proofs.construction_order_bounds
public import Proofs.spectral_approximation_bounds
public import Proofs.modulus_family_selector
public import Proofs.embedding_indicator_decomp
public import Proofs.norm_subadditivity_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace construction_parameters_structure

variable {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure)

open Classical in
def restricted_function : quotient_valid_sections L := fun τ' j => if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def decompose_F : quotient_valid_sections L := single_embedding_indicator F.τ F.i F.f + single_embedding_indicator F.V.1 F.V.2 F.r

theorem s_eq_times_q0 : F.s = E.mk_word F.decompose_F := rfl

def select_dimension (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance select_dimension_ne_zero (i : Option (Fin F.M)) : NeZero (F.select_dimension i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def select_vector : ∀ i : Option (Fin F.M), product_finite_type → vec_mod_q E.w.D (F.select_dimension i)
  | none => F.X
  | some k => F.is_bounded_element_bounded_integer_matrix_constructions k

end construction_parameters_structure

theorem existence_of_constants : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (∀ a ∈ [F.y, F.s, F.sigma_r_V, F.constant_sigma_r, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.parameter_size_constraints_complexity_degree_bounds F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.good_norm_condition F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top :=
  approximation_bounds_existence.approximation_parameter_bounds.main_approximation_existence_approximation_parameter_bounds

theorem scaling_preservation_diophantine_approximation_main_10 {E : main_structure_spectral_character_approximation L} {m : ℕ} {a : bounded_measurable_function L} (h : bounded_measurable_function.is_pull_family E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    bounded_measurable_function.is_pull_family E.g m (t • a) :=
  approximation_bounds_existence.approximation_parameter_bounds.approximation_scaling h ht

theorem vector_properties {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) :
    uniform_random_variable F.X ∧ E.family_independence F.is_bounded_element_bounded_integer_matrix_constructions ∧ (∀ k, uniform_random_variable (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions k))) ∧ E.family_independence F.select_vector :=
  approximation_bounds_existence.modulus_family_selector.family_selector_properties F

theorem function_inequalities {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.sigma_r_V τ j μ ≤ F.s τ j μ) ∧ F.constant_sigma_r = F.sigma_r_V + F.c :=
  approximation_bounds_existence.counting_function_order_bounds.order F

theorem existence_of_bounds_diophantine_approximation_main_10 : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (∀ τ j μ, F.c τ j μ ≤ E.mk_word F.restricted_function τ j μ) ∧ E.distinct_indexed_pairs F.decompose_F F.restricted_function ∧
      (∀ V, E.fiber_sum F.decompose_F V ≤ 2 * F.r) ∧ (∀ V, E.fiber_sum F.restricted_function V ≤ 2 * F.r) ∧
      ((E.total_index_sum F.decompose_F + E.total_index_sum F.restricted_function : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, F.decompose_F τ j ≤ F.m) ∧
      ∀ τ j, F.restricted_function τ j ≤ F.m :=
  approximation_bounds_existence.embedding_indicator_decomposition.main_combined_bounds_embedding_indicator_decomposition

theorem invariant_equality : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, ∀ j, norm_from_origin (F.indexed_c j) = F.count_ones :=
  approximation_bounds_existence.modulus_family_selector.existence_uniform_bound_constant

theorem weight_bound_existence : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.stewart_theorem_identity (F.idempotent_decomposition_properties w) ∧ (F.idempotent_decomposition_properties w).step_mean = 0 ∧ norm_from_origin (F.idempotent_decomposition_properties w) ≤ E.Z ^ (κ + 1) :=
  approximation_bounds_existence.norm_subadditivity_existence.mk_renaming_perm

theorem inverse_power_approximation_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    E.closeness_condition F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.closeness_condition F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y :=
  approximation_bounds_existence.embedding_indicator_decomposition.for_large_Z_power hH

end spectral_character_approximation.main_structure_spectral_character_approximation

end
