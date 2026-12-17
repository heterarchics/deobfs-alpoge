module
public import Proofs.field_element_sum
public import Proofs.field_isometry_condition
public import Proofs.galois_ideal_height_bound
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.entropy_step_convolution

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def scaled_valuation_def (ν : h.geometric_data) (t : place_type_measure_minkowski_constructions L → h.W.M.F) (γ : equiv_relabeling_as_monodromy_matrix) : h.geometric_data where
  supp := ν.supp
  n p := (h.pair_equiv_fin_mul p).base_point (γ • t p)
  lub_value p := ((h.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound (γ • t p) (γ • t p)).2.1

theorem bilinear_form_scalar_invariance (p : place_type_measure_minkowski_constructions L) (γ : equiv_relabeling_as_monodromy_matrix) (u t : h.W.M.F) :
    (h.pair_equiv_fin_mul p).b (γ • u) ((h.pair_equiv_fin_mul p).base_point (γ • t)) = (h.pair_equiv_fin_mul p).b u ((h.pair_equiv_fin_mul p).base_point t) := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, h.equivariant_linear_map p γ t, h.S_b_invariant p γ u]

theorem scaled_valuation_eval_eq (ν : h.geometric_data) (t : place_type_measure_minkowski_constructions L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.pair_equiv_fin_mul p).base_point (t p))
    (γ : equiv_relabeling_as_monodromy_matrix) {y : h.W.M.F} (hy : h.finite_step_range_condition y) : h.corrected_integral_def (scaled_valuation_def h ν t γ) (γ • y) = h.corrected_integral_def ν y := by
  have hH : h.rat_integral_def (γ • y) = h.rat_integral_def y := by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    exact h.functional_invariant_under_W γ hy
  have hs : ∑ p ∈ (scaled_valuation_def h ν t γ).supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b (γ • y) ((scaled_valuation_def h ν t γ).n p) =
      ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [show (scaled_valuation_def h ν t γ).n p = (h.pair_equiv_fin_mul p).base_point (γ • t p) from rfl, ht p hp, bilinear_form_scalar_invariance h p γ y (t p)]
  rw [masking_structure.corrected_integral_def, masking_structure.corrected_integral_def, hH, hs]

theorem scaled_valuation_norm_eq (ν : h.geometric_data) (t : place_type_measure_minkowski_constructions L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.pair_equiv_fin_mul p).base_point (t p))
    (γ : equiv_relabeling_as_monodromy_matrix) : h.weighted_log_distance (scaled_valuation_def h ν t γ) = h.weighted_log_distance ν := by
  rw [masking_structure.weighted_log_distance, masking_structure.weighted_log_distance]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : dist ((h.universal_parametrization_main p).map_X_group_action_on_points γ ((h.pair_equiv_fin_mul p).base_point (t p))) filtration_data_field_galois_approximation.o = dist ((h.pair_equiv_fin_mul p).base_point (t p)) filtration_data_field_galois_approximation.o := by
    conv_lhs => rw [← (h.universal_parametrization_main p).action_fixes_base_point_group_action_on_points γ]
    exact ((h.universal_parametrization_main p).action_is_isometry_group_action_on_points γ).dist_eq _ _
  rw [show (scaled_valuation_def h ν t γ).n p = (h.pair_equiv_fin_mul p).base_point (γ • t p) from rfl, ht p hp, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def,
    h.equivariant_linear_map p γ (t p)]
  exact congrArg (fun r => h.normalized_log_norm_field_ext_galois_submodule p * r) e

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
