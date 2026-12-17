module
public import Proofs.box_lift_integral_sums
public import Proofs.finset_sum_pair_ops
public import Proofs.admissible_density_projection
public import Proofs.ball_truncation_lattice
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.kernel_equivariance_local
public import Proofs.entropy_dependence_restriction
public import Proofs.coordinate_dependence_reindex
public import Proofs.independent_rename_partition
public import Proofs.matroid_entropy_localization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem cocycle_coboundary_vanishes (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (B : partition_block) :
    w.A.field_map P (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) ⊞₂ w.A.field_map P (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) = 0 := by
  have one_point_weighted_sum_probabilistic_independence_bounds : B.Is (Quotient.mk'' : product_finite_type → Quotient B.block_to_move) := Setoid.ker_mk_eq B.block_to_move
  have htop : w.A.field_map P (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) = B.top (w.A.res P) := by
    rw [one_point_weighted_sum_probabilistic_independence_bounds.top, projection_commutes_with_local_section P one_point_weighted_sum_probabilistic_independence_bounds.depends_on, ← one_point_weighted_sum_probabilistic_independence_bounds.top]
  have hneg : w.A.field_map P (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) = B.tag_negate (w.A.res P) := by
    unfold partition_block.tag_negate indexed_module_construction
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, matroid_structure_entropy_decomposition_determinant_3.res_map_compatibility _ _ (top_level_finset_satisfies_property _)]
  rw [htop, hneg, op_commutativity]
  exact modular_pair_constructions.add_top_eq_zero (W := w.A.res P) B

theorem evaluation_norm_boundary_invariance (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (B : partition_block) : norm_from_origin (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) = norm_from_origin (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) := by
  have hnt : B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.top w.A.toadmissible_structure_entropy_decomposition_determinant = 0 := modular_pair_constructions.add_top_eq_zero (W := w.A.toadmissible_structure_entropy_decomposition_determinant) B
  have hsq : norm_from_origin (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 + norm_from_origin (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 +
      2 * inner_product_form (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) = 0 := by
    rw [← norm_sq_expansion, hnt, norm_zero_normed_cone_structure_3]
    ring
  have hip := inner_le_norm_mul_norm_normed_cone_structure_3 (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (B.top w.A.toadmissible_structure_entropy_decomposition_determinant)
  have independent_on_Z : -(norm_from_origin (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) * norm_from_origin (B.top w.A.toadmissible_structure_entropy_decomposition_determinant)) ≤
      inner_product_form (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    linarith [neg_abs_le (inner_product_form (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (B.top w.A.toadmissible_structure_entropy_decomposition_determinant))]
  have h1 : (norm_from_origin (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) - norm_from_origin (B.top w.A.toadmissible_structure_entropy_decomposition_determinant)) ^ 2 ≤ 0 := by nlinarith
  have h2 : norm_from_origin (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) - norm_from_origin (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

theorem fourier_coefficient_log_cardinality_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (B : partition_block) (Z : product_finite_type → Γ)
    (hB : B.Is Z) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (f : Γ → Δ) :
    norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (Z o))) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  have hloc : Loc Z := hB.depends_on
  have hl : Loc (fun o => f (Z o)) := hloc.comp f
  calc norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (Z o))) ^ 2 = H (fun o => f (Z o)) := norm_sq_W_eq_H hl
    _ ≤ H Z := entropy_deterministic_map hloc (independent_family_measure.loc_composed_measurable Z f)
    _ = Real.log (Fintype.card Γ) := one_point_weighted_sum_probabilistic_independence_bounds.H

end spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6
