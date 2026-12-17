module

public import Proofs.disjoint_galois_approximation
public import Proofs.radon_nikodym_approximation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def bounded_admissible_set (h : Ext L) (r' : ℝ) : Set h.W.M.F :=
  {z | is_zero_element z ∧ is_regular_point z ∧ norm_from_origin z ≤ r' ∧ ∃ I : Finset pair_index_type_entropy_decomposition_determinant, support_function_maximizer_membership I ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z}

structure mirror_pair_structure (h : masking_structure L) (p : place_type_measure_minkowski_constructions L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (ρ o : ℝ) where
  mirror_pair_fn : ι → h.W.M.F × h.W.M.F
  I₀ : Finset pair_index_type_entropy_decomposition_determinant
  line_condition : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ (mirror_pair_fn i).1 ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ (mirror_pair_fn i).2
  θ : ℝ
  h_theta_pos : 0 < θ
  Z_satisfies_relation : ∀ i, o + dist (mirror_pair_fn i).1 (ℓ i).1 ≤ θ ∧ o + dist (mirror_pair_fn i).2 (ℓ i).2 ≤ θ
  norm_le : ∀ i, norm_from_origin (mirror_pair_fn i).1 ≤ ρ ∧ norm_from_origin (mirror_pair_fn i).2 ≤ ρ
  s : galois_descent_data_galois_descent_heights h p
  Y : Finset h.W.M.F
  well_typed_assignment : Finset (h.W.M.F × h.W.M.F)
  mem : ∀ i, (construct_from_ext h.toExt).φ (mirror_pair_fn i).1 ∈ Y ∧ A • (construct_from_ext h.toExt).φ (mirror_pair_fn i).2 ∈ Y ∧
    ((construct_from_ext h.toExt).φ (mirror_pair_fn i).1, A • (construct_from_ext h.toExt).φ (mirror_pair_fn i).2) ∈ well_typed_assignment ∧
    ((construct_from_ext h.toExt).φ (mirror_pair_fn i).1, 0) ∈ well_typed_assignment
  e : ℝ
  ε : ℝ
  κ : ℝ
  r : ℝ
  r' : ℝ
  t : ℝ≥0
  tree_weight_function : good_pair_set_condition Y well_typed_assignment r
  adm : approximation_set_condition Y r' κ (bounded_admissible_set h.toExt r')
  u_range_countable : (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).descent_target_property (bounded_admissible_set h.toExt r') Y well_typed_assignment e ε s.def_height_bounds_and_constructions_3
  kappa_nonneg : 0 ≤ κ
  linear_log_cubic_bound : e + 2 * κ ≤ 1
  good_regime_t_positive : 0 < t
  neighborhood_ordering_transitivity : t * (ρ + θ) ≤ r'
  bound_A_jR_ge_R : 1 ≤ A
  ack_bound_by_iterate_bounded_complex_field_properties : A * (ρ + θ) ≤ r'
  one_le : 1 ≤ r'

end spectral_character_approximation.matroid_extension
