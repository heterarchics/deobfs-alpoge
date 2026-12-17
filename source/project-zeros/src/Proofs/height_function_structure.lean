module

public import Proofs.galois_ideal_height_bound
public import Proofs.rat_approximation_structure
public import Proofs.dense_module_construction
public import Proofs.group_action_on_subspaces
public import Proofs.cone_isometry_preservation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ext_group_action_structure (h : Ext L) where
  φ : h.W.M.F → h.W.M.F
  spec : ∀ I : Finset pair_index_type_entropy_decomposition_determinant, ∃ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, ∀ y : h.W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y → φ y = g • y

structure dense_embedding_data (h : masking_structure L) (c : ext_group_action_structure h.toExt) (p : place_type_measure_minkowski_constructions L) where
  block_diagonal_matrix_house_bound_infrastructure : field_bridge_data L (𝓞 L) h.W.M p.1.P p.1.ker_2
  R : finite_strict_complete_distance.{0} (algebraic_closure_zmod p.1.P)
  res : reduction_data_field_valuation_galois block_diagonal_matrix_house_bound_infrastructure p.1.ι R
  universal_parametrization_main : block_diagonal_matrix_house_bound_infrastructure.T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
  action_commutes_with_submodule_map : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    universal_parametrization_main.app g (block_diagonal_matrix_house_bound_infrastructure.stab_preserved_under S) = block_diagonal_matrix_house_bound_infrastructure.stab_preserved_under ((h.W.act.hom g).app κ S)
  equivariant_iso_map_commute : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ block_diagonal_matrix_house_bound_infrastructure.T.C κ, universal_parametrization_main.app g (block_diagonal_matrix_house_bound_infrastructure.entropy_dual_of t S) = block_diagonal_matrix_house_bound_infrastructure.entropy_dual_of t (universal_parametrization_main.app g S)
  extend_y_to_sum_type : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) R
  commutes_with_action_lattice_configuration_box_element : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    res.red ((h.W.act.hom g).app κ S) = (extend_y_to_sum_type.hom g).app κ (res.red S)
  line : ∀ x x' : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → x'.is_admissible_path_admissible_path_inner_product → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.W.F x) (h.W.F x') →
    ∀ n : block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.lub_value n = 0 →
      block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.b (h.W.F x) n + block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.b (h.W.F x') n ≤ 0
  len : ℝ
  approximation_bound_nonneg : 0 ≤ len
  off : h.W.M.F → ℝ
  offset_invariant_under_scalar_action : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F), off (g • y) = off y
  offset_lipschitz_on_vanishing_subspace : ∀ y y' : h.W.M.F, y.step_mean = 0 → y'.step_mean = 0 → |off y - off y'| ≤ dist y y' * len
  offset_at_zero : off 0 = 0
  offset_lower_bound : ∀ y : h.W.M.F, y.step_mean = 0 → -(norm_from_origin (proj_onto_set y) * len) ≤ off y
  offset_factors_through_projection : ∀ y : h.W.M.F, off y = off y.is_rat_of
  link : ∀ n' : block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.lub_value n' = 0 →
    ∃ n : (h.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, (h.pair_equiv_fin_mul p).lub_value n = 0 ∧
      ∀ y : h.W.M.F, (h.pair_equiv_fin_mul p).b (c.φ y) n = off y + block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.b y n'

namespace dense_embedding_data
variable {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data h c p)

abbrev pair_equiv_fin_mul : theory_with_continuous_lub (h.W.M.Sub Unit) := S.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul

abbrev X : Type := S.block_diagonal_matrix_house_bound_infrastructure.T.X

abbrev lub_value (n : S.X) : ℝ := S.pair_equiv_fin_mul.lub_value n

abbrev b (y : h.W.M.F) (n : S.X) : ℝ := S.pair_equiv_fin_mul.b y n

abbrev base_point (y : h.W.M.F) : S.X := S.pair_equiv_fin_mul.base_point y

abbrev residual_map (y : h.W.M.F) : S.R.F := S.res.field_map y

abbrev field_access {Γ : Type} (Z : product_finite_type → Γ) : S.R.F := S.residual_map (kernel_quotient_path_construction h.W Z)

instance mul_action_on_residual : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) S.R.F := S.extend_y_to_sum_type.mulAction_on_nonzero_eigenspace_chars

instance is_isometric_smul_on_residual : IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) S.R.F :=
  ⟨fun g => finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation (S.extend_y_to_sum_type.hom g) (S.extend_y_to_sum_type.is_pow_of_succ g Unit)⟩

instance smul_comm_class_on_residual : SMulCommClass (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) ℝ≥0 S.R.F :=
  ⟨fun g t x => finite_strict_complete_distance.map_preserves_smul (S.extend_y_to_sum_type.hom g) (S.extend_y_to_sum_type.is_pow_of_succ g Unit) t x⟩

instance mul_action_on_index : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) S.X := S.universal_parametrization_main.mulAction_on_nonzero_eigenspace_chars

end dense_embedding_data

def approximable_by_cones (h : Ext L) (A B : Set h.W.M.F) : Prop :=
  ∃ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (I I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I I' ∧ (∀ y ∈ A, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (g • y)) ∧
    ∀ z ∈ B, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (g • z)

def approximable_within_error (h : Ext L) (ρ o : ℝ) (z : h.W.M.F) : Prop := ∃ z' : h.W.M.F, step_function_threshold_probabilistic_independence_bounds z' ρ ∧ dist z z' ≤ o

def choice_admissibility (h : Ext L) (ρ : ℝ) (z : h.W.M.F) : Prop := z.step_mean = 0 ∧ norm_from_origin z ≤ ρ

structure Indep {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data h c p) (𝒢 : Set (h.W.M.F × h.W.M.F))
    (A : ℝ≥0) (ρ γ : ℝ) : Prop where
  size : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → choice_admissibility h.toExt ρ y ∧ choice_admissibility h.toExt ρ u
  sup : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, choice_admissibility h.toExt ρ z → approximable_by_cones h.toExt {y} {z} →
    ∀ m : S.X, S.lub_value m = 0 → dist m filtration_data_field_galois_approximation.o ≤ A * ρ → S.b y m + S.b z m - A * γ ≤ S.b (y ⊞₂ z) m
  main_inequality_decay : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, choice_admissibility h.toExt ρ z → approximable_by_cones h.toExt {y} {z} →
    ∀ o : ℝ, 0 ≤ o → approximable_within_error h.toExt ρ o z → inner_product_form (S.residual_map y) (S.residual_map z) ≤ γ + ρ * o
  birkhoff_bounded_difference : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, choice_admissibility h.toExt ρ z → choice_admissibility h.toExt ρ w →
    approximable_by_cones h.toExt {y, u} {z, w} → |S.b y (S.base_point (A • (u ⊞₂ w))) - S.b y (S.base_point (A • u))| ≤ A * γ
  drop : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, choice_admissibility h.toExt ρ z → choice_admissibility h.toExt ρ w →
    approximable_by_cones h.toExt {u} {z, w} → |S.b z (S.base_point (A • (u ⊞₂ w))) - S.b z (S.base_point (A • w))| ≤ A * γ
  sub : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, choice_admissibility h.toExt ρ z → choice_admissibility h.toExt ρ w →
    approximable_by_cones h.toExt {y, u} {z, w} →
      S.b (y ⊞₂ z) (S.base_point (A • (u ⊞₂ w))) ≤ S.b y (S.base_point (A • u)) + S.b z (S.base_point (A • (u ⊞₂ w))) + A * γ
  strip : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, choice_admissibility h.toExt ρ z → choice_admissibility h.toExt ρ w →
    approximable_by_cones h.toExt {y} {z, w} → ∀ o : ℝ, 0 ≤ o → approximable_within_error h.toExt ρ o w →
      inner_product_form (S.residual_map (y ⊞₂ z)) (S.residual_map w) ≤ inner_product_form (S.residual_map z) (S.residual_map w) + γ + 3 * ρ * o

def perturbed_pair_set (h : Ext L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (o : ℝ) : Set (h.W.M.F × h.W.M.F) :=
  {q | q.1.step_mean = 0 ∧ q.2.step_mean = 0 ∧ ∃ (i : ι) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant), dist q.1 (g • (ℓ i).1) ≤ o ∧ dist q.2 (g • (ℓ i).2) ≤ o}

def main_independence_existence (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : masking_structure L) (supported_by_K_only : ℝ) (m0 : ℕ), entropy_admissibility h supported_by_K_only m0 → ∃ cp : ext_group_action_structure h.toExt,
    ∀ (p : place_type_measure_minkowski_constructions L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, norm_from_origin (proj_onto_set (ℓ i).1) ≤ o ∧ norm_from_origin (proj_onto_set (ℓ i).2) ≤ o) →
      (∀ i, norm_from_origin (ℓ i).1 ≤ ρ / 2 ∧ norm_from_origin (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → supported_by_K_only ≤ Real.exp E →
      ∃ S : dense_embedding_data h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (perturbed_pair_set h.toExt ℓ o) A ρ (c * supported_by_K_only * ρ ^ 2 * o)

structure finite_support_family {h : masking_structure L} {c : ext_group_action_structure h.toExt} (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) where
  supp : Finset (place_type_measure_minkowski_constructions L)
  n : ∀ p : place_type_measure_minkowski_constructions L, (S p).X
  lub_value : ∀ p : place_type_measure_minkowski_constructions L, (S p).lub_value (n p) = 0

namespace finite_support_family
variable {h : masking_structure L} {c : ext_group_action_structure h.toExt} {S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p}

def height_correction (ν : finite_support_family S) (y : h.W.M.F) : ℝ :=
  h.rat_integral_def y - ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).off y + (S p).b y (ν.n p))

end finite_support_family

def lattice_reindexing_linear_maps {h : masking_structure L} {c : ext_group_action_structure h.toExt} (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) (y : h.W.M.F) : ℝ :=
  h.rat_integral_def y - ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (S p).off y

def average_gap {h : masking_structure L} {c : ext_group_action_structure h.toExt} (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) : ℝ :=
  ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (S p).len

end spectral_character_approximation
