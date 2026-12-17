module
public import Proofs.projection_contraction_props
public import Proofs.field_isometry_condition
public import Proofs.lattice_eval_orthogonal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : place_type_measure_minkowski_constructions L)

namespace nonneg_scaling_orthogonality

def scale_nonneg (ξ : ℝ≥0) (x : path_x pair_index_type_entropy_decomposition_determinant) : path_x pair_index_type_entropy_decomposition_determinant := if ξ = 0 then path_x.zero_2 else x.scaling (ξ : ℝ)

variable {K : Type} [Field K] (M : admissible_structure_entropy_decomposition_determinant K)

theorem scale_nonneg_homomorphism (ξ : ℝ≥0) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) : M.F (scale_nonneg ξ x) = ξ • M.F x := by
  unfold scale_nonneg
  split_ifs with hξ
  · subst hξ
    rw [M.B_F_zero_is_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
  · exact M.scale ξ x hξ hx

theorem scale_nonneg_preserves_support (ξ : ℝ≥0) {x : path_x pair_index_type_entropy_decomposition_determinant} {J : Finset pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (left_kernel_of_one_minus_eps : x.is_valid_path J) :
    (scale_nonneg ξ x).is_admissible_path_admissible_path_inner_product ∧ (scale_nonneg ξ x).is_valid_path J := by
  unfold scale_nonneg
  split_ifs with hξ
  · exact ⟨is_entropy_decomposition_determinant_3.zero, path_x.monotone_on_empty⟩
  · have h0 : (0 : ℝ) < (ξ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hξ)
    exact ⟨is_entropy_decomposition_determinant_3.scale hx h0, left_kernel_of_one_minus_eps.scaling h0⟩

theorem smul_foldr_distrib {ι : Type} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (l : List ι) (v : ι → M.M.F) :
    (l.map fun i => g • v i).foldr (· ⊞₂ ·) 0 = g • (l.map v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.foldr_nil, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, M.action_fixes_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    rw [M.action_preserves_addition_admissible_group_action]

theorem prod_of_disjoint_supports {ι : Type} [DecidableEq ι] (I : ι → Finset pair_index_type_entropy_decomposition_determinant) (l : List ι) (x : ι → path_x pair_index_type_entropy_decomposition_determinant) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).is_admissible_path_admissible_path_inner_product ∧ (x i).is_valid_path (I i)) :
    (path_x.list_sum_admissible_path_inner_product (l.map x)).is_admissible_path_admissible_path_inner_product ∧ (path_x.list_sum_admissible_path_inner_product (l.map x)).is_valid_path (l.toFinset.biUnion I) ∧
      (l.map fun i => M.F (x i)).foldr (· ⊞₂ ·) 0 = M.F (path_x.list_sum_admissible_path_inner_product (l.map x)) := by
  induction l with
  | nil => exact ⟨is_entropy_decomposition_determinant_3.zero, path_x.monotone_on_empty, M.B_F_zero_is_zero.symm⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij)
      (fun i hi => hx i (List.mem_cons_of_mem a hi))
    have hxa := hx a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => hnd.1 (he ▸ hj'))
    have e : path_x.list_sum_admissible_path_inner_product ((a :: l).map x) = (x a).add (path_x.list_sum_admissible_path_inner_product (l.map x)) := rfl
    rw [e, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨is_entropy_decomposition_determinant_3.add hxa.1 ih'.1 hxa.2 ih'.2.1 hd, hxa.2.add ih'.2.1 hd, ?_⟩
    simp only [List.map_cons, List.foldr_cons]
    rw [ih'.2.2, M.add _ _ _ _ hxa.2 ih'.2.1 hd]

theorem orthogonal_products_vanish {ι : Type} [DecidableEq ι] (I : ι → Finset pair_index_type_entropy_decomposition_determinant) (l : List ι) (x y : ι → path_x pair_index_type_entropy_decomposition_determinant) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).is_admissible_path_admissible_path_inner_product ∧ (x i).is_valid_path (I i))
    (hy : ∀ i ∈ l, (y i).is_admissible_path_admissible_path_inner_product ∧ (y i).is_valid_path (I i)) (hxy : ∀ i ∈ l, M.F (x i) ⊞₂ M.F (y i) = 0) :
    M.F (path_x.list_sum_admissible_path_inner_product (l.map x)) ⊞₂ M.F (path_x.list_sum_admissible_path_inner_product (l.map y)) = 0 := by
  induction l with
  | nil => rw [show path_x.list_sum_admissible_path_inner_product (([] : List ι).map x) = path_x.zero_2 from rfl,
      show path_x.list_sum_admissible_path_inner_product (([] : List ι).map y) = path_x.zero_2 from rfl, M.B_F_zero_is_zero, op_zero_right]
  | cons a l ih =>
    have h_not_diff := List.nodup_cons.mp hnd
    have h_pairwise_disjoint : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j) :=
      fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij
    have hx' : ∀ i ∈ l, (x i).is_admissible_path_admissible_path_inner_product ∧ (x i).is_valid_path (I i) := fun i hi => hx i (List.mem_cons_of_mem a hi)
    have hy' : ∀ i ∈ l, (y i).is_admissible_path_admissible_path_inner_product ∧ (y i).is_valid_path (I i) := fun i hi => hy i (List.mem_cons_of_mem a hi)
    have ih' := ih h_not_diff.2 h_pairwise_disjoint hx' hy' (fun i hi => hxy i (List.mem_cons_of_mem a hi))
    have sum_x_coords := prod_of_disjoint_supports M I l x h_not_diff.2 h_pairwise_disjoint hx'
    have cross_term_matrix := prod_of_disjoint_supports M I l y h_not_diff.2 h_pairwise_disjoint hy'
    have hxa := hx a List.mem_cons_self
    have hya := hy a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => h_not_diff.1 (he ▸ hj'))
    rw [show path_x.list_sum_admissible_path_inner_product ((a :: l).map x) = (x a).add (path_x.list_sum_admissible_path_inner_product (l.map x)) from rfl,
      show path_x.list_sum_admissible_path_inner_product ((a :: l).map y) = (y a).add (path_x.list_sum_admissible_path_inner_product (l.map y)) from rfl,
      M.add _ _ _ _ hxa.2 sum_x_coords.2.1 hd, M.add _ _ _ _ hya.2 cross_term_matrix.2.1 hd, op_commutativity (M.F (x a)), op_commutativity (M.F (y a))]
    have p1 : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (M.F (x a)) (M.F (y a)) (M.F (path_x.list_sum_admissible_path_inner_product (l.map x))) := by
      unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds
      rw [M.F_orthogonal_disjoint_support sum_x_coords.2.1 hxa.2 hd.symm, M.F_orthogonal_disjoint_support sum_x_coords.2.1 hya.2 hd.symm, add_zero]
    have p2 : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (M.F (x a)) (M.F (y a)) (M.F (path_x.list_sum_admissible_path_inner_product (l.map y))) := by
      unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds
      rw [M.F_orthogonal_disjoint_support cross_term_matrix.2.1 hxa.2 hd.symm, M.F_orthogonal_disjoint_support cross_term_matrix.2.1 hya.2 hd.symm, add_zero]
    exact (relation_pair_compatibility (hxy a List.mem_cons_self) ih' p1 p2).1

theorem top_component_scale_eq (c : ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) (J : Finset pair_index_type_entropy_decomposition_determinant) :
    c • (partition_block.mk g J).top M = g • M.F (scale_nonneg c (path_x.F (rescaled_eta J))) := by
  have hp : (path_x.F (rescaled_eta J)).is_admissible_path_admissible_path_inner_product := by
    have := kernel_quotient_valid (independent_family_measure.reindex_is_local J)
    rwa [ker_indicator_eq_partition] at this
  rw [partition_block.top_eq_g_smul, scale_nonneg_homomorphism M c hp]
  show c • (g • M.F (path_x.F (Setoid.ker (coordinate_projection_probabilistic_independence_bounds J)))) = _
  rw [ker_indicator_eq_partition]
  exact (scalar_mul_commute_probabilistic_independence_bounds M g c _).symm

theorem bottom_component_scale_eq (c : ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) (J : Finset pair_index_type_entropy_decomposition_determinant) :
    c • (partition_block.mk g J).tag_negate M = g • M.F (scale_nonneg c (path_x.transcendence_degree ⊤ J)) := by
  rw [scale_nonneg_homomorphism M c (top_level_finset_satisfies_property J)]
  exact (scalar_mul_commute_probabilistic_independence_bounds M g c _).symm

theorem top_bottom_orthogonality (c : ℝ≥0) (J : Finset pair_index_type_entropy_decomposition_determinant) :
    M.F (scale_nonneg c (path_x.F (rescaled_eta J))) ⊞₂ M.F (scale_nonneg c (path_x.transcendence_degree ⊤ J)) = 0 := by
  rw [scale_nonneg_homomorphism M c (kernel_quotient_valid (independent_family_measure.reindex_is_local J) |> fun h => by rwa [ker_indicator_eq_partition] at h), scale_nonneg_homomorphism M c (top_level_finset_satisfies_property J)]
  exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.smul (M.F_partition_orthogonality J) c

end nonneg_scaling_orthogonality

theorem indexed_family_pairing {ι : Type} (s : Finset ι) (g : equiv_relabeling_as_monodromy_matrix) (I : ι → Finset pair_index_type_entropy_decomposition_determinant)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.field_map p (span_of_finset_pairwise s fun i => c i • (partition_block.mk g (I i)).top h.W))
      (h.field_map p (span_of_finset_pairwise s fun i => c i • (partition_block.mk g (I i)).tag_negate h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have uniformizer_prop : ∀ J : Finset pair_index_type_entropy_decomposition_determinant, (path_x.F (rescaled_eta J)).is_admissible_path_admissible_path_inner_product := fun J => by
    have := kernel_quotient_valid (independent_family_measure.reindex_is_local J)
    rwa [ker_indicator_eq_partition] at this
  have hT : ∀ i ∈ s.toList, (nonneg_scaling_orthogonality.scale_nonneg (c i) (path_x.F (rescaled_eta (I i)))).is_admissible_path_admissible_path_inner_product ∧
      (nonneg_scaling_orthogonality.scale_nonneg (c i) (path_x.F (rescaled_eta (I i)))).is_valid_path (I i) := fun i _ =>
    nonneg_scaling_orthogonality.scale_nonneg_preserves_support (c i) (uniformizer_prop (I i)) (path_x.map_F_preserves_support le_rfl)
  have hN : ∀ i ∈ s.toList, (nonneg_scaling_orthogonality.scale_nonneg (c i) (path_x.transcendence_degree ⊤ (I i))).is_admissible_path_admissible_path_inner_product ∧
      (nonneg_scaling_orthogonality.scale_nonneg (c i) (path_x.transcendence_degree ⊤ (I i))).is_valid_path (I i) := fun i _ =>
    nonneg_scaling_orthogonality.scale_nonneg_preserves_support (c i) (top_level_finset_satisfies_property (I i)) (path_x.map_preserves_support_admissible_path_inner_product le_top)
  have subspace_family_trivial := nonneg_scaling_orthogonality.prod_of_disjoint_supports h.W I s.toList _ hnd hdis hT
  have scaled_partial_sum_probabilistic_independence_bounds_3 := nonneg_scaling_orthogonality.prod_of_disjoint_supports h.W I s.toList _ hnd hdis hN
  have eT : (span_of_finset_pairwise s fun i => c i • (partition_block.mk g (I i)).top h.W) =
      g • h.W.F (path_x.list_sum_admissible_path_inner_product (s.toList.map fun i => nonneg_scaling_orthogonality.scale_nonneg (c i) (path_x.F (rescaled_eta (I i))))) := by
    unfold span_of_finset_pairwise
    rw [show (fun i => c i • (partition_block.mk g (I i)).top h.W) =
        fun i => g • h.W.F (nonneg_scaling_orthogonality.scale_nonneg (c i) (path_x.F (rescaled_eta (I i)))) from
        funext fun i => nonneg_scaling_orthogonality.top_component_scale_eq h.W (c i) g (I i), nonneg_scaling_orthogonality.smul_foldr_distrib, subspace_family_trivial.2.2]
  have denominator_bound_bound_expression_positivity : (span_of_finset_pairwise s fun i => c i • (partition_block.mk g (I i)).tag_negate h.W) =
      g • h.W.F (path_x.list_sum_admissible_path_inner_product (s.toList.map fun i => nonneg_scaling_orthogonality.scale_nonneg (c i) (path_x.transcendence_degree ⊤ (I i)))) := by
    unfold span_of_finset_pairwise
    rw [show (fun i => c i • (partition_block.mk g (I i)).tag_negate h.W) =
        fun i => g • h.W.F (nonneg_scaling_orthogonality.scale_nonneg (c i) (path_x.transcendence_degree ⊤ (I i))) from
        funext fun i => nonneg_scaling_orthogonality.bottom_component_scale_eq h.W (c i) g (I i), nonneg_scaling_orthogonality.smul_foldr_distrib, scaled_partial_sum_probabilistic_independence_bounds_3.2.2]
  rw [eT, denominator_bound_bound_expression_positivity]
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  rw [h.restriction_commutes_with_map p, h.restriction_commutes_with_map p, h.res_map_compatibility p _ subspace_family_trivial.1, h.res_map_compatibility p _ scaled_partial_sum_probabilistic_independence_bounds_3.1, ← admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action,
    nonneg_scaling_orthogonality.orthogonal_products_vanish (h.A.res p.1.P) I s.toList _ _ hnd hdis hT hN
      (fun i _ => nonneg_scaling_orthogonality.top_bottom_orthogonality (h.A.res p.1.P) (c i) (I i)), admissible_structure_entropy_decomposition_determinant.action_fixes_zero]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure
