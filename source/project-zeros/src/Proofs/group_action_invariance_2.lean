module
public import Proofs.field_element_sum
public import Proofs.field_isometry_condition
public import Proofs.galois_ideal_height_bound
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.entropy_step_convolution
public import Proofs.renaming_dependent_functions
public import Proofs.rat_integral_functional

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem disjoint_dependent_group_action {Γ Δ : Type} {W₀ : product_finite_type → Γ} {Z : product_finite_type → Δ} {I₀ J₀ : Finset pair_index_type_entropy_decomposition_determinant}
    (h_weight_bounded_3 : DependsOn W₀ (I₀ : Set pair_index_type_entropy_decomposition_determinant)) (divisibility_prop : DependsOn Z (J₀ : Set pair_index_type_entropy_decomposition_determinant)) (hIJ : Disjoint I₀ J₀)
    {y f S : h.W.M.F} (hy : exists_renaming_stabilizer_probabilistic_independence_bounds_3 y) (hf : exists_renaming_stabilizer_probabilistic_independence_bounds_3 f) (hS : exists_renaming_stabilizer_probabilistic_independence_bounds_3 S) :
    ∃ (g g' : equiv_relabeling_as_monodromy_matrix) (I J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧ loc_action g W₀ = W₀ ∧ loc_action g' Z = Z ∧
      renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (g • y) ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (g • f) ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (g' • S) := by
  classical
  obtain ⟨homogeneous_polynomial_separation_and_dimension_bounds, h_nf_bounds⟩ := hy
  obtain ⟨cyclotomic_field_class, hKf⟩ := hf
  obtain ⟨quaternion_lie_algebra_lift, k_subset_s⟩ := hS
  obtain ⟨g, I₁, hI₁, hg⟩ := exists_disjoint_extension ((homogeneous_polynomial_separation_and_dimension_bounds ∪ cyclotomic_field_class) \ I₀) (I₀ ∪ J₀)
  obtain ⟨g', J₁, hJ₁, hg'⟩ := exists_disjoint_extension (quaternion_lie_algebra_lift \ J₀) (J₀ ∪ ((homogeneous_polynomial_separation_and_dimension_bounds ∪ cyclotomic_field_class) ∩ I₀ ∪ I₁))
  have hK : (homogeneous_polynomial_separation_and_dimension_bounds ∪ cyclotomic_field_class) ∩ I₀ ∪ (homogeneous_polynomial_separation_and_dimension_bounds ∪ cyclotomic_field_class) \ I₀ = homogeneous_polynomial_separation_and_dimension_bounds ∪ cyclotomic_field_class := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have le_of_mul_le : quaternion_lie_algebra_lift ∩ J₀ ∪ quaternion_lie_algebra_lift \ J₀ = quaternion_lie_algebra_lift := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((homogeneous_polynomial_separation_and_dimension_bounds ∪ cyclotomic_field_class) ∩ I₀) ((homogeneous_polynomial_separation_and_dimension_bounds ∪ cyclotomic_field_class) \ I₀ ∪ I₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  have hd' : Disjoint (quaternion_lie_algebra_lift ∩ J₀) (quaternion_lie_algebra_lift \ J₀ ∪ J₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  refine ⟨g, g', (homogeneous_polynomial_separation_and_dimension_bounds ∪ cyclotomic_field_class) ∩ I₀ ∪ I₁, quaternion_lie_algebra_lift ∩ J₀ ∪ J₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    have h2 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    have h3 := fun (hm : x ∈ I₀) => Finset.disjoint_left.mp hIJ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1 h2
    tauto
  · refine probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds hg.renaming.1 ?_ h_weight_bounded_3
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · refine probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds hg'.renaming.1 ?_ divisibility_prop
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · exact (h_nf_bounds.mono (by rw [hK]; exact Finset.subset_union_left)).H_property hg hd
  · exact (hKf.mono (by rw [hK]; exact Finset.subset_union_right)).H_property hg hd
  · exact (k_subset_s.mono le_of_mul_le.symm.le).H_property hg' hd'

theorem is_rat_invariant_under_group {y : h.W.M.F} {R B : ℝ} (hy : h.IsRat y R B) (g : equiv_relabeling_as_monodromy_matrix) : h.IsRat (g • y) R B := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact hy.cyclic_permutation g

theorem evaluation_invariant_under_stabilizer (ν : h.geometric_data) (t : place_type_measure_minkowski_constructions L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.pair_equiv_fin_mul p).base_point (t p))
    (g : equiv_relabeling_as_monodromy_matrix) (hg : ∀ p ∈ ν.supp, g • t p = t p) {y : h.W.M.F} (hy : h.finite_step_range_condition y) :
    h.corrected_integral_def ν (g • y) = h.corrected_integral_def ν y := by
  have hs : ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b (g • y) (ν.n p) =
      ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b y (ν.n p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have key : (h.universal_parametrization_main p).map_X_group_action_on_points g ((h.pair_equiv_fin_mul p).base_point (t p)) = (h.pair_equiv_fin_mul p).base_point (t p) := by
      rw [← masking_structure.equivariant_linear_map, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, hg p hp]
    have hb : (h.pair_equiv_fin_mul p).b (g • y) (ν.n p) = (h.pair_equiv_fin_mul p).b y (ν.n p) := by
      rw [ht p hp, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
      conv_lhs => rw [← key]
      exact masking_structure.S_b_invariant h p g y _
    rw [hb]
  have hh : h.rat_integral_def (g • y) = h.rat_integral_def y := by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    exact h.toExt.functional_invariant_under_W g hy
  unfold masking_structure.corrected_integral_def
  rw [hh, hs]

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
