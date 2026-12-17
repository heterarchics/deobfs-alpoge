module

public import Proofs.predicate_height_bounds
import Proofs.convolution_pairing_lattice
import Proofs.submodule_coloring_predicate
import Proofs.matroid_sublattice_closure
import Proofs.sup_convolution_approximation
import Proofs.complete_metric_smul_module
import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.concentration_and_measure_bounds.disjoint_laplace_transform.laplace_transform_disjoint_family

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def sublattice_from_finset (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (I : Finset pair_index_type_entropy_decomposition_determinant) : Sublattice (w.A.M.Sub Unit) where
  carrier := {U | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F I) Unit U}
  supClosed' := fun _ ha _ hb => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup ha hb
  infClosed' := fun _ ha _ hb => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf ha hb

theorem relation_monotone_in_set_laplace_transform_disjoint_family {𝒰 𝒰' : Set (w.A.M.Sub Unit)} (h : 𝒰 ⊆ 𝒰') {ι : Type} [Fintype ι]
    {S : w.A.M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' ι S := by
  induction hS with
  | gen hU => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen (h hU)
  | bot ι => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι
  | inf _ _ ih₁ ih₂ => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup ih₁ ih₂
  | map t _ ih => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map t ih
  | comap t _ ih => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap t ih

theorem finset_image_monotone {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : I ⊆ I') :
    step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F I ⊆ step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F I' :=
  fun _ ⟨x, a, hq, hon, hU⟩ => ⟨x, a, hq, hon.support_mono_union h, hU⟩

theorem laplace_transform_multiplicative {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {y z : w.A.M.F}
    (hy : ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F I) Unit (y.step a))
    (hz : ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F I') Unit (z.step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(y ⊞₂ z).pushforward_measure = (∫ t, Real.exp (s * t) ∂y.pushforward_measure) * ∫ t, Real.exp (s * t) ∂z.pushforward_measure := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have h2 := finite_strict_complete_distance.Indep.coupling_with_convolution (product_multiplicativity_entropy_decomposition_determinant.indep_2 w.A.prod hd) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) hm
    hy hz hy hz
  have := step_function_structure_entropy_decomposition_determinant.convolution_is_probability_measure_orthogonal_pair_lattice_steps_3 hm y y
  have := step_function_structure_entropy_decomposition_determinant.convolution_is_probability_measure_orthogonal_pair_lattice_steps_3 hm z z
  have analyticity_hyp : (y ⊞₂ z).pushforward_measure = ((step_function_structure_entropy_decomposition_determinant.joint_step_measure y y).prod (step_function_structure_entropy_decomposition_determinant.joint_step_measure z z)).map fun p => p.1.1 + p.2.1 := by
    rw [step_function_structure_entropy_decomposition_determinant.pushforward_measure, h2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have pm_intertwining := integral_prod_mul (μ := step_function_structure_entropy_decomposition_determinant.joint_step_measure y y) (ν := step_function_structure_entropy_decomposition_determinant.joint_step_measure z z)
    (fun q : ℝ × ℝ => Real.exp (s * q.1)) (fun q : ℝ × ℝ => Real.exp (s * q.1))
  simp only at pm_intertwining
  rw [analyticity_hyp, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add, Real.exp_add]
  rw [pm_intertwining]
  simp only [step_function_structure_entropy_decomposition_determinant.pushforward_measure]
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]

theorem laplace_transform_product_over_family {N : ℕ} {J : Fin N → Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} (hu : ∀ i, w.A.finite_step_range_condition (u i))
    (hw : ∀ i a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∀ l : List (Fin N), l.Nodup →
      (∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F (l.toFinset.biUnion J)) Unit
        (((l.map u).foldr (· ⊞₂ ·) 0).step a)) ∧
      w.A.finite_step_range_condition ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      ∫ t, Real.exp (s * t) ∂((l.map u).foldr (· ⊞₂ ·) 0).pushforward_measure =
        (l.map fun i => ∫ t, Real.exp (s * t) ∂(u i).pushforward_measure).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun a => ?_, matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.zero_2, ?_⟩
    · simp only [List.map_nil, List.foldr_nil, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
      split_ifs
      · have h0 : (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (0 : Matrix Unit Unit ℚ) (⊥ : w.A.M.Sub Unit) : w.A.M.Sub Unit) = ⊤ :=
          matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top _
        exact h0 ▸ matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap (0 : Matrix Unit Unit ℚ) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit)
      · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit
    · simp only [List.map_nil, List.foldr_nil, List.prod_nil]
      rw [step_function_structure_entropy_decomposition_determinant.pushforward_measure, step_function_structure_entropy_decomposition_determinant.zero_convolution_is_dirac (submodule_index_one w.A), integral_map (by fun_prop) (by fun_prop),
        integral_dirac]
      simp
  | cons a l ih =>
    intro hnd
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2, ih3⟩ := ih hl
    have hd : Disjoint (J a) (l.toFinset.biUnion J) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact left_kernel_of_one_minus_eps (by rintro rfl; exact ha (List.mem_toFinset.mp hi))
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨fun b => ?_, matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.box (hu a) ih2, ?_⟩
    · exact (step_function_structure_entropy_decomposition_determinant.sublattice_degree_subadditivity (fun _ => (0 : ℝ)) (sublattice_from_finset w (J a ∪ l.toFinset.biUnion J)) rfl
        (fun _ _ _ _ => le_rfl) (hu a).1 ih2.1
        (fun c => relation_monotone_in_set_laplace_transform_disjoint_family (finset_image_monotone Finset.subset_union_left) (hw a c))
        (fun c => relation_monotone_in_set_laplace_transform_disjoint_family (finset_image_monotone Finset.subset_union_right) (ih1 c))).2 b
    · rw [laplace_transform_multiplicative hd (hw a) ih1 s, ih3]

end spectral_character_approximation.concentration_and_measure_bounds.disjoint_laplace_transform.laplace_transform_disjoint_family
