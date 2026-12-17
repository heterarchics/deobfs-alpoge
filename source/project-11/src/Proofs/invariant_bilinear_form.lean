module

public import Proofs.module_step_bound_data
public import Proofs.submodule_map_lattice
import Proofs.linear_factor_decomposition

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace step_data_invariance_submodule
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} {k k' : ℕ}

theorem invariant_invariance_under_embedding {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).bounded_shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (r_nonneg : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.step_infimum_submodule n = D.step_infimum_submodule n := by
  have node : ∀ v, submodule_map_by_matrix (D'.g (e v)) (approximation_step_frobenius_approximation_convergence D' (e v)) n = submodule_map_by_matrix (D.g v) (approximation_step_frobenius_approximation_convergence D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : approximation_step_frobenius_approximation_convergence D' (e v) = approximation_step_frobenius_approximation_convergence D v := funext fun j => by
      rw [approximation_step_frobenius_approximation_convergence, approximation_step_frobenius_approximation_convergence, hz, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, submodule_equality_proportional (D.det v) (D'.det _) hc (step_from_data_monotone D v)]
  have free : ∀ w ∉ Set.range e, submodule_map_by_matrix (D'.g w) (approximation_step_frobenius_approximation_convergence D' w) n = ⊤ := fun w hw =>
    full_submodule_preservation (D'.det w) (fun j => by rw [approximation_step_frobenius_approximation_convergence, h0 w hw, r_nonneg w hw]; exact step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem invariant_transform_under_GL {D D' : matrix_step_function_data_structure M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.step_infimum_submodule n = (D.step_infimum_submodule n).map (matrix_to_companion_matrix (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [linear_product_factorization_valuations.gl2_map_eq_inverse, matrix_step_function_data_structure.step_infimum_submodule, matrix_step_function_data_structure.step_infimum_submodule, finite_strict_complete_distance.comap_iInf_x]
  refine iInf_congr fun v => ?_
  rw [← linear_product_factorization_valuations.gl2_map_eq_inverse, Sub.sub_map_map, hg, hz, hR, charpoly_mul_reversal]

theorem equivariance_under_homomorphism {φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : finite_strict_complete_distance.preserves_length φ) {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.bounded_submodule_family e e' = φ.app _ (D.bounded_submodule_family e e') := by
  have indicator_nnreal_module_map_teichmuller : ∀ n, D'.step_infimum_submodule n = φ.app _ (D.step_infimum_submodule n) := fun n => by
    rw [matrix_step_function_data_structure.step_infimum_submodule, matrix_step_function_data_structure.step_infimum_submodule, hφ.app_iInf]
    refine iInf_congr fun v => ?_
    rw [φ.graded_component_homomorphism_compat, hg, hR, singletons_iInf, singletons_iInf, hφ.app_iInf]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.reindex_t_app _ _).symm)
  have shifted_submodule_eq : ∀ n n', D'.depth_height_bound n n' = φ.app _ (D.depth_height_bound n n') := fun n n' => by
    rw [matrix_step_function_data_structure.depth_height_bound, matrix_step_function_data_structure.depth_height_bound, hφ.app_iSup]
    exact iSup_congr fun i => by rw [φ.graded_component_homomorphism_compat, indicator_nnreal_module_map_teichmuller]
  have range : D'.total_rank_sum = D.total_rank_sum := by rw [matrix_step_function_data_structure.total_rank_sum, hR, matrix_step_function_data_structure.total_rank_sum]
  have polynomial_product_over_places : D'.polynomial_product_over_places = D.polynomial_product_over_places := by rw [matrix_step_function_data_structure.polynomial_product_over_places, hg, hR, matrix_step_function_data_structure.polynomial_product_over_places]
  rw [matrix_step_function_data_structure.bounded_submodule_family, matrix_step_function_data_structure.bounded_submodule_family, φ.reindex_t_app, ← shifted_submodule_eq, range, polynomial_product_over_places]

theorem invariant_monotonicity_under_domination {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).map_algEndo f ≤ (D'.z v).step a) (n : ℕ) : (D.step_infimum_submodule n).map_algEndo f ≤ D'.step_infimum_submodule n := by
  refine sub_mem_iff.2 fun x hx => membership_iff_all_components.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := membership_iff_all_components.1 hx v
  refine ⟨fun j => f.1 (y j), (pi_sub_mem_iff _ _).2 fun j => ?_, by rw [hg, end_commutes_with_matrix_linear_combination]⟩
  rw [approximation_step_frobenius_approximation_convergence, hR]
  exact hz v _ ⟨_, (pi_sub_mem_iff _ _).1 hy j, rfl⟩

def basis_pushforward (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (𝔟 : integral_element_structure M) : integral_element_structure M :=
  ⟨fun e => (𝔟.b e).comap_algEndo f, fun α β e h => Sub.ext fun x => by
    rw [mem_sub_comap, mem_comap_algEndo, mem_comap_algEndo, ← 𝔟.sat α β e h, mem_sub_comap, end_commutes_with_matrix_linear_combination]⟩

theorem basis_comparison_preserves_ordering {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {𝔟 approx_extension : integral_element_structure M} (h : ∀ e, (𝔟.b e).map_algEndo f ≤ approx_extension.b e) (p : K × K) :
    (𝔟.support_pair p).map_algEndo f ≤ approx_extension.support_pair p := by
  rw [integral_element_structure.support_pair, finite_strict_complete_distance.sub_map_iSup]
  exact iSup_mono fun e => (sub_map_commute_with_idempotent f _ _).trans_le (Sub.sub_map_mono _ (h e))

theorem basis_GL_action_adjunction (γ : GL (Fin 2) K) {𝔟 approx_extension : integral_element_structure M} : 𝔟.F_gl_action_compat γ ≤ approx_extension ↔ 𝔟 ≤ approx_extension.F_gl_action_compat γ⁻¹ :=
  forall_congr' fun e => sub_map_le_iff_le_comap.trans (by
    change _ ↔ _ ≤ (approx_extension.b e).map _
    rw [linear_product_factorization_valuations.gl2_map_eq_inverse, inv_inv])

variable [Infinite K]

theorem step_function_shift_invariance_step_data_invariance_submodule {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure M k'} {q : ℤ} (hG : ∀ n, D'.step_infimum_submodule n = D.step_infimum_submodule n)
    (hR : (D'.total_rank_sum : ℤ) = D.total_rank_sum + q) (a : ℝ) : D'.mk_step_function_data.step (a + q) = D.mk_step_function_data.step a := by
  have idx : D'.top_index (a + q) = D.top_index a := by
    rw [matrix_step_function_data_structure.top_index, matrix_step_function_data_structure.top_index, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.make_bound_element (D'.top_index (a + q)) = D.make_bound_element (D.top_index a)
  rw [idx, congr_of_eq (hG _)]

theorem transform_under_GL {D D' : matrix_step_function_data_structure M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.make_bound_element e = (D.make_bound_element e).F_gl_action_compat γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [basis_GL_action_adjunction, le_iff_b_le, le_iff_b_le, invariant_transform_under_GL γ hg hz hR, sub_map_le_iff_le_comap]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [linear_product_factorization_valuations.gl2_map_eq_inverse, inv_inv]

theorem bound_on_under_step_domination {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).map_algEndo f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.bounded_submodule_family e e').map_algEndo f ≤ D'.bounded_submodule_family e e' :=
  (gc_map_comap_algEndo f).l_le (D.lower_bound_implies_bound_le (𝔟 := basis_pushforward f (D'.make_bound_element e))
    ((gc_map_comap_algEndo f).le_u ((invariant_monotonicity_under_domination hg hR hz e).trans (D'.single_lower_le_upper_bound le_rfl))) e')

theorem bound_on_b_under_step_domination {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).map_algEndo f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.mk_step_function_data.step a).b e).map_algEndo f ≤ (D'.mk_step_function_data.step a).b e := by
  obtain ⟨R, h, h'⟩ := common_R_exists D D'
  rw [← step_a_invariant_under_R_update D R h, ← step_a_invariant_under_R_update D' R h']
  exact bound_on_under_step_domination (D := update_R_field D R h) (D' := update_R_field D' R h') hg rfl hz _ e

end step_data_invariance_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
