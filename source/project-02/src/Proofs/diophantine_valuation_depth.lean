module

public import Proofs.stepped_point_degree_decomposition
public import Proofs.tensor_product_submodules
public import Proofs.vandermonde_tensor_identity
import Proofs.coeff_vector_poly_degree
import Proofs.submodule_rank_invariance
import Proofs.step_function_infimum

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace tensor_product_vandermonde_submodule
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem submodule_meet_bound_via_convolution {U U' u_sub : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ u_sub (i + j)) (e e' n : ℕ) :
    ((singletons_iInf fun i : Fin e => U i).rel_prod_x (singletons_iInf fun j : Fin e' => U' j)).map (summand_weight K e e' n) ≤
      singletons_iInf fun r : Fin n => u_sub r := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := tensor_submodule_membership.1 hx
  refine (pi_sub_mem_iff _ _).2 fun r => ?_
  have sum : (fun _ : Unit => base_tag_true M.W (summand_weight K e e' n) x r) = ∑ q, summand_weight K e e' n r q • fun _ : Unit => x q := by
    funext u
    simp [mulVec_apply_x]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [summand_weight]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(pi_sub_mem_iff _ _).1 (col q.2) q.1, (pi_sub_mem_iff _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem vanishing_pi_subunit {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 Unit (A j)) :
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 J (singletons_iInf A) := by
  rw [singletons_iInf, ← Finset.inf_univ_eq_iInf]
  exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.covered_inf _ fun j _ => (hA j).comap _

theorem nat_degree_plus_n_bound (D : matrix_step_function_data_structure M k) (n : ℕ) : D.polynomial_product_over_places.natDegree + n < n + 2 * D.total_rank_sum + 1 := by
  have deg : D.polynomial_product_over_places.natDegree ≤ ∑ v, 2 * D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => charpoly_coeff_vector_truncation.matrix_entry_power_degree_bound _ _ _)
  rw [← Finset.mul_sum, ← matrix_step_function_data_structure.total_rank_sum] at deg
  omega

theorem coefficient_extraction_identity_tensor_product_vandermonde_submodule (D : matrix_step_function_data_structure M k) {d n m N : ℕ} (hm : m = min d (2 * D.total_rank_sum)) (hN : N = n + 2 * D.total_rank_sum) :
    D.bounded_submodule_family (d + 1) (n + 1) = (D.depth_height_bound (m + 1) (N + 1)).reindex_T (poly_shift_matrix D.polynomial_product_over_places (n + 1) (N + 1)) := by
  rw [hm, hN, matrix_step_function_data_structure.bounded_submodule_family, Nat.add_min_add_right, add_right_comm n 1]

structure number_field_setup (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : matrix_step_function_data_structure M k) : Prop where
  prod : tensorProd_indep 𝒰 𝒰'
  word : ∀ v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 Unit ((D.z v).step a)
  submodule_closure : ∀ v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace number_field_setup
variable {D D' D'' : matrix_step_function_data_structure M k} (h : number_field_setup 𝒰 𝒰' D D' D'')
include h

theorem total_rank_sum : D''.total_rank_sum = D.total_rank_sum + D'.total_rank_sum := by simp only [matrix_step_function_data_structure.total_rank_sum, h.R, Finset.sum_add_distrib]

theorem polynomial_product_over_places : D''.polynomial_product_over_places = D.polynomial_product_over_places * D'.polynomial_product_over_places := by
  simp only [matrix_step_function_data_structure.polynomial_product_over_places, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]

theorem atom_collection (d d' : ℕ) : ((D.atom_collection (d + 1)).rel_prod_x (D'.atom_collection (d' + 1))).map (summand_weight K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.atom_collection (d + d' + 1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (sub_map_mono _ (tensorProd_mono (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.tensorProd_indep_map (vanishing_pi_subunit fun _ => h.word v _) (vanishing_pi_subunit fun _ => h.submodule_closure v _), map_map_composition_hahn_series_coefficients_and_embeddings, h.g', h.g'',
    vandermonde_commutes_with_block, ← map_map_composition_hahn_series_coefficients_and_embeddings]
  refine sub_map_mono _ (submodule_meet_bound_via_convolution (U := fun i => (D.z v).step (D.R v - i))
    (U' := fun j => (D'.z v).step (D'.R v - j)) (u_sub := fun r => (D''.z v).step (D''.R v - r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step ..).trans_eq (congrArg _ (by push_cast; ring))

variable [Infinite K]

theorem depth_height_bound {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.depth_height_bound (d + 1) (n + 1)).rel_prod_x (D'.depth_height_bound (d' + 1) (n' + 1))).map (summand_weight K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.depth_height_bound (d + d' + 1) (n + n' + 1) := by
  have word := (D.unit_set_membership_of_bounds h.word 0 (d + 1)).2
  have submodule_closure := (D'.unit_set_membership_of_bounds h.submodule_closure 0 (d' + 1)).2
  refine sub_map_le_iff_le_comap.2 (h.prod.sup_mul_sup_le_of_pairwise_le (fun _ => word.map _) (fun _ => submodule_closure.map _) fun i j => ?_)
  rw [← sub_map_le_iff_le_comap, ← h.prod.tensorProd_indep_map word submodule_closure, map_map_composition_hahn_series_coefficients_and_embeddings,
    vandermonde_mul_tensor_decomp (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← map_map_composition_hahn_series_coefficients_and_embeddings, ← pow_add]
  exact (sub_map_mono _ (h.atom_collection d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i + j, by omega⟩ le_rfl)

theorem bounded_submodule_family (d d' n n' : ℕ) :
    ((D.bounded_submodule_family (d + 1) (n + 1)).rel_prod_x (D'.bounded_submodule_family (d' + 1) (n' + 1))).map (summand_weight K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.bounded_submodule_family (d + d' + 1) (n + n' + 1) := by
  have total_rank_sum := h.total_rank_sum
  have le : min d (2 * D.total_rank_sum) + min d' (2 * D'.total_rank_sum) + 1 ≤ d + d' + 1 := by omega
  refine le_trans ?_ (D''.chain_function_is_monotone le _)
  rw [coefficient_extraction_identity_tensor_product_vandermonde_submodule D rfl rfl, coefficient_extraction_identity_tensor_product_vandermonde_submodule D' rfl rfl,
    coefficient_extraction_identity_tensor_product_vandermonde_submodule D'' (m := min d (2 * D.total_rank_sum) + min d' (2 * D'.total_rank_sum)) (N := n + 2 * D.total_rank_sum + (n' + 2 * D'.total_rank_sum)) (by omega)
      (by omega), sub_map_le_iff_le_comap, sub_comap_comap, h.polynomial_product_over_places, ← vandermonde_mul_tensor_decomp (nat_degree_plus_n_bound D n) (nat_degree_plus_n_bound D' n'), ← sub_comap_comap]
  exact (tensorProd_comap_le ..).trans (sub_comap_mono _ (sub_map_le_iff_le_comap.1 (h.depth_height_bound (by omega) (by omega))))

theorem ef {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.make_bound_element (d + 1)).ef p ⊓ (D'.make_bound_element (d' + 1)).ef p ≤ (D''.make_bound_element (d + d' + 1)).ef p := by
  rw [D.bound_element_eval_nonzero_point _ hp, D'.bound_element_eval_nonzero_point _ hp, D''.bound_element_eval_nonzero_point _ hp]
  refine le_trans ?_ (sub_map_mono _ (h.bounded_submodule_family d d' d d'))
  rw [map_map_composition_hahn_series_coefficients_and_embeddings, vandermonde_pair_tensor_identity, ← map_map_composition_hahn_series_coefficients_and_embeddings,
    h.prod.tensorProd_indep_map (D.unit_set_membership_of_bounds h.word _ _).1 (D'.unit_set_membership_of_bounds h.submodule_closure _ _).1]
  exact fun y hy => sub_map_of_linearMap_mem.2 ⟨fun _ => y (), tensor_submodule_membership.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩

theorem borel_step {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.mk_step_function_data.ef p).step a ⊓ (D'.mk_step_function_data.ef p).step b ≤ (D''.mk_step_function_data.ef p).step (a + b) := by
  have bot : ∀ E : matrix_step_function_data_structure M k, (E.make_bound_element 0).ef p = ⊥ := fun E => by rw [E.bound_element_eval_nonzero_point _ hp, E.chain_zero_is_bot, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3]
  simp only [matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects]
  rcases ha : D.top_index a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb : D'.top_index b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.ef hp d d').trans (integral_element_structure.valuation_monotone_in_basis (D''.chain_function_is_monotone ?_) p)
  have ceil := Int.ceil_add_le a b
  have total_rank_sum := h.total_rank_sum
  simp only [matrix_step_function_data_structure.top_index] at ha hb ⊢
  omega

theorem add {p : K × K} (hp : p ≠ 0) : D''.mk_step_function_data.ef p = D.mk_step_function_data.ef p ⊞₂ D'.mk_step_function_data.ef p :=
  (step_function_structure_entropy_decomposition_determinant.binary_op_characterization (h.borel_step hp) (by
    simp only [matrix_step_function_data_structure.euclidean_sequence_length_sum _ hp, h.z, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, Finset.sum_add_distrib, le_refl])).symm
end number_field_setup

end tensor_product_vandermonde_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
