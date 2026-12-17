module
public import Proofs.step_projection_volume
public import Proofs.tensor_product_submodule
public import Proofs.hankel_vandermonde_identities
import Proofs.coeff_vector_degree_bound
import Proofs.submodule_rank_reindex
import Proofs.step_function_convolution_3

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace tensor_product_vandermonde_submodule
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem submodule_convolution_bound {U U' u_sub : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ u_sub (i + j)) (e e' n : ℕ) :
    ((singletons_iInf fun i : Fin e => U i).pair_map_from_product (singletons_iInf fun j : Fin e' => U' j)).map (summand_weight K e e' n) ≤
      singletons_iInf fun r : Fin n => u_sub r := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  have key : ∀ q : Fin e × Fin e', (fun _ : Unit => x q) ∈ (u_sub (q.1 + q.2)).1 := fun q =>
    matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (hU _ _) (Submodule.mem_inf.2
      ⟨(pi_mem_iff_forall _ _).1 ((mem_product_submodule_iff.1 hx).1 q.2) q.1, (pi_mem_iff_forall _ _).1 ((mem_product_submodule_iff.1 hx).2 q.1) q.2⟩)
  refine (pi_mem_iff_forall _ _).2 fun r => ?_
  rw [show (fun _ : Unit => multiplicative_action_instance M.W (summand_weight K e e' n) x r) =
      ∑ q, (if (r : ℕ) = q.1 + q.2 then (1 : K) else 0) • fun _ : Unit => x q from
    funext fun u => by simp only [mulVec_apply_x, summand_weight, Finset.sum_apply, Pi.smul_apply]]
  exact Submodule.sum_mem _ fun q _ => by split_ifs with hq <;> simp [hq, key q]

theorem fintype_submodule_property {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 Unit (A j)) :
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 J (singletons_iInf A) := by
  rw [singletons_iInf, ← Finset.inf_univ_eq_iInf]
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.finset_inf_mem _ fun j _ => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ (hA j)

theorem degree_bound_inequality_tensor_product_vandermonde_submodule (D : matrix_step_function_data_structure M k) (n : ℕ) : D.product_degree_multiplicative.natDegree + n < n + 2 * D.is_real_vector + 1 := by
  have : D.product_degree_multiplicative.natDegree ≤ 2 * D.is_real_vector := by
    rw [matrix_step_function_data_structure.product_degree_multiplicative, matrix_step_function_data_structure.is_real_vector, Finset.mul_sum]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound _ _ _)
  omega

theorem degree_decomposition_identity (D : matrix_step_function_data_structure M k) {d n m N : ℕ} (hm : m = min d (2 * D.is_real_vector)) (hN : N = n + 2 * D.is_real_vector) :
    D.full_convolution_bound (d + 1) (n + 1) = (D.shifted_supremum_submodule (m + 1) (N + 1)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations D.product_degree_multiplicative (n + 1) (N + 1)) := by
  subst hm hN
  simp only [matrix_step_function_data_structure.full_convolution_bound]
  rw [show min (d + 1) (2 * D.is_real_vector + 1) = min d (2 * D.is_real_vector) + 1 by omega,
    show n + 1 + 2 * D.is_real_vector = n + 2 * D.is_real_vector + 1 by omega]

private theorem le_bound_three_step_matrix_construction (D : matrix_step_function_data_structure M k) (v : Fin k) (e : ℕ) :
    D.atom_collection e ≤ (singletons_iInf fun j : Fin e => (D.z v).step (D.R v - j)).map (left_J_negation (D.g v) e) :=
  iInf_le (fun w => (singletons_iInf fun j : Fin e => (D.z w).step (D.R w - j)).map (left_J_negation (D.g w) e)) v

private theorem real_value_bound (D : matrix_step_function_data_structure M k) {a : ℝ} {d : ℕ} (h : D.property_R_monotone_with_params a = d + 1) : a ≤ D.is_real_vector - d := by
  have : ⌈a⌉ ≤ (D.is_real_vector : ℤ) - d := by simp only [matrix_step_function_data_structure.property_R_monotone_with_params] at h; omega
  exact (Int.le_ceil a).trans (by exact_mod_cast this)

private theorem submodule_inf_le_convolution (S T : M.Sub Unit) : S ⊓ T ≤ (S.pair_map_from_product T).map (ite_choice K fun _ : Unit => ((), ())) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun u hu => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff.2
    ⟨fun _ => u (), mem_product_submodule_iff.2 ⟨fun _ => (Submodule.mem_inf.1 hu).1, fun _ => (Submodule.mem_inf.1 hu).2⟩, rfl⟩

structure torsion_valuation_setup (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : matrix_step_function_data_structure M k) : Prop where
  prod : tensorProd_indep 𝒰 𝒰'
  word : ∀ v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 Unit ((D.z v).step a)
  submodule_closure : ∀ v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace torsion_valuation_setup
variable {D D' D'' : matrix_step_function_data_structure M k} (h : torsion_valuation_setup 𝒰 𝒰' D D' D'')
include h

theorem is_real_vector : D''.is_real_vector = D.is_real_vector + D'.is_real_vector := by simp only [matrix_step_function_data_structure.is_real_vector, h.R, Finset.sum_add_distrib]

theorem product_degree_multiplicative : D''.product_degree_multiplicative = D.product_degree_multiplicative * D'.product_degree_multiplicative := by
  simp only [matrix_step_function_data_structure.product_degree_multiplicative, h.g', h.g'', h.R, mul_add, pow_add, Finset.prod_mul_distrib]

theorem atom_collection (d d' : ℕ) : ((D.atom_collection (d + 1)).pair_map_from_product (D'.atom_collection (d' + 1))).map (summand_weight K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.atom_collection (d + d' + 1) := by
  refine le_iInf fun v => ?_
  have hU : ∀ i j : ℕ, (D.z v).step ((D.R v : ℝ) - i) ⊓ (D'.z v).step ((D'.R v : ℝ) - j) ≤
      (D''.z v).step ((D''.R v : ℝ) - ((i + j : ℕ) : ℝ)) := fun i j => by
    rw [h.z, h.R]
    exact (step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step _ _ _ _).trans_eq (by congr 1; push_cast; ring)
  refine (sub_map_mono _ (tensorProd_mono (le_bound_three_step_matrix_construction D v _) (h.g' ▸ le_bound_three_step_matrix_construction D' v _))).trans ?_
  rw [← h.prod.prod_sub_map_kronecker_eq (fintype_submodule_property fun j => h.word v _) (fintype_submodule_property fun j => h.submodule_closure v _), sub_map_map_comp,
    vandermonde_tensor_hankel_commutation, ← sub_map_map_comp, h.g'']
  exact sub_map_mono _ (submodule_convolution_bound (U := fun i => (D.z v).step ((D.R v : ℝ) - i))
    (U' := fun j => (D'.z v).step ((D'.R v : ℝ) - j)) (u_sub := fun r => (D''.z v).step ((D''.R v : ℝ) - r)) hU _ _ _)

variable [Infinite K]

theorem shifted_supremum_submodule {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.shifted_supremum_submodule (d + 1) (n + 1)).pair_map_from_product (D'.shifted_supremum_submodule (d' + 1) (n' + 1))).map (summand_weight K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.shifted_supremum_submodule (d + d' + 1) (n + n' + 1) := by
  have hW := (D.unit_step_membership h.word 0 (d + 1)).2
  have hW' := (D'.unit_step_membership h.submodule_closure 0 (d' + 1)).2
  simp only [matrix_step_function_data_structure.shifted_supremum_submodule]
  rw [map_le_iff_le_comap_2]
  refine h.prod.sup_submodule_product_le (fun i => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hW) (fun i => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hW') fun i i' => ?_
  rw [← map_le_iff_le_comap_2, ← h.prod.prod_sub_map_kronecker_eq hW hW', sub_map_map_comp,
    hankel_tensor_commutation (by simp; omega) (by simp; omega), ← sub_map_map_comp, ← pow_add]
  exact (sub_map_mono _ (h.atom_collection d d')).trans (le_iSup_of_le (⟨i + i', by omega⟩ : Fin _) le_rfl)

theorem full_convolution_bound (d d' n n' : ℕ) :
    ((D.full_convolution_bound (d + 1) (n + 1)).pair_map_from_product (D'.full_convolution_bound (d' + 1) (n' + 1))).map (summand_weight K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.full_convolution_bound (d + d' + 1) (n + n' + 1) := by
  have hR := h.is_real_vector
  refine le_trans ?_ (D''.submodule_monotone
    (show min d (2 * D.is_real_vector) + min d' (2 * D'.is_real_vector) + 1 ≤ d + d' + 1 by omega) (n + n' + 1))
  rw [degree_decomposition_identity D rfl rfl, degree_decomposition_identity D' rfl rfl, degree_decomposition_identity D'' (d := min d (2 * D.is_real_vector) + min d' (2 * D'.is_real_vector))
    (n := n + n') (m := min d (2 * D.is_real_vector) + min d' (2 * D'.is_real_vector)) (N := n + 2 * D.is_real_vector + (n' + 2 * D'.is_real_vector))
    (by omega) (by omega)]
  rw [← map_le_iff_le_comap_2, sub_map_map_comp, h.product_degree_multiplicative, ← hankel_tensor_commutation (degree_bound_inequality_tensor_product_vandermonde_submodule D n) (degree_bound_inequality_tensor_product_vandermonde_submodule D' n'), ← sub_map_map_comp]
  exact (sub_map_mono _ ((prod_sub_map_kronecker_le _ _ _ _).trans (tensorProd_mono (map_le_iff_le_comap_2.2 le_rfl) (map_le_iff_le_comap_2.2 le_rfl)))).trans
    (h.shifted_supremum_submodule (by omega) (by omega))

theorem box_sum_over_finite_set {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.make_bound_element (d + 1)).box_sum_over_finite_set p ⊓ (D'.make_bound_element (d' + 1)).box_sum_over_finite_set p ≤ (D''.make_bound_element (d + d' + 1)).box_sum_over_finite_set p := by
  rw [D.div_pow_map_eq_map _ hp, D'.div_pow_map_eq_map _ hp, D''.div_pow_map_eq_map _ hp]
  refine (submodule_inf_le_convolution _ _).trans ?_
  rw [← h.prod.prod_sub_map_kronecker_eq (D.unit_step_membership h.word _ _).1 (D'.unit_step_membership h.submodule_closure _ _).1, sub_map_map_comp, ← pair_hankel_vandermonde_identity,
    ← sub_map_map_comp]
  exact sub_map_mono _ (h.full_convolution_bound d d' d d')

theorem approximate_function {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.prime_power_vanishing.box_sum_over_finite_set p).step a ⊓ (D'.prime_power_vanishing.box_sum_over_finite_set p).step b ≤ (D''.prime_power_vanishing.box_sum_over_finite_set p).step (a + b) := by
  rw [D.step_of_eval_map_decomposition, D'.step_of_eval_map_decomposition]
  rcases h1 : D.property_R_monotone_with_params a with _ | d
  · simp [D.div_pow_map_eq_map 0 hp, D.diag_zero_eq_bot]
  rcases h2 : D'.property_R_monotone_with_params b with _ | d'
  · simp [D'.div_pow_map_eq_map 0 hp, D'.diag_zero_eq_bot]
  have hc : D''.property_R_monotone_with_params ((D''.is_real_vector : ℝ) - d - d') = d + d' + 1 := by
    rw [matrix_step_function_data_structure.property_R_monotone_with_params, show ((D''.is_real_vector : ℝ) - d - d') = (((D''.is_real_vector : ℤ) - d - d' : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine (h.box_sum_over_finite_set hp d d').trans ?_
  rw [← hc, ← D''.step_of_eval_map_decomposition]
  exact (D''.prime_power_vanishing.box_sum_over_finite_set p).anti (by rw [h.is_real_vector]; push_cast; linarith [real_value_bound D h1, real_value_bound D' h2])

theorem add {p : K × K} (hp : p ≠ 0) : D''.prime_power_vanishing.box_sum_over_finite_set p = D.prime_power_vanishing.box_sum_over_finite_set p ⊞₂ D'.prime_power_vanishing.box_sum_over_finite_set p := by
  refine (step_function_structure_entropy_decomposition_determinant.convolution_eq_of_step_bound (h.approximate_function hp) (le_of_eq ?_)).symm
  rw [D''.equals_sum hp, D.equals_sum hp, D'.equals_sum hp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [h.z, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
end torsion_valuation_setup

end tensor_product_vandermonde_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
