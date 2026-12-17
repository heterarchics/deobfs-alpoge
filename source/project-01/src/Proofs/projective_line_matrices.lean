module

public import Proofs.step_filtration_projection
public import Proofs.finsupp_antidiag_monomial_decomposition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace step_filtration_projection
open matrix_step_filtration_foundations matrix_step_filtration_foundations.step_filtration_projection matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance poly3
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem cardinality_of_projective_line : (one_point_embedding_finset p K).card = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [one_point_embedding_finset, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]

theorem weight_of_section_is_linear (z : OnePoint K → M.F) (R : ℕ) : (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) z R).is_real_vector = (p + 1) * R := by
  simp [matrix_step_function_data_structure.is_real_vector, construct_structured_object_probabilistic_independence_bounds, cardinality_of_projective_line]

theorem section_index_decomposition {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_step_function_matrix_step_filtration_foundations (y t) R) (v : Fin (one_point_embedding_finset p K).card) :
    ∃ t, (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p y) R).g v = one_point_to_matrix_matrix_step_filtration_foundations (ratio_in_field p t) ∧
      (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((one_point_embedding_finset p K).equivFin.symm v).2
  refine ⟨t, congrArg one_point_to_matrix_matrix_step_filtration_foundations ht.symm, ?_⟩
  change step_function_truncate R (y (Function.invFun (ratio_in_field p) ((one_point_embedding_finset p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (ratio_in_field p).injective, (hy t).step_function_truncate]

variable (K) in
def one_point_matrix_projective_line_weight_bounds (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def shear_map (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem one_point_matrix_invertible (j : OnePoint (ZMod p)) : (one_point_matrix_projective_line_weight_bounds K j).det ≠ 0 := by
  cases j <;> simp [one_point_matrix_projective_line_weight_bounds]

theorem extended_matrix_invertible (j : OnePoint (ZMod p)) (a : ZMod p) : (jordan_block_3x3 (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [jordan_block_3x3, Matrix.det_fin_three]

theorem extended_matrix_first_column (j : OnePoint (ZMod p)) (a : ZMod p) : jordan_block_3x3 (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [jordan_block_3x3]

theorem extended_matrix_factorization (j : OnePoint (ZMod p)) (a : ZMod p) :
    jordan_block_3x3 (K := K) p j a = shear_map (algebraMap _ K a) * jordan_block_3x3 p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [jordan_block_3x3, shear_map, Matrix.mul_apply, Fin.sum_univ_three]

theorem conjugation_relation_matrices (j : OnePoint (ZMod p)) :
    submatrix_block_form (jordan_block_3x3 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (one_point_matrix_projective_line_weight_bounds K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [jordan_block_3x3, one_point_matrix_projective_line_weight_bounds, Equiv.swap_apply_def]

theorem matrix_swap_det_eq_neg_one (a : K) : submatrix_block_form (shear_map a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [shear_map, Equiv.swap_apply_def]

theorem inverse_transform_roundtrip {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : spanning_communicator_condition n → M.W) :
    H_det_one M.W (matrix_to_mv_poly_matrix g⁻¹ n) (H_det_one M.W (matrix_to_mv_poly_matrix g n) y) = y := by
  rw [matrix_apply_mul, ← coeff_mul_decomposition, Matrix.mul_nonsing_inv g hg.isUnit, identity_matrix_coeff_is_one, mulVec_one_x]

variable (P : integral_data p M) {n : ℕ}

theorem mem_submodule_iff_fixed {x : spanning_communicator_condition n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : spanning_communicator_condition n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (sub_matrix_from_step (jordan_block_3x3 p j a) (P.z j a) P.c.R n).1 := by
  rw [integral_data.E, mem_submodule_inf_iff, sub_matrix_from_step, identity_matrix_coeff_is_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, pi_sub_mem_iff]
  simp only [cocycle_rotation_degree_bounds.mem_iInf_iff_forall_mem]

def parametrized_family_existence (n i : ℕ) : M.Sub (spanning_communicator_condition n) :=
  P.E n ⊓ singletons_iInf fun m : spanning_communicator_condition n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)

theorem step_membership_from_subspace {i : ℕ} {j : OnePoint (ZMod p)} {y : spanning_communicator_condition n → M.W}
    (hy : H_det_one M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y ∈ (parametrized_family_existence P n i).1) (m : spanning_communicator_condition n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hm : m.1 1 ≤ n := by have := perm_sum_eq_n_linear_form_product_coefficients_2 1 m; simp at this; omega
  have hd : n - m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := slice_surjective_onto (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have : y ∘ slice (Equiv.swap 1 2) hd ∈
      (singletons_iInf fun _ => P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
    refine invertible_matrix_span_membership (charpoly_det_nonzero (one_point_matrix_invertible j) _) ?_
    rw [← (conjugation_relation_matrices j).slice_compatibility_block_matrix hd]
    refine (pi_sub_mem_iff _ _).2 fun r => ?_
    have e : (slice (finRotate 3) hd r).1 0 = m.1 1 := (slice_at_sigma_two (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (pi_sub_mem_iff _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (pi_sub_mem_iff _ _).1 this r

abbrev star (j : OnePoint (ZMod p)) : matrix_step_function_data_structure M (one_point_embedding_finset p K).card := construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_fiber_function P.c.z P.z j) P.c.R

theorem slice_in_star {j : OnePoint (ZMod p)} {y : spanning_communicator_condition n → M.W}
    (hy : H_det_one M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    H_det_one M.W (left_J_negation (one_point_to_matrix_matrix_step_filtration_foundations (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).atom_collection (d + 1)).1 := by
  refine cocycle_rotation_degree_bounds.mem_iInf_iff_forall_mem.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := section_index_decomposition (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (pair_valuation_existence.bool_injection ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R - r)) (d + 1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (pi_sub_mem_iff _ _).2 fun r => ?_, rfl⟩
    have hy' : H_det_one M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y ∈ (parametrized_family_existence P n 0).1 :=
      ⟨hy, (pi_sub_mem_iff _ _).2 fun m => by simpa using ((mem_submodule_iff_fixed P).1 hy).1 m⟩
    have e : (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_at_sigma_zero (Equiv.swap 0 1) hd r
    simpa [e] using step_membership_from_subspace P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((mem_submodule_iff_fixed P).1 hy).2 j a
    rw [extended_matrix_factorization, coeff_mul_decomposition, action_mul] at e
    obtain rfl : H_det_one M.W (matrix_to_mv_poly_matrix (shear_map (algebraMap _ K a)) n) y' = y := by
      rw [← inverse_transform_roundtrip (extended_matrix_invertible j 0) y, ← e, inverse_transform_roundtrip (extended_matrix_invertible j 0)]
    rw [(matrix_swap_det_eq_neg_one _).slice_compatibility_block_matrix hd, matrix_apply_mul, ← charpoly_mul_reversal]
    refine column_proportional_rank_inequality (c := -1) (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero) ?_
      (fun r r' h => step_function_structure_entropy_decomposition_determinant.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (pi_sub_mem_iff _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [one_point_to_matrix_matrix_step_filtration_foundations, ratio_in_field, Matrix.mul_apply, Fin.sum_univ_two]
    · have e : (slice 1 hd r).1 0 = r := slice_at_sigma_zero 1 hd r
      simpa [e] using (pi_sub_mem_iff _ _).1 hy' (slice 1 hd r)

variable [Infinite K]

theorem H_step_eq_star_composition (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).make_bound_element ((star P j).top_index a)).proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations OnePoint.infty) P.c := rfl

theorem height_bound_one_point (j : OnePoint (ZMod p)) : is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R) := by
  have hg : (one_point_to_matrix_matrix_step_filtration_foundations (K := K) OnePoint.infty).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
  rw [← weight_of_section_is_linear (K := K) (lift_fiber_function P.c.z P.z j)]
  refine ⟨fun a => by simp only [H_step_eq_star_composition, matrix_step_function_data_structure.top_index, Int.ceil_intCast], ?_, ?_⟩
  · have : (star P j).make_bound_element ((star P j).top_index (-(star P j).is_real_vector)) = integral_element_structure.const ⊤ := integral_element_structure.ext (funext fun e =>
      (matrix_step_function_data_structure.chain_large_is_top _ (by rw [matrix_step_function_data_structure.top_index, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (integral_element_structure.const_top_eval e).symm)
    rw [H_step_eq_star_composition, this, integral_element_structure.const_lattice_transform hg, pair_with_step_bound.pair_filter_map_top_is_top]
  · have h₀ : (star P j).top_index ((star P j).is_real_vector + 1) = 0 := by
      rw [matrix_step_function_data_structure.top_index, Int.ceil_add_one, Int.ceil_natCast]; omega
    have : (star P j).make_bound_element 0 = integral_element_structure.const ⊥ :=
      integral_element_structure.ext (funext fun e => (matrix_step_function_data_structure.chain_zero_is_bot _ e).trans (integral_element_structure.const_bot_eval e).symm)
    rw [H_step_eq_star_composition, h₀, this, integral_element_structure.const_lattice_transform hg, pair_with_step_bound.comap_bot_is_bot]

theorem step_membership_from_subspace_pi {j : OnePoint (ZMod p)} {y : spanning_communicator_condition n → M.W} {m : spanning_communicator_condition n}
    (hy : H_det_one M.W (matrix_to_mv_poly_matrix (jordan_block_3x3 (K := K) p j 0) n) y ∈ (parametrized_family_existence P n (m.1 1)).1) {π}
    (hπ : projection_structure_step_filtration_projection P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hm := perm_sum_eq_n_linear_form_product_coefficients_2 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd : m.1 1 + m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := slice_surjective_onto (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e : ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_at_sigma_zero (Equiv.swap 0 1) hd
  have hi' : m.1 1 = i := by rw [← e, hi]
  have idx : (star P j).top_index (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 1 + m.1 0 + 1 := by
    rw [matrix_step_function_data_structure.top_index, Int.ceil_sub_natCast, Int.ceil_natCast, weight_of_section_is_linear]
    omega
  rw [H_step_eq_star_composition, idx]
  have := projection_structure_step_filtration_projection.projection_preserves_basis_element P.c (𝔟 := (star P j).make_bound_element _) (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero)
    ((star P j).single_lower_le_upper_bound le_rfl (slice_in_star P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using step_membership_from_subspace P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this

end step_filtration_projection
end entropy_decomposition_determinant.probabilistic_independence_bounds
