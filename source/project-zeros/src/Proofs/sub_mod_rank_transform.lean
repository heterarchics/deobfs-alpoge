module
public import Proofs.hermite_quadratic_form

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

abbrev submodule_from_matrix_and_step_function (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (triangular_index_type q) :=
  submodule_pi_construction q (pair_valuation_existence.bool_injection g fun j => z.step (R - j))

theorem sub_complement_sum {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : is_pow_of_succ A = ∑ j ∈ Finset.range e, a j) :
    sub_mod_rank A = ∑ j ∈ Finset.range e, (M.top_val - a j) := by
  rw [sub_mod_rank, h, rank_top_formula, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem transform_formula {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) {q : ℕ}
    (hq : 2 * R ≤ q) : sub_mod_rank (submodule_from_matrix_and_step_function g z R q) = q * linear_function_of_x z R - quadratic_expression_probabilistic_independence_bounds z R := by
  refine (sum_decomposition_projective_line_submodule_rank _ _).trans ((Finset.sum_congr rfl fun d _ => sub_complement_sum ?_).trans (double_sum_step_identity hz hq))
  rw [pair_valuation_existence.bool_injection, cocycle_rotation_degree_bounds.rank_map_of_ker_trivial (cocycle_rotation_degree_bounds.ker_invertible_matrix_trivial (matrix_map_det_nonzero hg _)), card_pi_unit_eq_sum,
    Fin.sum_univ_eq_sum_range (fun j => is_pow_of_succ (z.step (R - j)))]

variable [Infinite K]

theorem sum_minus_inf_transform_identity {k : ℕ} (D : matrix_step_function_data_structure M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.total_rank_sum ≤ q) :
    ∑ v, sub_mod_rank (submodule_from_matrix_and_step_function (D.g v) (D.z v) (D.R v) q) - sub_mod_rank (⨅ v, submodule_from_matrix_and_step_function (D.g v) (D.z v) (D.R v) q) =
      quadratic_expression_probabilistic_independence_bounds (D.mk_step_function_data.support_pair s) D.total_rank_sum - ∑ v, quadratic_expression_probabilistic_independence_bounds (D.z v) (D.R v) := by
  have hR v : 2 * D.R v ≤ q :=
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (by simp) (Finset.mem_univ v))).trans hq
  rw [Finset.sum_congr rfl fun v _ => transform_formula (D.det v) (D.int v) (hR v), inf_commutes, sum_decomposition_projective_line_submodule_rank]
  simp only [show ∀ e, (⨅ v, pair_valuation_existence.bool_injection (D.g v) (fun j => (D.z v).step (D.R v - j)) e) = D.step_infimum_submodule e from fun _ => rfl]
  rw [Finset.sum_congr rfl fun d _ => sub_complement_sum (D.bound_as_sum_of_steps hs (d + 1)), double_sum_step_identity (D.bound_at_infinity hs) hq]
  rw [show linear_function_of_x (D.mk_step_function_data.support_pair s) D.total_rank_sum = ∑ v, linear_function_of_x (D.z v) (D.R v) by simp only [linear_function_of_x, D.equals_sum hs, matrix_step_function_data_structure.total_rank_sum,
    Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_mul], Finset.sum_sub_distrib, Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_one_point_zmod_eq_p_plus_one : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem sum_minus_infimum_identity_bounded_step_functions {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_step_function_matrix_step_filtration_foundations (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, sub_mod_rank (submodule_from_matrix_and_step_function (matrix_from_fin3 (onepoint_embedding_zmodp_to_k p t)) (y t) R q) - sub_mod_rank (⨅ t, submodule_from_matrix_and_step_function (matrix_from_fin3 (onepoint_embedding_zmodp_to_k p t)) (y t) R q) =
      quadratic_expression_probabilistic_independence_bounds (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, quadratic_expression_probabilistic_independence_bounds (y t) R := by
  classical
  let σ : OnePoint (ZMod p) ≃ ↥(one_point_embedding_finset p K) := Equiv.ofBijective
    (fun t => ⟨onepoint_embedding_zmodp_to_k p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩)
    ⟨fun t t' h => (onepoint_embedding_zmodp_to_k p).injective (congrArg Subtype.val h), fun w => by
      obtain ⟨t, -, ht⟩ := Finset.mem_map.1 w.2
      exact ⟨t, Subtype.ext ht⟩⟩
  let e : Fin (one_point_embedding_finset p K).card ≃ OnePoint (ZMod p) := (one_point_embedding_finset p K).equivFin.symm.trans σ.symm
  have he v : ((one_point_embedding_finset p K).equivFin.symm v).1 = onepoint_embedding_zmodp_to_k p (e v) := (congrArg Subtype.val (σ.apply_symm_apply _)).symm
  set D := construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p y) R with hD
  have hg v : D.g v = matrix_from_fin3 (onepoint_embedding_zmodp_to_k p (e v)) := by simp only [D, construct_structured_object_probabilistic_independence_bounds, he]
  have hz v : D.z v = y (e v) := by
    simp only [D, construct_structured_object_probabilistic_independence_bounds, he, lift_along_embedding, Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective (e v), (hy (e v)).trunc_id_of_bounded]
  have hR v : D.R v = R := rfl
  have h_matrix_eq : D.total_rank_sum = (p + 1) * R := by
    change ∑ _ : Fin (one_point_embedding_finset p K).card, R = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_point_embedding_finset, Finset.card_map, Finset.card_univ,
      card_one_point_zmod_eq_p_plus_one]
  have key := sum_minus_inf_transform_identity D (one_point_coord_nonzero (OnePoint.infty : OnePoint K)) (q := q) (by rw [h_matrix_eq]; exact hq)
  simp only [hg, hz, hR, h_matrix_eq] at key
  rw [evaluate_at_onepoint, ← hD]
  convert key using 2 <;> try exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · exact congrArg sub_mod_rank (e.iInf_comp (g := fun t => submodule_from_matrix_and_step_function (matrix_from_fin3 (onepoint_embedding_zmodp_to_k p t)) (y t) R q)).symm
  · push_cast; ring

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
