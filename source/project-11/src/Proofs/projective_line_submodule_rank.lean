module

public import Proofs.quadratic_form_coefficients

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

abbrev submodule_from_matrix_and_step_function (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (triangular_index_type q) :=
  submodule_pi_construction q (pair_valuation_existence.bool_injection g fun j => z.step (R - j))

theorem sub_mod_rank_sum_decomposition {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : log_cubed_bound A = ∑ j ∈ Finset.range e, a j) :
    sub_mod_rank A = ∑ j ∈ Finset.range e, (M.top_val - a j) := by
  simp [sub_mod_rank, h, val_top_formula]

theorem sub_formula {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) {q : ℕ}
    (hq : 2 * R ≤ q) : sub_mod_rank (submodule_from_matrix_and_step_function g z R q) = q * linear_function_of_x z R - quadratic_expression_probabilistic_independence_bounds z R := by
  rw [submodule_pi_dim, ← double_sum_step_gaps_formula hz hq]
  refine Finset.sum_congr rfl fun d _ => sub_mod_rank_sum_decomposition ?_
  rw [pair_valuation_existence.bool_injection, cocycle_rotation_degree_bounds.rank_map_eq_rank_of_ker_trivial (cocycle_rotation_degree_bounds.ker_injective_matrix_is_bot (charpoly_det_nonzero hg _)), rank_iSup_family,
    Finset.sum_range fun j => log_cubed_bound (z.step (R - j))]

variable [Infinite K]

theorem sub_sum_minus_infimum_identity {k : ℕ} (D : matrix_step_function_data_structure M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.total_rank_sum ≤ q) :
    ∑ v, sub_mod_rank (submodule_from_matrix_and_step_function (D.g v) (D.z v) (D.R v) q) - sub_mod_rank (⨅ v, submodule_from_matrix_and_step_function (D.g v) (D.z v) (D.R v) q) =
      quadratic_expression_probabilistic_independence_bounds (D.mk_step_function_data.support_pair s) D.total_rank_sum - ∑ v, quadratic_expression_probabilistic_independence_bounds (D.z v) (D.R v) := by
  have hR : ∀ v, 2 * D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁ : sub_mod_rank (⨅ v, submodule_from_matrix_and_step_function (D.g v) (D.z v) (D.R v) q) =
      q * linear_function_of_x (D.mk_step_function_data.support_pair s) D.total_rank_sum - quadratic_expression_probabilistic_independence_bounds (D.mk_step_function_data.support_pair s) D.total_rank_sum := by
    rw [submodule_pi_inf_commute, submodule_pi_dim, ← double_sum_step_gaps_formula (D.stepped_point_is_nonzero hs) hq]
    exact Finset.sum_congr rfl fun d _ => sub_mod_rank_sum_decomposition (D.degree_as_sum_of_steps_step_submodule_rank_defects hs (d + 1))
  have h₂ : linear_function_of_x (D.mk_step_function_data.support_pair s) D.total_rank_sum = ∑ v, linear_function_of_x (D.z v) (D.R v) := by
    simp only [linear_function_of_x, D.euclidean_sequence_length_sum hs, matrix_step_function_data_structure.total_rank_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => sub_formula (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem one_point_zmod_card_projective_line_submodule_rank : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_congr (Equiv.refl (Option (ZMod p)))).trans (by simp)

theorem projective_line_sum_minus_infimum_identity {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_step_function_matrix_step_filtration_foundations (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, sub_mod_rank (submodule_from_matrix_and_step_function (one_point_to_matrix_matrix_step_filtration_foundations (onepoint_embedding_zmodp_to_k p t)) (y t) R q) - sub_mod_rank (⨅ t, submodule_from_matrix_and_step_function (one_point_to_matrix_matrix_step_filtration_foundations (onepoint_embedding_zmodp_to_k p t)) (y t) R q) =
      quadratic_expression_probabilistic_independence_bounds (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, quadratic_expression_probabilistic_independence_bounds (y t) R := by
  let e : OnePoint (ZMod p) ≃ Fin (one_point_embedding_finset p K).card :=
    (Equiv.ofBijective (fun t => (⟨onepoint_embedding_zmodp_to_k p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩ : one_point_embedding_finset p K))
      ⟨fun _ _ h => (onepoint_embedding_zmodp_to_k p).injective (congrArg Subtype.val h), fun v => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 v.2
        exact ⟨t, Subtype.ext ht⟩⟩).trans (one_point_embedding_finset p K).equivFin
  let D := construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p y) R
  have he : ∀ t, ((one_point_embedding_finset p K).equivFin.symm (e t)).1 = onepoint_embedding_zmodp_to_k p t := fun t =>
    congrArg Subtype.val ((one_point_embedding_finset p K).equivFin.symm_apply_apply _)
  have hg : ∀ t, D.g (e t) = one_point_to_matrix_matrix_step_filtration_foundations (onepoint_embedding_zmodp_to_k p t) := fun t => congrArg one_point_to_matrix_matrix_step_filtration_foundations (he t)
  have hz : ∀ t, D.z (e t) = y t := fun t => by
    simp only [D, construct_structured_object_probabilistic_independence_bounds, lift_along_embedding, he, Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective t, (hy t).step_function_truncate]
  have hR : D.total_rank_sum = (p + 1) * R := by
    rw [matrix_step_function_data_structure.total_rank_sum, ← e.sum_comp, ← one_point_zmod_card_projective_line_submodule_rank]
    simp [D, construct_structured_object_probabilistic_independence_bounds]
  have h := sub_sum_minus_infimum_identity D (pair_s_one_ne_zero OnePoint.infty) (hR ▸ hq)
  rw [← e.sum_comp, ← e.sum_comp, ← e.iInf_comp, hR] at h
  simp only [hg, hz, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
