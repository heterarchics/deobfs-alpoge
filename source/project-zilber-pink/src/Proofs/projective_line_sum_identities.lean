module
public import Proofs.jordan_block_expansion
import Proofs.sub_unit_predicate_lattice

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace teichmuller_eval_continuity
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem embedding_eval_at_s (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : lift_along_embedding p y (proportional_entries_from p t) = y t :=
  congrArg y (Function.leftInverse_invFun (proportional_entries_from p).injective t)
theorem sum_over_one_point_K_via_embedding (g : OnePoint K → ℝ) : ∑ v ∈ one_point_embedding_finset p K, g v = ∑ t, g (proportional_entries_from p t) :=
  Finset.sum_map _ _ _
theorem one_point_sum_split (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g
theorem sum_const_onepoint_zmod_teichmuller_eval_continuity_3 (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [one_point_sum_split, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
theorem sum_zero_at_one_index (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift (s b : ZMod p) : ∑ a, g s (a + s * b) = ∑ a, g s a :=
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have swap : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, g s (a + s * b) =
      ∑ b : ZMod p, ∑ s : ZMod p, ∑ a : ZMod p, g s (a + s * b) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [Finset.sum_add_distrib, swap, shift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, one_point_sum_split (fun j => ∑ a, g j a)]
  ring

variable [Infinite K]
theorem evaluation_of_mapped_family_is_sum {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_step_function_matrix_step_filtration_foundations (y t) R) (s : OnePoint K) :
    (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p y) R s).step_mean = ∑ t, (y t).step_mean := by
  delta evaluate_at_onepoint
  rw [matrix_step_function_data_structure.equals_sum _ (one_point_coord_nonzero s)]
  delta construct_structured_object_probabilistic_independence_bounds
  rw [Fintype.sum_equiv (one_point_embedding_finset p K).equivFin.symm _ (fun v => (trunc_id_of_bounded R (lift_along_embedding p y v.1)).step_mean)
      fun _ => rfl, Finset.sum_coe_sort (one_point_embedding_finset p K) fun v => (trunc_id_of_bounded R (lift_along_embedding p y v)).step_mean, sum_over_one_point_K_via_embedding]
  exact Finset.sum_congr rfl fun t _ => by rw [embedding_eval_at_s, (hy t).trunc_id_of_bounded]
omit [Infinite K] in
theorem matrix_action_evaluation_equality (b : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : pair_with_step_bound M) (s : OnePoint K) :
    (b.proj_map_x g hg c).step_mean = (b.box_sum_over_finite_set (scaled_y0 s)).step_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps]
  congr 1 with a
  delta step_function_structure_matrix_step_filtration_foundations.proj_map_x step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set
  simp only [step_function_props.step_eval_eq, finite_strict_complete_distance.val_unfold, integral_element_structure.norm_of_eq_step_size _ (one_point_coord_nonzero s), integral_element_structure.swap_image_rank_one hg]
variable (P : integral_data p M)
theorem evaluation_of_P_decomposition_teichmuller_eval_continuity_2 (j : OnePoint (ZMod p)) : (P.eval_fiber_at_infinity j).step_mean = P.c.z.step_mean + ∑ a, (P.z j a).step_mean := by
  have hy (t : OnePoint (ZMod p)) : is_step_function_matrix_step_filtration_foundations (t.elim P.c.z (P.z j)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.c.int | coe a => exact P.int j a
  exact (evaluation_of_mapped_family_is_sum hy OnePoint.infty).trans (one_point_sum_split _)
theorem evaluation_of_P_decomposition_teichmuller_eval_continuity_3 (a b : ZMod p) :
    (P.eval_linear_fiber_at_infinity a b).step_mean = (P.z OnePoint.infty b).step_mean + ∑ s : ZMod p, (P.z s (a + s * b)).step_mean := by
  have hy (t : OnePoint (ZMod p)) : is_step_function_matrix_step_filtration_foundations (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.int _ b | coe s => exact P.int s _
  exact (evaluation_of_mapped_family_is_sum hy OnePoint.infty).trans (one_point_sum_split _)
theorem H_phi_vanishes (j : OnePoint (ZMod p)) : (P.H j).step_mean = P.c.z.step_mean + ∑ a, (P.z j a).step_mean :=
  (matrix_action_evaluation_equality _ _ _ OnePoint.infty).trans (evaluation_of_P_decomposition_teichmuller_eval_continuity_2 P j)
theorem evaluation_of_P_under_rank_bound (hH : ∀ j, is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R)) :
    P.mf_from_embedding_finsupp.step_mean = P.c.z.step_mean + ∑ j, ∑ a, (P.z j a).step_mean := by
  delta integral_data.mf_from_embedding_finsupp
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, evaluation_of_mapped_family_is_sum hH, P.c.weight_inverse_exists.step_mean,
    Finset.sum_congr rfl fun j _ => H_phi_vanishes P j, Finset.sum_add_distrib, sum_const_onepoint_zmod_teichmuller_eval_continuity_3, NNReal.coe_natCast]
  ring
theorem combined_evaluation_identity : ∑ j, (P.eval_fiber_at_infinity j).step_mean + ∑ a, ∑ b, (P.eval_linear_fiber_at_infinity a b).step_mean =
    (p + 1) * (P.c.z.step_mean + ∑ j, ∑ a, (P.z j a).step_mean) := by
  rw [Finset.sum_congr rfl fun j _ => evaluation_of_P_decomposition_teichmuller_eval_continuity_2 P j,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => evaluation_of_P_decomposition_teichmuller_eval_continuity_3 P a b,
    sum_zero_at_one_index fun j a => (P.z j a).step_mean, Finset.sum_add_distrib, sum_const_onepoint_zmod_teichmuller_eval_continuity_3]
  ring

end teichmuller_eval_continuity
end entropy_decomposition_determinant.probabilistic_independence_bounds
