module

public import Proofs.projective_line_matrices

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace step_filtration_projection
open matrix_step_filtration_foundations matrix_step_filtration_foundations.step_filtration_projection matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance poly3 normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : integral_data p M) {n : ℕ}

theorem energy_bound_by_weight : P.E n ≤ parametrized_family_existence P n 0 := fun _ hx =>
  ⟨hx, (pi_sub_mem_iff _ _).2 fun m => by simpa using ((mem_submodule_iff_fixed P).1 hx).1 m⟩

theorem weight_support_vanishing {x : spanning_communicator_condition n → M.W} (hx : x ∈ (parametrized_family_existence P n (n + 1)).1) {m : spanning_communicator_condition n} (hm : m.1 0 = 0) :
    x m = 0 := by
  have := (pi_sub_mem_iff _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (mem_submodule_bot_iff.1 this) ()

theorem weight_base_case : parametrized_family_existence P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => mem_submodule_bot_iff.2 <| funext fun m =>
  weight_support_vanishing P hx (by have := perm_sum_eq_n_linear_form_product_coefficients_2 1 m; simp only [Equiv.Perm.one_apply] at this; omega)

theorem weight_restriction_under_matrix {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : spanning_communicator_condition (n + 1) → M.W} (hx : x ∈ (sub_matrix_from_step g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (sub_matrix_from_step g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := sum_reduction_via_up hinv h₀
  rw [inverse_transform_roundtrip hg] at e
  refine ⟨y ∘ up 1, (pi_sub_mem_iff _ _).2 fun m => ?_, ?_⟩
  · simpa [up_component_formula] using (pi_sub_mem_iff _ _).1 hy (up 1 m)
  · rw [e, matrix_apply_mul, ← coeff_mul_decomposition, Matrix.nonsing_inv_mul g hg.isUnit, identity_matrix_coeff_is_one, mulVec_one_x]

theorem eval_le_degree_n_plus_one : r_log_bound (parametrized_family_existence P (n + 1) (n + 2)) ≤ r_log_bound (P.E n) := by
  have ker : parametrized_family_existence P (n + 1) (n + 2) ⊓ reindex_T (if_then_pick K (up 0)) (⊥ : M.Sub (spanning_communicator_condition n)) = ⊥ :=
    le_bot_iff.1 fun x hx => mem_submodule_bot_iff.2 <| funext fun m => by
      by_cases hm : m.1 0 = 0
      · exact weight_support_vanishing P hx.1 hm
      · obtain ⟨m', rfl⟩ := up_surjective_onto_divisible hm
        exact congrFun (mem_submodule_bot_iff.1 (sub_comap_of_linearMap_mem.1 hx.2)) m'
  rw [entropy_map_add_comap (if_then_pick K (up 0 : spanning_communicator_condition n → _)), ker, val_bot_eq_zero_matroid_filtration_valuation, add_zero]
  refine rank_mono_2 fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := sub_map_of_linearMap_mem.1 hy
  refine (mem_submodule_iff_fixed P).2 ⟨fun m => ?_, fun j a => weight_restriction_under_matrix (extended_matrix_invertible j a) (extended_matrix_first_column j a)
    (((mem_submodule_iff_fixed P).1 hx.1).2 j a) fun _ => weight_support_vanishing P hx⟩
  have hm : m.1 0 < n + 1 := by have := perm_sum_eq_n_linear_form_product_coefficients_2 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [up_component_formula, hm, ← sub_sub] using (pi_sub_mem_iff _ _).1 hx.2 (up 0 m)

def swap_2 {k : ℕ} (D : matrix_step_function_data_structure M k) : matrix_step_function_data_structure M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  reduced_matrix_construction v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.reduced_matrix_construction h
  z := D.z
  R := D.R
  int := D.int

variable [Infinite K]

def span_single : matrix_step_function_data_structure M (one_point_embedding_finset p K).card := swap_2 (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p P.H) ((p + 1) * P.c.R))

theorem eval_at_infinity_eq : (span_single P).horner_eval.ef (1, 0) = evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  simpa [evaluate_at_onepoint, scaled_y0] using step_transform_by_invertible_matrix _ (span_single P) !![1, 0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)

theorem formula_projective_line_weight_bounds : (span_single P).is_real_vector = (p + 1) * ((p + 1) * P.c.R) := weight_of_section_is_linear (lift_along_embedding p P.H) ((p + 1) * P.c.R)

theorem exists_scalar_and_z (v : Fin (one_point_embedding_finset p K).card) :
    ∃ j, ∃ c : K, one_point_matrix_projective_line_weight_bounds K j 0 = c • (span_single P).g v 0 ∧ (span_single P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := section_index_decomposition (height_bound_one_point P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [span_single, swap_2]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [one_point_matrix_projective_line_weight_bounds, one_point_to_matrix_matrix_step_filtration_foundations, ratio_in_field, Algebra.algebraMap_eq_smul_one]

theorem slice_in {i : ℕ} (hi : i ≤ n) {x : spanning_communicator_condition n → M.W} (hx : x ∈ (parametrized_family_existence P n i).1) {π}
    (hπ : projection_structure_step_filtration_projection P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (iterated_power_tower_bounded_height_finiteness (span_single P) (step_intersection P.c (P.c.R - i)) i (n - i + 1)).1 := by
  refine filtered_submodule_membership_step_filtration_projection _ ((pi_sub_mem_iff _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := exists_scalar_and_z P v
  obtain ⟨y, -, rfl⟩ := ((mem_submodule_iff_fixed P).1 hx.1).2 j 0
  refine column_proportional_rank_inequality ((span_single P).det v) hg
    (fun r r' h => step_function_structure_entropy_decomposition_determinant.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (pi_sub_mem_iff _ _).2 fun r => ?_, ?_⟩
  · have e₀ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := slice_at_sigma_zero (Equiv.swap 1 2) _ r
    have e₁ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (slice_at_sigma_two (Equiv.swap 1 2) _ r).trans (by omega)
    have := step_membership_from_subspace_pi P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [matroid_structure_entropy_decomposition_determinant_2.end_commutes_with_matrix_linear_combination]
    exact funext fun r => congrArg π (congrFun ((conjugation_relation_matrices j).slice_compatibility_block_matrix (Nat.sub_le n i) y).symm r)

theorem eval_subadditive_bound {i : ℕ} (hi : i ≤ n) : r_log_bound (parametrized_family_existence P n i) ≤ r_log_bound (parametrized_family_existence P n (i + 1)) +
    r_log_bound (iterated_power_tower_bounded_height_finiteness (span_single P) (step_intersection P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := projection_exists P.c (P.c.R - i)
  have e : ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (slice_at_sigma_two (finRotate 3) _ r).trans (by omega)
  refine (rank_subadditivity_under_map (if_then_pick K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := iterated_power_tower_bounded_height_finiteness (span_single P) (step_intersection P.c (P.c.R - i)) i (n - i + 1))
    (Z := singletons_iInf fun _ => P.c.z.step ((P.c.R - i : ℤ) + 1)) fun _ hy => ?_).trans
    (add_le_add (rank_mono_2 fun x hx => ⟨hx.1.1, (pi_sub_mem_iff _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := sub_map_of_linearMap_mem.1 hy
    refine submodule_sup_mem_iff.2 ⟨_, slice_in P hi hx hπ, fun r => _ - π _, (pi_sub_mem_iff _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (pi_sub_mem_iff _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm : m.1 0 = i
    · obtain ⟨r, rfl⟩ := slice_surjective_onto (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (pi_sub_mem_iff _ _).1 (sub_comap_of_linearMap_mem.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (pi_sub_mem_iff _ _).1 hx.1.2 m

theorem ratio_bound_at_origin :
    is_step_function_matrix_step_filtration_foundations (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  rw [← eval_at_infinity_eq, ← formula_projective_line_weight_bounds]
  exact (span_single P).ratio_bound_at_origin (by simp)

theorem step_infimum_bound (i r : ℕ) :
    step_intersection P.c (P.c.R - i) ⊓ ((span_single P).horner_eval.ef (1, 0)).step ((span_single P).is_real_vector - ((one_point_embedding_finset p K).card * i + r : ℕ)) ≤
      P.V_sum.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [formula_projective_line_weight_bounds, eval_at_infinity_eq, cardinality_of_projective_line]
  refine le_trans (inf_le_inf_left _ (step_function_structure_entropy_decomposition_determinant.anti _ (le_of_eq ?_))) ((step_intersection_shift_bound P.c (ratio_bound_at_origin P)
    (Fact.out : p.Prime).ne_zero _ ((p + 1) * ((p + 1) * P.c.R) - ((p + 1) * i + r))).trans (step_function_structure_entropy_decomposition_determinant.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring

theorem eval_P_E_n_bound (n : ℕ) : r_log_bound (P.E n) ≤ r_log_bound (parametrized_family_existence P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), r_log_bound (P.V_sum.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    step_intersection P.c (P.c.R - i) ⊓ ((span_single P).horner_eval.ef (1, 0)).step ((span_single P).is_real_vector - ((one_point_embedding_finset p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, r_log_bound (P.E n) ≤ r_log_bound (parametrized_family_existence P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), r_log_bound (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using rank_mono_2 (energy_bound_by_weight P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), eval_subadditive_bound P (n := n) (i := N) (by omega),
        step_bound_via_filtration (span_single P) (step_intersection P.c (P.c.R - N)) N (p := (1, 0)) (by simp) (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => r_log_bound (Y i r)]
  refine Finset.sum_le_sum fun d _ => sum_of_submodule_dims_bound P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using step_infimum_bound P i (d - i)

end step_filtration_projection
end entropy_decomposition_determinant.probabilistic_independence_bounds
