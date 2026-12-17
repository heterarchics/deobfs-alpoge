module
public import Proofs.complexity_bound_helpers
public import Proofs.ramsey_height_bounds
public import Proofs.fast_growing_iterate_bounds

public section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open Polynomial valuation_height_bounds_3.mordell_heights_and_laurent_derivatives valuation_height_bounds_3.heights_valuations_kahler valuation_height_bounds_3.collinear_cospherical_decomposition valuation_height_bounds_3.matrix_filtration_data bounded_height_framework.V.algebraic_independence_bounding

theorem discriminant_of_x2_minus_CX :
    distinct_fiber_points (X ^ 2 - C X : ℚ[X][X]) ![((1 : ℚ), (1 : ℚ)), (4, 2)] := by
  have total_coeff_degree : (X ^ 2 - C X : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  have h_valuation_prop_2 : ∀ x : ℚ, x ≠ 0 → eval_preserves_degree_and_separable (X ^ 2 - C X : ℚ[X][X]) x := fun x hx => by
    have is_unit_preserved_under_ring_map : (X ^ 2 - C X : ℚ[X][X]).map (evalRingHom x) = X ^ 2 - C x := by simp
    rw [eval_preserves_degree_and_separable, is_unit_preserved_under_ring_map, total_coeff_degree]
    exact ⟨natDegree_X_pow_sub_C, separable_X_pow_sub_C x (by norm_num) hx⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨by simp [evalEval_pow, evalEval_C], h_valuation_prop_2 _ (by norm_num)⟩
    · exact ⟨by simp [evalEval_pow, evalEval_C]; norm_num, h_valuation_prop_2 _ (by norm_num)⟩
  · fin_cases i <;> fin_cases j <;> simp_all [evalEval_pow, evalEval_C] <;> norm_num

theorem euclidean_plane_large_set_collinear_or_cospherical.mono {N N' : ℕ} (h : euclidean_plane_large_set_collinear_or_cospherical N) (hN : N ≤ N') :
    euclidean_plane_large_set_collinear_or_cospherical N' := fun S hS hlt =>
  h S hS (lt_of_le_of_lt (by exact_mod_cast hN) hlt)

theorem bounded_points_no_3collinear_no_4cospherical.mono {N N' : ℕ} (h : bounded_points_no_3collinear_no_4cospherical N) (hN : N ≤ N') :
    bounded_points_no_3collinear_no_4cospherical N' := fun S hS h₃ h₄ =>
  (h S hS h₃ h₄).trans (by exact_mod_cast hN)

structure sieve_structure_quadratic_field_height_bounds : Prop where
  lift_to_QD : ∀ B m t R C : ℕ, B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 →
    element_separation_bound (m ^ 2) 2 t R C → sparse_exceptional_set_polynomial B (m ^ 2) (2 * m) R (C + 10)
  triple_poly_exceptional : ∀ B M n R C : ℕ, sparse_exceptional_set_polynomial B M n R C → triple_with_polynomial_bound B n (bound_expression_mrc M R C)
  encard_bound_2 : ∀ n d U : ℕ, encard_bound_for_number_field_extension (4 * (4 * n + 1) ^ 3) d U →
    square_product_set_bound n d (explicit_bound_formula_quadratic_field_height_bounds n U)
  cluster : ∀ B n N N' : ℕ, triple_with_polynomial_bound B n N → square_product_set_bound n 2 N' →
    quadratic_field_solution_bound B (N + 2 * n * (B + N') + 1)
  truncated_pattern_sum : ∀ B : ℕ, squarefree_degree6_root_bound B → collinear_or_cospherical_subset (B + 2)
  half_module : ∀ B N : ℕ, quadratic_field_solution_bound B N → collinear_or_cospherical_subset B → euclidean_plane_large_set_collinear_or_cospherical (B + N + 1)
  holds : ∀ N : ℕ, euclidean_plane_large_set_collinear_or_cospherical N → bounded_points_no_3collinear_no_4cospherical (N + 7)

theorem sieve_structure_quadratic_field_height_bounds.euclidean_plane_collinear_cospherical_from_sieve (h : sieve_structure_quadratic_field_height_bounds) {R C : ℕ → ℕ → ℕ} {U : ℕ → ℕ} {B : ℕ}
    (hE : ∀ M t, 0 < M → element_separation_bound M 2 t (R M t) (C M t))
    (hU : ∀ c, encard_bound_for_number_field_extension c 2 (U c)) (hB : squarefree_degree6_root_bound B) :
    euclidean_plane_large_set_collinear_or_cospherical (auxiliary_complexity_bound R C U B) := by
  have hm : 10200 ≤ offset_bound_quadratic_field_height_bounds (B + 2) := Nat.le_add_left _ _
  have hlt : B + 2 < offset_bound_quadratic_field_height_bounds (B + 2) ^ 2 :=
    lt_of_lt_of_le (by simp [offset_bound_quadratic_field_height_bounds]) (Nat.le_self_pow two_ne_zero _)
  exact h.half_module _ _ (h.cluster _ _ _ _ (h.triple_poly_exceptional _ _ _ _ _ (h.lift_to_QD _ _ _ _ _ hlt hm
    (Nat.le_succ _) (hE _ _ (by omega)))) (h.encard_bound_2 _ _ _ (hU _))) (h.truncated_pattern_sum B hB)

theorem encard_bound_existence_for_field_extension (h : bounded_valuation_count_by_degree) (c d : ℕ) : ∃ U, encard_bound_for_number_field_extension c d U := by
  choose! U hU using fun g (hg : 2 ≤ g) => h g hg d
  refine ⟨∑ g ∈ Finset.range (c + 1), U g, fun F _ _ hF K _ _ hK h₂ hc => ?_⟩
  refine (hU _ h₂ F hF K hK rfl).trans ?_
  exact_mod_cast Finset.single_le_sum (f := U) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))

theorem sieve_structure_quadratic_field_height_bounds.main_theorem_from_growth_bound_hypothesis (h : sieve_structure_quadratic_field_height_bounds) (has_deriv_at_smul_single : eval_bound_existence_quadratic_field_height_bounds_3)
    (aux_poly_bound_hyp : ∀ M d t n C : ℕ, auxiliary_polynomial_evaluation_bound M ((4 * M + 3) * (t + 1)) d t n C →
      element_separation_bound M d t (n + M) (4 * M ^ 2 + C)) : collinear_cospherical_decomposition.main_theorem := by
  intro hP hH hU
  choose n C cost_bound_scaled using fun M t => has_deriv_at_smul_single hP M ((4 * M + 3) * (t + 1)) 2 t
  choose U hU using fun c => encard_bound_existence_for_field_extension hU c 2
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  have key := h.euclidean_plane_collinear_cospherical_from_sieve (fun M t _ => aux_poly_bound_hyp M 2 t _ _ (cost_bound_scaled M t)) hU
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq
  exact ⟨⟨_, key⟩, ⟨_, h.holds _ key⟩⟩

theorem iterate_lower_bound_quadratic_field_height_bounds {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) : composed_bound_via_G G + 7 ≤ G^[90] 0 := by
  have num : ∀ {i n : ℕ}, n ≤ 10 ^ 9 → 3 ≤ i → n ≤ G^[i] 0 := fun hn hi =>
    h.up (hn.trans (h.billion_le_triple_iterate 0)) hi
  have hB : G 7 + 2 ≤ G^[5] 0 := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.apply_G_le_next_iterate (num (by norm_num) le_rfl))
    (num (by norm_num) (by norm_num))
  have hm : offset_bound_quadratic_field_height_bounds (G 7 + 2) ≤ G^[6] 0 := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hB (num (by norm_num) (by norm_num))
  unfold composed_bound_via_G auxiliary_complexity_bound composite_complexity_bound bound_expression_mrc explicit_bound_formula_quadratic_field_height_bounds cardinality_bound_function
    quadratic_in_m_t scaled_quadratic_bound_quadratic_field_height_bounds
  beta_reduce
  generalize offset_bound_quadratic_field_height_bounds (G 7 + 2) = m at hm
  generalize G 7 + 2 = B at hB
  repeat' first
    | (with_reducible apply h.up hm; omega) | (with_reducible apply h.up hB; omega)
    | (apply num <;> omega)
    | with_reducible first | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.apply_G_le_next_iterate

theorem sieve_structure_quadratic_field_height_bounds.monotone_G_dual_geometric_properties (h : sieve_structure_quadratic_field_height_bounds) (aux_poly_bound_hyp : growth_condition_point_existence)
    (h_root_bound_4 : ∀ G : ℕ → ℕ, zero_set_cardinality_bound_heights_valuations_kahler G → squarefree_degree6_root_bound (G 7)) {G : ℕ → ℕ}
    (hG : Monotone G) (hF : degree_constrained_height_bound G) (hD : fiber_count_bound_heights_valuations_kahler G)
    (hP : zero_set_cardinality_bound_heights_valuations_kahler G) :
    euclidean_plane_large_set_collinear_or_cospherical (composed_bound_via_G G) ∧ bounded_points_no_3collinear_no_4cospherical (composed_bound_via_G G + 7) := by
  have key : euclidean_plane_large_set_collinear_or_cospherical (composed_bound_via_G G) :=
    h.euclidean_plane_collinear_cospherical_from_sieve (fun M t hM => aux_poly_bound_hyp G M t hM hF)
      (fun c F _ _ hF K _ _ hK h₂ hc => (hD F K hK h₂).trans
        (by exact_mod_cast hG (by omega))) (h_root_bound_4 G hP)
  exact ⟨key, h.holds _ key⟩

theorem sieve_structure_quadratic_field_height_bounds.lift_G_dual_properties (h : sieve_structure_quadratic_field_height_bounds) (aux_poly_bound_hyp : growth_condition_point_existence)
    (h_root_bound_4 : ∀ G : ℕ → ℕ, zero_set_cardinality_bound_heights_valuations_kahler G → squarefree_degree6_root_bound (G 7)) {G G' : ℕ → ℕ}
    (hL : Lift G G') (hF : degree_constrained_height_bound G) (hD : fiber_count_bound_heights_valuations_kahler G)
    (hP : zero_set_cardinality_bound_heights_valuations_kahler G) :
    collinear_cospherical_decomposition.euclidean_plane_large_set_collinear_or_cospherical (G' 0) ∧ collinear_cospherical_decomposition.bounded_points_no_3collinear_no_4cospherical (G' 0) := by
  obtain ⟨h₁, h₂⟩ := h.monotone_G_dual_geometric_properties aux_poly_bound_hyp h_root_bound_4 hL.1.1 hF hD hP
  have hle := (hL.1.up (iterate_lower_bound_quadratic_field_height_bounds hL.1) (by norm_num)).trans (hL.2 0)
  exact ⟨h₁.mono (by omega), h₂.mono hle⟩

theorem sieve_structure_quadratic_field_height_bounds.main_theorem_32 (h : sieve_structure_quadratic_field_height_bounds) (aux_poly_bound_hyp : growth_condition_point_existence)
    (h_root_bound_4 : ∀ G : ℕ → ℕ, zero_set_cardinality_bound_heights_valuations_kahler G → squarefree_degree6_root_bound (G 7)) :
    collinear_cospherical_decomposition.lift_implies_all_bounds := fun _ _ left_kernel_of_one_minus_eps hF hD hP =>
  h.lift_G_dual_properties aux_poly_bound_hyp h_root_bound_4
    ⟨left_kernel_of_one_minus_eps.1, fun b => (left_kernel_of_one_minus_eps.1.iterate_le_bounded_iterate (left_kernel_of_one_minus_eps.1.iterate_G_sum_bound 99 b |>.trans' (by omega))).trans
      (left_kernel_of_one_minus_eps.2 b)⟩ hF hD hP

end valuation_height_bounds_3.quadratic_field_height_bounds
