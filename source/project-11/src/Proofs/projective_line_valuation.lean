module

public import Proofs.extremal_norm_evaluation
import Proofs.balanced_configuration_pairing
import Proofs.one_point_mobius_interp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X P L : full_equivalence_data a}

private abbrev sl3_generators (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] : Finset (OnePoint K) :=
  Finset.univ.map (onepoint_embedding_zmodp_to_k p)
private abbrev approximation_step_frobenius_approximation_convergence (X : full_equivalence_data a) (v : OnePoint K) : M.F := X.midpoint_def (Function.invFun (onepoint_embedding_zmodp_to_k p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem mem_projective_line (s : OnePoint (ZMod p)) : onepoint_embedding_zmodp_to_k p s ∈ sl3_generators K p := Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem card_minus_two_eq_p_minus_one : ((sl3_generators K p).card : ℝ) = p + 1 := by rw [card_image, Nat.cast_succ]
private theorem X_S_equals_projective_map (X : full_equivalence_data a) : X.S = norm_from_origin (limit_under_at_top_construction p (sl3_generators K p) (approximation_step_frobenius_approximation_convergence X)) := by rw [S_equals, eq_sum_via_invFun]

private theorem existence_of_w_for_L (h : L.is_extremal_condition) :
    ∃ w : linear_recurrence_and_polynomial_bounds p M, dual_vector_structure (sl3_generators K p) (approximation_step_frobenius_approximation_convergence L) (norm_from_origin (L.midpoint_def OnePoint.infty)) w := by
  have star : pairwise_separated_equal_norm (sl3_generators K p) (approximation_step_frobenius_approximation_convergence L) (norm_from_origin (L.midpoint_def OnePoint.infty)) := by
    refine ⟨fun u hu v boolean_component_weight ne => L.point_subspaces_orthogonal ?_, fun _ _ => L.norm_constant_across_indices _ _⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [invFun_of_is_identity, invFun_of_is_identity]
    exact fun e => ne (congrArg _ e)
  refine star.existence_of_w_for_L ?_ ?_
  · have := (Fact.out : p.Prime).two_le
    rw [card_image]
    omega
  · rw [← X_S_equals_projective_map, (S_eq_bound_iff L).1 h, card_minus_two_eq_p_minus_one]
    exact le_of_eq (by ring)

variable [IsAlgClosed K] (hM : M.top_val = 1)
include hM
private theorem existence_of_distance_and_phi_combined_element_construction_2 (h : good_pair_structure_bounded_linear_combination_extremality X P) : ∃ (d : ℝ) (φ : linear_recurrence_and_polynomial_bounds p M),
    balanced_configuration (sl3_generators K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • approximation_step_frobenius_approximation_convergence P v) (approximation_step_frobenius_approximation_convergence X) d φ := by
  have aeval_intertwining := h.lift_to_non_T_sigma.scaled_trivial_S_zero hM
  rw [X_S_equals_projective_map] at aeval_intertwining
  simp only [← eval_smul_distrib]
  refine ⟨_, existence_of_balanced_configuration (by simp [three_point_set_card]) aeval_intertwining (fun _ _ => dist_independent_of_index_bounded_linear_combination_extremality _ _ _ OnePoint.infty) ?_⟩
  have h₂ := normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure ((p : ℝ≥0) + 1) (X.midpoint_def OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • P.midpoint_def OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rw [← X_S_equals_projective_map, h.eq, distance_p1X_2L, h₂, card_minus_two_eq_p_minus_one, eval_smul_distrib, dist_comm]

theorem negative_cross_ratio_bound (h : good_pair_structure_bounded_linear_combination_extremality X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -inner_product_form (X.midpoint_def u) (P.midpoint_def s ⊞₂ X.midpoint_def t) ≤ (f_zero_distance P X - f_zero_distance X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := existence_of_distance_and_phi_combined_element_construction_2 hM h
  obtain ⟨w, hw⟩ := existence_of_w_for_L h.lift_to_non_T_sigma
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key := hφ.digit_value hw (fun _ _ => P.norm_constant_across_indices _ _) (fun _ _ => X.norm_at_s_squared_formula _)
    (fun _ _ => h.compat.symm.inner_product_halved _) (by rw [card_minus_two_eq_p_minus_one]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (mem_projective_line s) (mem_projective_line t) (mem_projective_line u)
    ((onepoint_embedding_zmodp_to_k p).injective.ne hst)
  simp only [approximation_step_frobenius_approximation_convergence, invFun_of_is_identity] at key
  rw [f_zero_distance, f_zero_distance, inner_self_eq_norm_sq_normed_cone_structure_2]
  linarith

theorem negative_cross_ratio_bound_scaled (h : good_pair_structure_bounded_linear_combination_extremality X ((p : ℝ≥0) • L)) (hc : all_four_evals_vanish L X) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -inner_product_form (L.midpoint_def u) (X.midpoint_def s ⊞₂ L.midpoint_def t) ≤ (f_zero_distance X L - f_zero_distance L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := existence_of_distance_and_phi_combined_element_construction_2 hM h
  obtain ⟨w, hw⟩ := existence_of_w_for_L ((scalar_mul_iff_property hM).1 h.lift_to_non_T_sigma)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [eval_smul_distrib, ← mul_smul] at hφ
  have key := hφ.quadratic_integral_bound hw (fun _ _ => L.norm_constant_across_indices _ _) (fun _ _ => X.norm_at_s_squared_formula _)
    (fun _ _ => hc.inner_product_halved _) (by rw [card_minus_two_eq_p_minus_one]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (mem_projective_line s) (mem_projective_line t) (mem_projective_line u)
    ((onepoint_embedding_zmodp_to_k p).injective.ne hst)
  simp only [approximation_step_frobenius_approximation_convergence, invFun_of_is_identity] at key
  rw [norm_at_s_squared_formula] at key
  rw [f_zero_distance, f_zero_distance, inner_self_eq_norm_sq_normed_cone_structure_2, dist_symm_normed_cone_structure (X.f 0)]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
