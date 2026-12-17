module

public import Proofs.cross_ratio_symmetry
public import Proofs.lagrange_distance_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

theorem three_point_set_card : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have h : Fintype.card (Option (ZMod p)) = p + 1 := by rw [Fintype.card_option, ZMod.card p]
  exact h

theorem p_ge_two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem exists_third_distinct_point_collinear_betweenness_and_frame_decomposition_2 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have h : ({s, t} : Finset (OnePoint (ZMod p))).card < (Finset.univ : Finset (OnePoint (ZMod p))).card := by
    have := (Fact.out : p.Prime).two_le
    have := Finset.card_le_two (a := s) (b := t)
    rw [Finset.card_univ, three_point_set_card]
    omega
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩

theorem exists_two_distinct_points_from_one (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, ht, -⟩ := exists_third_distinct_point_collinear_betweenness_and_frame_decomposition_2 s s
  obtain ⟨u, hu, hu'⟩ := exists_third_distinct_point_collinear_betweenness_and_frame_decomposition_2 s t
  exact ⟨t, u, ht, hu, hu'⟩

theorem sum_constant_over_one_points (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  rw [Finset.sum_const, Finset.card_univ, three_point_set_card, nsmul_eq_mul]
  push_cast
  rfl

variable {X Y Z L : full_equivalence_data a}

theorem inner_product_symmetry_inner_product_convergence (X Y : full_equivalence_data a) : f_zero_distance X Y = f_zero_distance Y X := dist_symm_normed_cone_structure _ _

theorem bilinear_form_bilinear_collinear_betweenness_and_frame_decomposition_2 (s t : ℝ≥0) (X Y : full_equivalence_data a) : f_zero_distance (s • X) (t • Y) = s * t * f_zero_distance X Y := smul_distance_invariant _ _ _ _

theorem inner_product_smul_left_inner_product_convergence (s : ℝ≥0) (X Y : full_equivalence_data a) : f_zero_distance (s • X) Y = s * f_zero_distance X Y := bregman_smul_left _ _ _

theorem inner_product_smul_right_inner_product_convergence (t : ℝ≥0) (X Y : full_equivalence_data a) : f_zero_distance X (t • Y) = t * f_zero_distance X Y := bregman_smul_right _ _ _

theorem bilinear_form_self_eq_sq (X : full_equivalence_data a) : f_zero_distance X X = norm_from_origin (X.f 0) ^ 2 := inner_self_eq_norm_sq_normed_cone_structure_2 _

theorem cross_eval_same_index (h : all_four_evals_vanish X Y) (s) : inner_product_form (X.midpoint_def s) (Y.midpoint_def s) = f_zero_distance X Y / 2 := by
  classical
  rw [h.point_subspace_pairing_formula, ite_eq_left rfl]

theorem cross_pairing_formula (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) : inner_product_form (X.midpoint_def s) (Y.midpoint_def t) = -f_zero_distance X Y / 2 := by
  classical
  rw [h.point_subspace_pairing_formula, ite_eq_right hst]

theorem norm_at_s_squared_formula (X : full_equivalence_data a) (s) : norm_from_origin (X.midpoint_def s) ^ 2 = f_zero_distance X X / 2 := by
  rw [← inner_self_eq_norm_sq_normed_cone_structure_2, cross_eval_same_index X.equiv_relation_reflexive]

theorem triple_product_same_index_combined_element_construction (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) : sieve_parameter_conditions (Y.midpoint_def s) (Y.midpoint_def t) (X.midpoint_def s) :=
  ((Y.point_subspaces_orthogonal hst).step_decomposition_iff _).1 (h.eval_s_minus_eval_t hst).1

theorem squared_distance_halved_at_midpoint (h : all_four_evals_vanish X Y) (s) :
    dist (X.midpoint_def s) (Y.midpoint_def s) ^ 2 = (f_zero_distance X X + f_zero_distance Y Y - 2 * f_zero_distance X Y) / 2 := by
  rw [dist_sq_formula_geodesic_square_embedding, norm_at_s_squared_formula, norm_at_s_squared_formula, cross_eval_same_index h]
  ring

theorem dist_independent_of_index_bounded_linear_combination_extremality (h : all_four_evals_vanish X Y) (s t) : dist (X.midpoint_def s) (Y.midpoint_def s) = dist (X.midpoint_def t) (Y.midpoint_def t) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, squared_distance_halved_at_midpoint h, squared_distance_halved_at_midpoint h]

variable [Algebra (ZMod p) K]

def approximation_step_frobenius_approximation_convergence (X : full_equivalence_data a) (v : OnePoint K) : M.F := X.midpoint_def (Function.invFun (onepoint_embedding_zmodp_to_k p) v)

theorem eval_at_one_point_roundtrip (X : full_equivalence_data a) (s) : approximation_step_frobenius_approximation_convergence X (onepoint_embedding_zmodp_to_k p s) = X.midpoint_def s := by
  rw [approximation_step_frobenius_approximation_convergence, Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective]

variable [Infinite K] [CharP K p] [PerfectRing K p]

def to_multilinear_map (X : full_equivalence_data a) : linear_recurrence_and_polynomial_bounds p M := limit_under_at_top_construction p (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (approximation_step_frobenius_approximation_convergence X)

def field_extension_degree (X : full_equivalence_data a) (η : linear_recurrence_and_polynomial_bounds p M) : ℝ := transcendental_extension_transcendental_valuation_approximation_2.polynomial_dominates (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (approximation_step_frobenius_approximation_convergence X) η

theorem frame_sum_formula (X : full_equivalence_data a) (η : linear_recurrence_and_polynomial_bounds p M) : field_extension_degree X η = ∑ s, transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (X.midpoint_def s) η - η.sup_value := by
  simp only [field_extension_degree, transcendental_extension_transcendental_valuation_approximation_2.polynomial_dominates, Finset.sum_map, eval_at_one_point_roundtrip]

theorem star_one_evaluation_identity (X : full_equivalence_data a) (t) : (to_multilinear_map X).support_pair t = X.star 1 t := by
  simp only [to_multilinear_map, eval_at_point_probabilistic_independence_bounds, full_equivalence_data.star, evaluate_at_infty, _root_.one_smul]
  rfl

theorem lift_finset_norm_squared_formula (X : full_equivalence_data a) : norm_from_origin (to_multilinear_map X) = X.S := by
  rw [S, ← star_one_evaluation_identity, transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]

theorem pairing_property_of_map (X : full_equivalence_data a) : transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (approximation_step_frobenius_approximation_convergence X) (to_multilinear_map X) := satisfies_admissibility p _ _

theorem defect_le_self_pairing (X : full_equivalence_data a) {η : linear_recurrence_and_polynomial_bounds p M} (h : η.martingale_integrable) : field_extension_degree X η ≤ inner_product_form η (to_multilinear_map X) := (pairing_property_of_map X).le η h

theorem self_equals_S_squared_collinear_betweenness_and_frame_decomposition_2 (X : full_equivalence_data a) : field_extension_degree X (to_multilinear_map X) = X.S ^ 2 := by
  rw [← lift_finset_norm_squared_formula]; exact (pairing_property_of_map X).eq

theorem S_difference_bound_by_distance {R : full_equivalence_data a} (h : all_four_evals_vanish X R) : X.S ^ 2 - R.S ^ 2 - 2 * (field_extension_degree X (to_multilinear_map R) - field_extension_degree R (to_multilinear_map R)) ≤
    2 * ((p + 1) * dist (X.midpoint_def OnePoint.infty) (R.midpoint_def OnePoint.infty)) ^ 2 := by
  have h₁ := ((pairing_property_of_map R).S_difference_bound_by_distance (pairing_property_of_map X)).2
  have h₂ : ∑ v ∈ Finset.univ.map (onepoint_embedding_zmodp_to_k p), dist (approximation_step_frobenius_approximation_convergence R v) (approximation_step_frobenius_approximation_convergence X v) =
      (p + 1) * dist (X.midpoint_def OnePoint.infty) (R.midpoint_def OnePoint.infty) := by
    simp only [Finset.sum_map, eval_at_one_point_roundtrip]
    rw [← sum_constant_over_one_points]
    exact Finset.sum_congr rfl fun s _ => by rw [dist_comm, dist_independent_of_index_bounded_linear_combination_extremality h]
  rwa [h₂, lift_finset_norm_squared_formula, lift_finset_norm_squared_formula] at h₁

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
