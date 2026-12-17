module
public import Proofs.weight_function_validity
public import Proofs.orthogonal_lift_decomposition_2
public import Proofs.frobenius_sum_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)}

theorem cone_eval_eq_zero_of_parallel {n n' z : M.F} (h : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' z) (h₁ : 0 ≤ fin_sum_inclusion z n) (h₂ : 0 ≤ fin_sum_inclusion z n') :
    fin_sum_inclusion z n = 0 := by
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at h; linarith

theorem cone_parallel_add {n n' x y : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hx : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' x) (hy : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' y) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (x ⊞₂ y) := by
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at *
  have h0 : n ⊞₂ n' = 0 := hn
  have h1 := additive_pairing (x ⊞₂ y) n n'
  rw [h0, inner_zero_right_normed_cone_structure_3] at h1
  have h2 := additive_pairing n x y
  have h3 := additive_pairing n' x y
  rw [hermitian_trace_form_symmetric n x, hermitian_trace_form_symmetric n y, hermitian_trace_form_symmetric n (x ⊞₂ y)] at h2
  rw [hermitian_trace_form_symmetric n' x, hermitian_trace_form_symmetric n' y, hermitian_trace_form_symmetric n' (x ⊞₂ y)] at h3
  linarith

theorem cone_parallel_smul {n n' x : M.F} (hx : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' x) (a : ℝ≥0) : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (a • x) := by
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at *
  rw [inner_smul_left_nnreal, inner_smul_left_nnreal, ← mul_add, hx, mul_zero]


section integral_data
variable (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) {y : M.F}
include hγ

theorem onepoint_ne_exists (s : OnePoint (ZMod p)) : ∃ t : OnePoint (ZMod p), t ≠ s := by
  by_cases hs : s = OnePoint.infty
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, Ne.symm hs⟩

theorem cone_distinct_points_parallel {s t : OnePoint (ZMod p)} (h : t ≠ s) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (linear_combination_of_evaluations B γ s) (hyp B γ t) :=
  B.weight_inverse_exists hγ (one_point_pairing_finite_support t) (pairing_cross_nonzero h)

theorem transcendence_setup_transcendence_approximation_main.cone_hyperplane_eval_zero (hy : transcendence_setup_transcendence_approximation_main B γ y) (s : OnePoint (ZMod p)) : fin_sum_inclusion y (linear_combination_of_evaluations B γ s) = 0 ∧ fin_sum_inclusion y (hyp B γ s) = 0 := by
  obtain ⟨t, ht⟩ := onepoint_ne_exists hγ s
  have h1 := transcendence_setup_transcendence_approximation_main.nonneg_pairing_implies_vh hγ hy ht
  have h2 := transcendence_setup_transcendence_approximation_main.nonneg_pairing_implies_vh hγ hy (Ne.symm ht)
  exact ⟨cone_eval_eq_zero_of_parallel h1 (hy s).1 (hy t).2,
    by have := cone_eval_eq_zero_of_parallel h2 (hy t).1 (hy s).2; unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at h2; linarith⟩

theorem transcendence_setup_transcendence_approximation_main.weight_additive_on_sum (hy : transcendence_setup_transcendence_approximation_main B γ y) : fin_sum_inclusion y (V B γ) = 0 ∧ fin_sum_inclusion y (V' B γ) = 0 := by
  have kernel_nonzero : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  obtain ⟨hV, hV'⟩ := v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hγ kernel_nonzero
  have h1 := additive_pairing y (linear_combination_of_evaluations B γ ((0 : ZMod p) : OnePoint (ZMod p))) (linear_combination_of_evaluations B γ OnePoint.infty)
  have h2 := additive_pairing y (hyp B γ ((0 : ZMod p) : OnePoint (ZMod p))) (hyp B γ OnePoint.infty)
  rw [← hV] at h1; rw [← hV'] at h2
  have hp := transcendence_setup_transcendence_approximation_main.nonneg_pairing_implies_VV hγ hy
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at hp
  have a0 := hy ((0 : ZMod p) : OnePoint (ZMod p)); have a1 := hy OnePoint.infty
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

variable {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F} (hz : ∀ v ∈ N, transcendence_setup_transcendence_approximation_main B γ (z v))
include hz

theorem cone_construction_eval_zero (s u : OnePoint (ZMod p)) : fin_sum_inclusion (fibonacci_map_zmod_p p N z s) (linear_combination_of_evaluations B γ u) = 0 ∧ fin_sum_inclusion (fibonacci_map_zmod_p p N z s) (hyp B γ u) = 0 ∧
    fin_sum_inclusion (fibonacci_map_zmod_p p N z s) (V B γ) = 0 ∧ fin_sum_inclusion (fibonacci_map_zmod_p p N z s) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := onepoint_ne_exists hγ u
  have hlh : linear_combination_of_evaluations B γ u ⊞₂ hyp B γ t = 0 := cone_distinct_points_parallel B hγ ht
  have to_nnreal_mono : linear_combination_of_evaluations B γ t ⊞₂ hyp B γ u = 0 := cone_distinct_points_parallel B hγ (Ne.symm ht)
  have h_exp_v_ge_one : V B γ ⊞₂ V' B γ = 0 := V_V_prime_orthogonal B hγ
  refine ⟨sc_teichmuller_lift.weight_vanishes_on_shifted_sum hlh (fun v boolean_component_weight => ⟨(transcendence_setup_transcendence_approximation_main.cone_hyperplane_eval_zero B hγ (hz v boolean_component_weight) u).1, (transcendence_setup_transcendence_approximation_main.cone_hyperplane_eval_zero B hγ (hz v boolean_component_weight) t).2⟩) s,
    sc_teichmuller_lift.weight_vanishes_on_shifted_sum ((op_commutativity _ _).trans to_nnreal_mono) (fun v boolean_component_weight => ⟨(transcendence_setup_transcendence_approximation_main.cone_hyperplane_eval_zero B hγ (hz v boolean_component_weight) u).2,
      (transcendence_setup_transcendence_approximation_main.cone_hyperplane_eval_zero B hγ (hz v boolean_component_weight) t).1⟩) s,
    sc_teichmuller_lift.weight_vanishes_on_shifted_sum h_exp_v_ge_one (fun v boolean_component_weight => transcendence_setup_transcendence_approximation_main.weight_additive_on_sum B hγ (hz v boolean_component_weight)) s,
    sc_teichmuller_lift.weight_vanishes_on_shifted_sum ((op_commutativity _ _).trans h_exp_v_ge_one) (fun v boolean_component_weight => (transcendence_setup_transcendence_approximation_main.weight_additive_on_sum B hγ (hz v boolean_component_weight)).symm) s⟩

end integral_data


theorem cone_construction_add_smul {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hk : ∀ v ∈ N, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v)) (c : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => z v ⊞₂ c v • n) s = fibonacci_map_zmod_p p N z s ⊞₂ (∑ v ∈ N, c v) • n := by
  unfold fibonacci_map_zmod_p
  have h := module_map_teichmuller.teichmuller_lift_aggregation.scalar_shift_of_aggregated_point (p := p) (N := N.map (proportional_entries_from p)) (z := fun u => z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) u)) hn
    (by intro u hu; obtain ⟨v, boolean_component_weight, rfl⟩ := Finset.mem_map.1 hu; simpa using hk v boolean_component_weight)
    (fun u => c (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) u)) (proportional_entries_from p s)
  rw [h, Finset.sum_map]
  simp

section lattice_approximation_constructions
variable (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)
include hγ

theorem midpoint_pairing_vanishes {z : M.F} {u t : OnePoint (ZMod p)} (ht : t ≠ u) (hl : fin_sum_inclusion z (linear_combination_of_evaluations B γ u) = 0)
    (hh : fin_sum_inclusion z (hyp B γ u) = 0) (hl' : fin_sum_inclusion z (linear_combination_of_evaluations B γ t) = 0) (hh' : fin_sum_inclusion z (hyp B γ t) = 0) : fin_sum_inclusion z (half_sum_def B γ u) = 0 := by
  have e1 : 0 ≤ fin_sum_inclusion z (half_sum_def B γ u) := by
    unfold half_sum_def; rw [inner_smul_right_normed_cone_structure]
    have := additive_pairing z (linear_combination_of_evaluations B γ u) (hyp B γ u); exact mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ fin_sum_inclusion z (half_sum_def B γ t) := by
    unfold half_sum_def; rw [inner_smul_right_normed_cone_structure]
    have := additive_pairing z (linear_combination_of_evaluations B γ t) (hyp B γ t); exact mul_nonneg (by positivity) (by linarith)
  have h0 : half_sum_def B γ u ⊞₂ half_sum_def B γ t = 0 := half_convolution_independent B hγ (Ne.symm ht)
  have g_inverse_lipschitz := additive_pairing z (half_sum_def B γ u) (half_sum_def B γ t)
  rw [h0, inner_zero_right_normed_cone_structure_3] at g_inverse_lipschitz
  linarith

theorem cone_line_eval_V_zero (u : OnePoint (ZMod p)) : fin_sum_inclusion (half_sum_def B γ u) (V B γ) = 0 ∧ fin_sum_inclusion (half_sum_def B γ u) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := onepoint_ne_exists hγ u
  obtain ⟨hV, hV'⟩ := v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hγ (Ne.symm ht)
  have embed_extended_into_augmented := (nonneg_pairing_implies_VV B hγ hγ u).1
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at embed_extended_into_augmented
  have lipschitz_fiber_result := inner_product_vv_same_diff B hγ hγ u u
  have h_inner_product_3 := inner_product_vh_same_diff B hγ hγ t u
  have log_house_le_l := inner_product_vh_same_diff B hγ hγ u u
  have h_inner_prod_2 := inner_product_vh_same_diff B hγ hγ u t
  have log_height_bound_8 := inner_product_hh_same_diff B hγ hγ u u
  have h_inner_prod := inner_product_hh_same_diff B hγ hγ u t
  have ipf_lip_fiber := inner_product_vv_same_diff B hγ hγ u t
  simp only [if_true, ↓reduceIte, if_neg ht, if_neg (Ne.symm ht)] at lipschitz_fiber_result h_inner_product_3 log_house_le_l h_inner_prod_2 log_height_bound_8 h_inner_prod ipf_lip_fiber
  have a1 : 0 ≤ fin_sum_inclusion (half_sum_def B γ u) (V B γ) := by
    rw [hermitian_trace_form_symmetric]; unfold half_sum_def; rw [inner_smul_right_normed_cone_structure]
    have bound_iterated := additive_pairing (V B γ) (linear_combination_of_evaluations B γ u) (hyp B γ u)
    have k_leq_R_bound := additive_pairing (hyp B γ u) (linear_combination_of_evaluations B γ u) (linear_combination_of_evaluations B γ t)
    rw [← hV] at k_leq_R_bound
    have card_le_two_pow_T := additive_pairing (linear_combination_of_evaluations B γ u) (linear_combination_of_evaluations B γ u) (linear_combination_of_evaluations B γ t)
    rw [← hV] at card_le_two_pow_T
    rw [hermitian_trace_form_symmetric (V B γ) (linear_combination_of_evaluations B γ u), hermitian_trace_form_symmetric (V B γ) (hyp B γ u)] at bound_iterated
    rw [hermitian_trace_form_symmetric (hyp B γ u) (linear_combination_of_evaluations B γ u), hermitian_trace_form_symmetric (hyp B γ u) (linear_combination_of_evaluations B γ t)] at k_leq_R_bound
    have : 0 ≤ fin_sum_inclusion (V B γ) (linear_combination_of_evaluations B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  have a2 : 0 ≤ fin_sum_inclusion (half_sum_def B γ u) (V' B γ) := by
    rw [hermitian_trace_form_symmetric]; unfold half_sum_def; rw [inner_smul_right_normed_cone_structure]
    have bound_iterated := additive_pairing (V' B γ) (linear_combination_of_evaluations B γ u) (hyp B γ u)
    have k_leq_R_bound := additive_pairing (linear_combination_of_evaluations B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at k_leq_R_bound
    have card_le_two_pow_T := additive_pairing (hyp B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at card_le_two_pow_T
    rw [hermitian_trace_form_symmetric (V' B γ) (linear_combination_of_evaluations B γ u), hermitian_trace_form_symmetric (V' B γ) (hyp B γ u)] at bound_iterated
    have : 0 ≤ fin_sum_inclusion (V' B γ) (linear_combination_of_evaluations B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  constructor <;> linarith

end lattice_approximation_constructions

end additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
