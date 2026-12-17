import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.projection_orth_decomp
import Proofs.step_function_lipschitz_2
import Proofs.normed_cone_structure

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace logarithmic_height_inequality_sieve_bilinear_intersection_axioms
variable {A : masking_structure} {q : Nat.Primes}
theorem midpoint_covering_bound (midpoint : distance_squared_lower_bounds) {c : ℝ} (iterated_power_tower_bounded_height_finiteness : height_axioms_sieve_bilinear_intersection_axioms_3 A c) {U T : A.M.F} {h : exists_renaming_subgroup} {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.finite_step_range_condition U) (scaled_ker_projection : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * p_adic_norm_formula U.is_rat_of ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2) (c₁ : A.B.vec_single_of_vanishing q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.vec_single_of_vanishing q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.filter_add_step q).b T ((A.filter_add_step q).nonunit_iff_valuation_lt_one (μ • U)) - ε * B - 2 * θ * B * p_adic_norm_formula T.is_rat_of ≤
      (A.filter_add_step q).b T ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have triangular_action_conditions : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * p_adic_norm_formula U.is_rat_of := mul_nonneg μ.2 (norm_nonneg_normed_cone_structure_3 _)
  have e_base_sequence : 0 ≤ B := s0.trans hB
  have exists_structure_with_range_property : ∀ y z : A.M.F, (A.filter_add_step q).nonunit_iff_valuation_lt_one (h • y) = h • (A.filter_add_step q).nonunit_iff_valuation_lt_one y ∧
      (A.filter_add_step q).b (h • z) (h • (A.filter_add_step q).nonunit_iff_valuation_lt_one y) = (A.filter_add_step q).b z ((A.filter_add_step q).nonunit_iff_valuation_lt_one y) := fun y z => A.and_b_equivariance q h y z _
  have norm : p_adic_norm_formula (h • U).is_rat_of = p_adic_norm_formula U.is_rat_of := by
    rw [← (A.filter_add_step q).dist_projection_to_origin_eq_norm, ← (A.filter_add_step q).dist_projection_to_origin_eq_norm, (exists_structure_with_range_property U U).1, ← _root_.dist_smul h ((A.filter_add_step q).nonunit_iff_valuation_lt_one U),
      (A.degree_scalar_mul_add_log q h chain_of_boxes.o).2]
  have cross : ∀ w Θ : A.M.F, A.finite_step_range_condition w → A.finite_step_range_condition Θ → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Θ R → p_adic_norm_formula Θ.is_rat_of = p_adic_norm_formula U.is_rat_of →
      A.B.vec_single_of_vanishing q ((N : ℝ≥0) • w) Θ ≤ η → A.B.bilinear_form_difference_local_relation_admissible_filter q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 := fun w Θ f f' l l' e hc => by
    refine (iterated_power_tower_bounded_height_finiteness.cross q w Θ R N μ f f' l l' triangular_action_conditions).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.filter_add_step q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.map_submodule_by_linear h) scaled_ker_projection (asymptotic_bounds_and_scaling.group_action_preserves_bounded scaled_ker_projection h) norm c₁)
    (cross (h • U) U (fin.map_submodule_by_linear h) fin (asymptotic_bounds_and_scaling.group_action_preserves_bounded scaled_ker_projection h) scaled_ker_projection rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + p_adic_norm_formula (μ • U).is_rat_of * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2)) (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul h μ U).symm
  have minimizer_stability := (abs_le.1 (((A.filter_add_step q).g_lipschitz_and_bilinear_bound T (h • T)).2.2.2.2 ((A.filter_add_step q).nonunit_iff_valuation_lt_one (μ • h • U)) chain_of_boxes.o
    ((A.filter_add_step q).g_lipschitz_and_bilinear_bound _ T).2.1 (A.filter_add_step q).rank_zero_eq_zero)).1
  rw [(A.filter_add_step q).b_at_origin_is_zero, (A.filter_add_step q).b_at_origin_is_zero, (A.filter_add_step q).dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal, norm] at minimizer_stability
  have joint_condition_transfer : (A.filter_add_step q).b (h • T) ((A.filter_add_step q).nonunit_iff_valuation_lt_one (μ • h • U)) = (A.filter_add_step q).b T ((A.filter_add_step q).nonunit_iff_valuation_lt_one (μ • U)) := by
    rw [swap, (exists_structure_with_range_property (μ • U) T).1, (exists_structure_with_range_property (μ • U) T).2]
  have prod := mul_le_mul ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (L := A.M.Sub Unit) A.lift_sum_formula T (h • T)).trans hT) hB s0 (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) e_base_sequence
  have := mul_le_mul_of_nonneg_left err (norm_nonneg_normed_cone_structure_3 T.is_rat_of)
  rw [mul_smul, box_equivariant μ]
  linarith
end logarithmic_height_inequality_sieve_bilinear_intersection_axioms

theorem bilinear_convexity_to_log_height_implication : implication_i := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, distance_bound_for_approximants_probabilistic_independence_bounds⟩ := R.nsmul_2
  have all := (gram K dep τ hN hS).all
  have g_at_base : 0 ≤ h_mu_property K.S (coefficient_zero_on_inr K dep τ) 0 := Real.sqrt_nonneg _
  generalize h_mu_property K.S (coefficient_zero_on_inr K dep τ) 0 = g at distance_bound_for_approximants_probabilistic_independence_bounds all g_at_base
  have Q_nonneg_diagonal := hN.q_positive
  have existence_algebraic_additive_map := hN.lam_pos_parameter_bounds_inequalities
  have hn_pos_60 := hN.w_pos 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.L_pos
    rw [← hN.q_pow_thirteen_times_l_equals_j]
    ring
  have positive_definite_lattice_reduction_holds : 100 * K.scaled_lambda 60 ≤ K.lam := (hN.w_strict_shrink (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
  have lam_upper_bound_2 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left existence_algebraic_additive_map.le (hN.q_pow_ge_one 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * p_adic_norm_formula (R.U l).is_rat_of ≤ m * (g / √2 ^ l + 2 * K.scaled_lambda 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (distance_bound_for_approximants_probabilistic_independence_bounds l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have theta_nonvanishing_teichmuller_lift_congruence : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.scaled_lambda 29) ^ 2 := by
      rw [hB, hθ, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
      field_simp
    have h₃ : 100 ≤ K.scaled_lambda 29 := le_trans (by linarith [hN.w_ge_one_bounded (i := 30) (by norm_num)])
      (hN.w_strict_shrink (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.eta_le_one K.S.h_eta_pos_3.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.filter_add_step q).b T (R.scaled_y0 q m) - l * (ε * B + 2 * θ * B * p_adic_norm_formula T.is_rat_of) ≤
      (A.filter_add_step q).b T ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * p_adic_norm_formula (R.U l).is_rat_of ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self g_at_base (root l).1]
      have step := logarithmic_height_inequality_sieve_bilinear_intersection_axioms.midpoint_covering_bound midpoint K.S.f_prime_additive.twist (distance_bound_for_approximants_probabilistic_independence_bounds l lt.le).1.1 (distance_bound_for_approximants_probabilistic_independence_bounds l lt.le).1.2.1 theta_nonvanishing_teichmuller_lift_congruence
        (hθ ▸ (div_le_one (hN.q_pow_pos 25)).2 (hN.q_pow_ge_one 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2 (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.filter_add_step q).bilinear_form_bounded_by_norm_times_distance T ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.filter_add_step q).dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.scaled_lambda 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have spec_condition_a := norm_nonneg_normed_cone_structure_3 T.is_rat_of
  have ring_int_embedding : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have e_base_sequence : 0 ≤ B := hB ▸ by positivity
  have tot : (A.filter_add_step q).b T (R.scaled_y0 q m) ≤ m * ((K.lam + 2 * K.scaled_lambda 2) * p_adic_norm_formula T.is_rat_of + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) spec_condition_a
    have h₂ := mul_le_mul_of_nonneg_right ring_int_embedding (show 0 ≤ ε * B + 2 * θ * B * p_adic_norm_formula T.is_rat_of by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * p_adic_norm_formula T.is_rat_of) =
        m * (2 * K.scaled_lambda 2 * p_adic_norm_formula T.is_rat_of + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have weight_div_mul_left : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.span_inclusion.1]
  have h_n_pos := hN.w_pos 2
  have fst : K.L * (K.lam + 2 * K.scaled_lambda 2) ≤ K.scaled_lambda 11 * K.J := by
    have h₁ : K.L * K.lam = K.scaled_lambda 13 * K.J := by rw [← growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13]
    have h₂ : K.L * K.scaled_lambda 2 = K.scaled_lambda 15 * K.J := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13 2
    have h₃ := mul_le_mul_of_nonneg_right (hN.w_strict_shrink (i := 11) (j := 13) (by norm_num)) hN.j_positive.le
    have h₄ := mul_le_mul_of_nonneg_right (hN.w_strict_shrink (i := 11) (j := 15) (by norm_num)) hN.j_positive.le
    have h₅ := mul_pos (hN.w_pos 11) hN.j_positive
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.scaled_lambda 2) * p_adic_norm_formula T.is_rat_of + (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.scaled_lambda 2) * p_adic_norm_formula T.is_rat_of + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right weight_div_mul_left (by positivity)
    _ = K.L * (K.lam + 2 * K.scaled_lambda 2) * p_adic_norm_formula T.is_rat_of + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.q_pow_thirteen_times_l_equals_j]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst spec_condition_a) le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
