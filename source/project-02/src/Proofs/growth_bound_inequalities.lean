import Proofs.derivation_height_bundle
import Proofs.height_degree_monotonicity
import Proofs.linear_independence_rank
import Proofs.integral_dependence_transfer
import Proofs.adjacency_matrix_matroid

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.row_height_bound_property

open diophantine_approximation_height_bounds Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.diophantine_approximation_bounds.reduction_axioms
open Fintype (card)

variable {G : ℕ → ℕ} {X : reduction_problem_data} (A : derivation_structure_height_conjecture_bundle X)

theorem single_element_growth_bound (h_extra_48 : has_nat_size.inverse_and_integer_relation_preservation G) (hD : has_nat_size.derivation_preserves_bound G) {g : ℕ} (hy : AlgebraicIndependent ℚ X.y)
    (hms : X.m + X.s ≤ g) (r : Fin (X.m + X.s)) {x : X.K} (hx : bounded_dependence_with_constant (g + 2) X.y x) :
    bounded_dependence_with_constant (G (G (g + 2))) X.y (A.shift_deriv r x / x) := by
  let E := valuation_algebraic_properties_and_monotonicity.reduction_problem_data.cone_mk X hy
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (g + 2) fun i => A.shift_deriv r (E.y i) := by
    refine ⟨hcard, hcard, fun (i : Fin X.m ⊕ Fin X.s) => ?_⟩
    change bounded_dependence_with_constant (g + 2) X.y (A.shift_deriv r (X.y i))
    rw [adjacency_matrix_column_y_is_standard_basis]
    split_ifs
    · exact valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (weighted_family.integral_dependence_transfer.base_case_schanuel_main_existence X.y) (by omega)
    · exact has_nat_size.cramer_rule_determinant.divisibility_at_zero_divisibility_degree_wronskian_bound X.y (by omega)
  have hd : bounded_dependence_with_constant (G (g + 2)) X.y (A.shift_deriv r x) := hD E (g + 2) (A.shift_deriv r) x weighted_monomial_function hx
  have hi : bounded_dependence_with_constant (G (g + 2)) X.y x⁻¹ := (h_extra_48 E (g + 2) x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (h_extra_48 E (G (g + 2)) _ _ hd hi).2.1

theorem multi_element_growth_bound (hG : good_function_structure_probabilistic_independence_bounds G) (h_extra_48 : has_nat_size.inverse_and_integer_relation_preservation G) (hD : has_nat_size.derivation_preserves_bound G) (hR : has_nat_size.number_field_p_adic_transfer G) {g : ℕ}
    (hy : AlgebraicIndependent ℚ X.y) (hms : X.m + X.s ≤ g) {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι → Fin (X.m + X.s)) (u : ι → X.K) (hι : card ι ≤ g) (hu : ∀ i, bounded_dependence_with_constant (g + 2) X.y (u i)) :
    bounded_dependence_with_constant (G (G (G (g + 2)))) X.y (wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => A.shift_deriv (σ a)) u) := by
  let E := valuation_algebraic_properties_and_monotonicity.reduction_problem_data.cone_mk X hy
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  refine (hR E (G (G (g + 2))) ι).2 _ ?_ fun a i => single_element_growth_bound A h_extra_48 hD hy hms (σ a) (hu i)
  exact hι.trans ((by omega : g ≤ g + 2).trans (hG.le_iterate_self 2 (g + 2)))

theorem growth_bound_arithmetic_inequality (hG : good_function_structure_probabilistic_independence_bounds G) {g extended_model n s : ℕ} (hn : n ≤ g) (hs : s ≤ g) (hmn : extended_model ≤ g) :
    G (G (G (g + 2))) + extended_model + n ^ s * n ≤ G^[6] g := by
  have h1 : G^[3] (g + 2) ≤ G^[3] (G g) := hG.lift_iterate_monotone le_rfl (hG.grows_at_least_b_plus_two g)
  have h_coeff_eq_15 : G (G (G (g + 2))) ≤ G^[4] g := h1
  have h2 : extended_model ≤ G^[4] g := hmn.trans (hG.le_iterate_self 4 g)
  have h3 : n ^ s * n ≤ G^[4] g := by
    have e1 : n ^ s * n = n ^ (s + 1) := (pow_succ n s).symm
    have e2 : n ^ (s + 1) ≤ (g + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
    have eval_one_neg_three_sum_twelve : (g + 2) ^ (s + 1) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have eval_one_plus_three_sum_twelve : G^[1] g ≤ G^[4] g := hG.lift_iterate_monotone (by norm_num) le_rfl
    have eval_zero_neg_poly_eq_t_minus_three_sq : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    rw [e1]
    exact e2.trans (eval_one_neg_three_sum_twelve.trans (eval_zero_neg_poly_eq_t_minus_three_sq.trans eval_one_plus_three_sum_twelve))
  exact hG.c_plus_8_le_C (hG.up (hG.c_plus_8_le_C h_coeff_eq_15 h2) le_rfl) (hG.up h3 (by norm_num))

theorem real_power_inequality_bound (M N g : ℕ) (P J σ : ℝ) (hM : 1 ≤ M) (hP : 0 < P) (hPJ : P ≤ J)
    (hσ : σ ≤ M * (N * (1 + g * (J / P)))) (hQ : ((g : ℝ) + 1) * (M + M * N * (g + 1)) ≤ P) :
    (M : ℝ) * Real.exp σ ≤ Real.exp (J / (g + 1)) := by
  have hr : 1 ≤ J / P := (one_le_div hP).2 hPJ
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast hM
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg : (0 : ℝ) < g + 1 := by positivity
  rw [← Real.exp_log omega1_relation, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hMN : (0 : ℝ) ≤ M * N := mul_nonneg omega1_relation.le valuation_bound_submodule_2
  have e1 : (M : ℝ) * N * 1 ≤ M * N * (J / P) := mul_le_mul_of_nonneg_left hr hMN
  have e2 : (M : ℝ) * 1 ≤ M * (J / P) := mul_le_mul_of_nonneg_left hr omega1_relation.le
  have eval_one_neg_three_sum_twelve : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos omega1_relation
  have eval_one_plus_three_sum_twelve : (M : ℝ) + M * N * (g + 1) ≤ P / (g + 1) := by
    rw [le_div_iff₀ hg]
    linarith
  have eval_zero_neg_poly_eq_t_minus_three_sq : Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := by
    have : σ ≤ M * N + M * N * g * (J / P) := by linarith
    nlinarith
  calc Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := eval_zero_neg_poly_eq_t_minus_three_sq
    _ ≤ P / (g + 1) * (J / P) := mul_le_mul_of_nonneg_right eval_one_plus_three_sum_twelve (by positivity)
    _ = J / (g + 1) := by rw [div_mul_div_comm, mul_comm P J, mul_div_mul_right _ _ hP.ne']

end bounded_height_framework.height_conjecture_bundle.row_height_bound_property
