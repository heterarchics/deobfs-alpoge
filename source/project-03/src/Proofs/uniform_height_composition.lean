import Proofs.tower_double_exp_bound
import Proofs.schwarz_lemma_gap_principle
import Proofs.orthogonal_transform_bounds
import Proofs.height_basic_inequalities

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open bounded_height_framework.E

def five_arg_natural_function_composition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := shifted_bound_function_height_and_lattice_definitions (combined_bound_function_height_and_lattice_definitions (composed_bound tower_double_exp_bound.auxiliary_bound_gaussian_theta_transformations combined_degree_bound_bounded_height_framework) composite_bound_definition)

theorem five_arg_function_satisfies_main_approximation : main_approximation_conjecture_height_and_lattice_definitions five_arg_natural_function_composition :=
  combined_bound_with_diagonal tower_double_exp_bound.tower_bound_satisfies_finite_type_property_tower_double_exp_bound oracle_property_combined_degree_bound_relation composed_uniform_bound_height_and_lattice_definitions_2 k_squared_reduction_height_and_lattice_definitions_3 cardinality_degree_bounds_hold
    discriminant_log_bound_holds number_field_bound_property_holds main_existence_statement_via_auxiliary implies_second_property_instance

theorem uniform_height_bound_via_composition :
    uniform_height_bound_height_and_lattice_definitions_3
      (helper_composition_with_zero_function five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two) :=
  helper_satisfies_property five_arg_function_satisfies_main_approximation height_bound_function_existence main_propositional_implication_instance generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound
    schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound
    integral_scaling_bound_height_and_lattice_definitions_3 sum_zero_shift_not_in_submodule_height_and_lattice_definitions_2

theorem vanishing_bound_via_nested_composition :
    vanishing_bound_uniform (explicit_constant_formula_height_and_lattice_definitions (bound_A_shifted (helper_composition_with_zero_function five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound)
      two_d_plus_two)) doubled_count_formula) :=
  computable_property_of_doubled_count_shifted uniform_height_bound_via_composition

theorem vanishing_sum_bound_monotone_in_constant {n e d A A' : ℕ} (h : vanishing_sum_bound n e d A) (hA : A ≤ A') : vanishing_sum_bound n e d A' := by
  intro K _ _ hK α P hα hP k hk kernel_nonzero
  refine (h K hK α P hα hP k hk kernel_nonzero).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) ?_)
  have h₁ := nonneg_quantity α
  have h₂ : 0 ≤ ∑ i, height_with_unity_prepended (fun j : Fin (e + 1) => (P i).coeff j) := Finset.sum_nonneg fun i _ => nonneg_quantity _
  have h₃ := log_discriminant_nonneg_height_bound_system (K := K)
  simp only [combined_height]
  linarith

def double_exponential_tower_bound (n e d : ℕ) : ℕ := 2 ^ 2 ^ diophantine_approximation_height_bounds.sub_fin_succ 4 (n + e + d + 440)

namespace growth_bound_monotonicity
open hydra_growth_complexity_bounds

variable {y n N q d t s u : ℕ}

theorem sq_le_two_pow_growth_bound_monotonicity (hy : 4 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

theorem equiv_structure_from_power_of_two_bound {h a : ℕ} (ha : a ≤ 2 ^ y) : equiv_structure h y 0 a := tower_bound_of_single_exp ha

theorem equiv_structure_from_linear_bound {h a : ℕ} (ha : a ≤ y) : equiv_structure h y 0 a :=
  equiv_structure_from_power_of_two_bound (ha.trans Nat.lt_two_pow_self.le)

theorem power_bound_growth_bound_monotonicity {h a b : ℕ} (hy : 4 ≤ y) (ha : a ≤ y + 1) (hb : b ≤ y) : equiv_structure h y 0 (a ^ b) :=
  calc a ^ b ≤ (2 ^ y) ^ y :=
        (Nat.pow_le_pow_left (ha.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)) b).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos y) hb)
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ 2 ^ diophantine_approximation_height_bounds.sub_fin_succ h y :=
        Nat.pow_le_pow_right two_pos ((sq_le_two_pow_growth_bound_monotonicity hy).trans (Nat.pow_le_pow_right two_pos (iterate_increasing h y)))

theorem four_pow_le_two_pow (m : ℕ) : 4 ^ m ≤ 2 ^ (2 * m) := by rw [pow_mul]; norm_num

theorem half_pow_bound (m : ℕ) : 4 ^ (m / 2) - 1 ≤ 2 ^ (2 * m) :=
  (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (four_pow_le_two_pow m))

theorem equiv_structure_binary_operation_level_ten (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) : equiv_structure 0 y 10 (log_bound_height_and_lattice_definitions N q) := by
  have c := @tower_bound_large_y 0 y hy
  exact ((((c 8).mul (hq.add (c 1))).mul hN |>.weight_dominate (Nat.log_le_self 2 _)).add (c 1)).mono (by decide)

theorem binary_op_level_20_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) : equiv_structure 0 y 20 (linear_bound_height_and_lattice_definitions N q) := by
  have c := @tower_bound_large_y 0 y hy
  have hb := equiv_structure_binary_operation_level_ten hy hN hq
  exact ((hN.add ((hb.add (c 1)).mul hN)).add hb).mono (by decide)

theorem binary_op_level_30_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) : equiv_structure 0 y 30 (offset_bound_height_and_lattice_definitions N q) := by
  have c := @tower_bound_large_y 0 y hy
  exact (((equiv_structure_binary_operation_level_ten hy hN hq).add ((c 2).mul (binary_op_level_20_bound hy hN hq))).add (c 4)).mono (by decide)

theorem ternary_op_level_40_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (ht : equiv_structure 0 y 0 t) :
    equiv_structure 0 y 40 (scaled_offset N q t) := by
  have c := @tower_bound_large_y 0 y hy
  exact ((((c 16).mul hN).mul (binary_op_level_30_bound hy hN hq)).mul (ht.add (c 1))).mono (by decide)

theorem binary_op_level_15_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (ht : equiv_structure 0 y 0 t) : equiv_structure 0 y 15 (squared_growth_rate_bound N t) := by
  have c := @tower_bound_large_y 0 y hy
  exact (((((c 24).mul hN).mul (hN.add (c 1))).mul (ht.add (c 1))).pow 2).mono (by decide)

theorem ternary_op_level_50_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (ht : equiv_structure 0 y 0 t) :
    equiv_structure 1 y 50 (power_of_four_bound N q t) := by
  have c := @tower_bound_large_y 0 y hy
  exact (((c 2).mul ((((ternary_op_level_40_bound hy hN hq ht).add (c 3)).add (equiv_structure_binary_operation_level_ten hy hN hq)).add (c 1))).exp.weight_dominate
    (half_pow_bound _)).mono (by decide)

theorem quaternary_op_level_50_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) : equiv_structure 0 y 50 (quadratic_form_height_and_lattice_definitions N q d t) := by
  have c := @tower_bound_large_y 0 y hy
  exact (((((c 2).mul hd).mul (hN.pow 2)).mul ((ternary_op_level_40_bound hy hN hq ht).add (binary_op_level_30_bound hy hN hq))).add
    (c 1)).mono (by decide)

theorem quaternary_op_level_70_bound_a (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) : equiv_structure 1 y 70 (cubic_expression N q d t) := by
  have c := @tower_bound_large_y 1 y hy
  have hm := ternary_op_level_50_bound hy hN hq ht
  exact ((((((c 4).mul hm).add (c 1)).mul (hm.add (c 1))).mul ((binary_op_level_15_bound hy hN ht).up.add (c 1))).add
    ((c 8).mul (quaternary_op_level_50_bound hy hN hq hd ht).up) |>.add (c 5)).mono (by decide)

theorem quaternary_op_level_70_bound_b (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) : equiv_structure 1 y 70 (linear_in_d_bound N q d t) := by
  have c := @tower_bound_large_y 1 y hy
  exact (hd.up.mul (((((ternary_op_level_50_bound hy hN hq ht).add (c 1)).mul hN.up).mul
    ((ternary_op_level_40_bound hy hN hq ht).add (binary_op_level_30_bound hy hN hq)).up).add (c 1))).mono (by decide)

theorem quaternary_op_level80_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) : equiv_structure 1 y 80 (scaled_cubic N q d t) :=
  ((hN.mul ((ternary_op_level_40_bound hy hN hq ht).add (binary_op_level_30_bound hy hN hq))).up.mul (quaternary_op_level_70_bound_a hy hN hq hd ht)).mono
    (by decide)

theorem ternary_op_level50_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (ht : equiv_structure 0 y 0 t) :
    equiv_structure 0 y 50 (triple_product_height_and_lattice_definitions N q t) :=
  (((ternary_op_level_40_bound hy hN hq ht).mul hN).mul (binary_op_level_15_bound hy hN ht)).mono (by decide)

theorem quaternary_op_level90_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) : equiv_structure 3 y 90 (auxiliary_degree_composition N q d t) := by
  have c := @tower_bound_large_y 1 y hy
  have hm := ternary_op_level_50_bound hy hN hq ht
  have hds := quaternary_op_level80_bound hy hN hq hd ht
  have four : equiv_structure 2 y 52 (4 ^ power_of_four_bound N q t) := (((c 2).mul hm).exp.weight_dominate (four_pow_le_two_pow _)).mono (by decide)
  have base : equiv_structure 3 y 84 (2 * scaled_cubic N q d t + 2) := (((c 2).mul hds).add (c 2)).up.up.mono (by decide)
  exact ((base.pow_step four).add ((hm.add (c 1)).mul hds).up.up).mono (by decide)

theorem bound_five_params_level3_100 (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) (hu : equiv_structure 0 y 0 u) : equiv_structure 3 y 100 (recursive_step_base N q d t u) := by
  have c := @tower_bound_large_y 3 y hy
  have a3 := (quaternary_op_level_50_bound hy hN hq hd ht).up.up.up
  have approximation_hypotheses_valuation_definitions := (quaternary_op_level_70_bound_a hy hN hq hd ht).up.up
  have eval_rename_sum_inr_eq_aeval_map := (quaternary_op_level_70_bound_b hy hN hq hd ht).up.up
  have projective_three_points := hN.up.up.up
  have x := ((((c 2).mul approximation_hypotheses_valuation_definitions).mul ((((c 2).mul a3).mul eval_rename_sum_inr_eq_aeval_map).add ((c 2).mul a3))).add approximation_hypotheses_valuation_definitions).add
    (((c 2).mul (quaternary_op_level90_bound hy hN hq hd ht)).mul projective_three_points)
  exact (((hd.up.up.up.mul projective_three_points).mul (hu.up.up.up.add (c 1))).mul x).mono (by decide)

def auxiliary_sum_bound_def (N q d t u : ℕ) : ℕ := d * auxiliary_degree_composition N q d t + auxiliary_degree_composition N q d t + recursive_step_base N q d t u + 2

theorem one_step_growth_inequality (N q d t u j : ℕ) :
    recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_sum_bound_def N q d t u ≤ (5 * d + 5) * (recursive_sequence_height_and_lattice_definitions N q d t u j + auxiliary_sum_bound_def N q d t u) := by
  have hk : auxiliary_degree_composition N q d t + 2 + recursive_step_base N q d t u ≤ auxiliary_sum_bound_def N q d t u := by unfold auxiliary_sum_bound_def; omega
  have hk' : d * auxiliary_degree_composition N q d t ≤ auxiliary_sum_bound_def N q d t u := by unfold auxiliary_sum_bound_def; omega
  cases j with
  | zero =>
    show d * auxiliary_degree_composition N q d t + auxiliary_sum_bound_def N q d t u ≤ (5 * d + 5) * (0 + auxiliary_sum_bound_def N q d t u)
    nlinarith
  | succ j =>
    show recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t +
        (d - 1) * (4 * (recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t) + 2 + recursive_step_base N q d t u) + auxiliary_sum_bound_def N q d t u ≤
      (5 * d + 5) * (recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_sum_bound_def N q d t u)
    have h₁ : (d - 1) * (4 * (recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t) + 2 + recursive_step_base N q d t u) ≤
        d * (4 * (recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t) + 2 + recursive_step_base N q d t u) :=
      Nat.mul_le_mul_right _ (Nat.sub_le d 1)
    have h₂ := Nat.mul_le_mul_left d hk
    have h₃ : auxiliary_degree_composition N q d t ≤ auxiliary_sum_bound_def N q d t u := by omega
    have h₄ := Nat.mul_le_mul_left d h₃
    nlinarith

theorem iterated_growth_bound_growth_bound_monotonicity (N q d t u j : ℕ) :
    recursive_sequence_height_and_lattice_definitions N q d t u j + auxiliary_sum_bound_def N q d t u ≤ (5 * d + 5) ^ j * auxiliary_sum_bound_def N q d t u := by
  induction j with
  | zero => simp [recursive_sequence_height_and_lattice_definitions]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (one_step_growth_inequality N q d t u j).trans (Nat.mul_le_mul_left _ ih)

theorem bounded_exponential_bound (N q d t u : ℕ) {j : ℕ} (hj : j ≤ d + 1) :
    recursive_sequence_height_and_lattice_definitions N q d t u j ≤ (5 * d + 5) ^ (d + 1) * auxiliary_sum_bound_def N q d t u :=
  (Nat.le_add_right _ _).trans ((iterated_growth_bound_growth_bound_monotonicity N q d t u j).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)))

theorem predicate_holds_for_sequence (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) (hu : equiv_structure 0 y 0 u) {j : ℕ} (hj : j ≤ d + 1) : equiv_structure 3 y 120 (recursive_sequence_height_and_lattice_definitions N q d t u j) := by
  have c := @tower_bound_large_y 0 y hy
  have hk := quaternary_op_level90_bound hy hN hq hd ht
  have hS : equiv_structure 3 y 110 (auxiliary_sum_bound_def N q d t u) :=
    ((((hd.up.up.up.mul hk).add hk).add (bound_five_params_level3_100 hy hN hq hd ht hu)).add (tower_bound_large_y (h := 3) hy 2)).mono
      (by decide)
  have hP : equiv_structure 3 y 6 ((5 * d + 5) ^ (d + 1)) :=
    ((((c 5).mul hd).add (c 5)).up.pow_step (hd.add (c 1))).up.up.mono (by decide)
  exact ((hP.mul hS).weight_dominate (bounded_exponential_bound N q d t u hj)).mono (by decide)

theorem predicate_holds_at_max_index (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) (hu : equiv_structure 0 y 0 u) : equiv_structure 3 y 130 (recurrence_term N q d t u (d + 1)) := by
  have c := @tower_bound_large_y 3 y hy
  exact ((((c 4).mul ((predicate_holds_for_sequence hy hN hq hd ht hu (j := d + 1 - 1) (by omega)).add
    (quaternary_op_level90_bound hy hN hq hd ht))).add (c 2)).add (bound_five_params_level3_100 hy hN hq hd ht hu)).mono (by decide)

theorem ternary_op_level1_offset25_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (ht : equiv_structure 0 y 0 t) :
    equiv_structure 1 y 25 (scaled_power_bound_height_and_lattice_definitions N q t) := by
  have c := @tower_bound_large_y 0 y hy
  exact (hq.up.mul (((binary_op_level_15_bound hy hN ht).add (c 1)).up.pow_step hN)).mono (by decide)

theorem four_param_level1_90_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) : equiv_structure 1 y 90 (composite_bound_expression_height_and_lattice_definitions_2 N q d t) := by
  have c := @tower_bound_large_y 0 y hy
  have c1 := @tower_bound_large_y 1 y hy
  have a1 := (quaternary_op_level_50_bound hy hN hq hd ht).up
  exact (((((((c1 4).mul a1).mul (quaternary_op_level_70_bound_b hy hN hq hd ht)).add ((c1 4).mul a1)).add
    (((ternary_op_level50_bound hy hN hq ht).up.mul (ternary_op_level1_offset25_bound hy hN hq ht)).mul ((((c 8).mul hd).mul hN).add (c 8)).up)).add
    ((c1 4).mul hN.up)).add (c1 4)).mono (by decide)

theorem five_param_level3_150_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) (hu : equiv_structure 0 y 0 u) : equiv_structure 3 y 150 (large_bound_to_eighth N q d t u) := by
  have c := @tower_bound_large_y 3 y hy
  have hm := (ternary_op_level_50_bound hy hN hq ht).up.up
  have hr := (binary_op_level_15_bound hy hN ht).up.up.up
  have ha := (quaternary_op_level_50_bound hy hN hq hd ht).up.up.up
  have hT := (quaternary_op_level_70_bound_a hy hN hq hd ht).up.up
  have he := (quaternary_op_level_70_bound_b hy hN hq hd ht).up.up
  have hg := (ternary_op_level50_bound hy hN hq ht).up.up.up
  have hds := (quaternary_op_level80_bound hy hN hq hd ht).up.up
  have hw := (four_param_level1_90_bound hy hN hq hd ht).up.up
  have hn := (ternary_op_level1_offset25_bound hy hN hq ht).up.up
  exact (((((((((((((((((((hN.up.up.up.add hq.up.up.up).add hd.up.up.up).add ht.up.up.up).add hu.up.up.up).add
    hm).add hr).add ha).add hT).add he).add hg).add hds).add (quaternary_op_level90_bound hy hN hq hd ht)).add
    (bound_five_params_level3_100 hy hN hq hd ht hu)).add (predicate_holds_for_sequence hy hN hq hd ht hu le_rfl)).add
    (predicate_holds_at_max_index hy hN hq hd ht hu)).add hw).add hn).add (c 10)).pow 8).mono (by decide)

theorem five_param_level1_90_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) (hu : equiv_structure 0 y 0 u) : equiv_structure 1 y 90 (composite_bound_definition N q d t u) := by
  have c := @tower_bound_large_y 0 y hy
  have c1 := @tower_bound_large_y 1 y hy
  have he := quaternary_op_level_70_bound_b hy hN hq hd ht
  have hg := (ternary_op_level50_bound hy hN hq ht).up
  have hr := (binary_op_level_15_bound hy hN ht).up
  have hn := ternary_op_level1_offset25_bound hy hN hq ht
  have hW : equiv_structure 0 y 20 (dimension_bound_N_d N d) :=
    (((((((c 16).mul ((hd.add (c 1)).pow 2)).add ((hd.add (c 1)).mul (hN.pow 2))).add ((hd.add (c 1)).mul hN)).add
      ((c 2).mul hN)).add hd).add (c 3)).mono (by decide)
  have hI : equiv_structure 1 y 80 (scaled_bound_N_q_d_t N q d t u) :=
    (((((c 8).mul (hN.add (c 1))).up.mul (he.add (c1 1))).mul hW.up)).mono (by decide)
  have hF : equiv_structure 1 y 80 (composite_bound_expression_height_and_lattice_definitions_3 N q d t u) :=
    (((((c 16).mul ((hd.add (c 1)).pow 2)).up.mul (((((((c1 2).add (hn.mul hd.up)).add
      (((hd.add (c 2)).up.mul hg).mul hn)).add ((hg.mul hn).mul hd.up)).add hn).add ((hr.mul hn).mul hd.up)).add
      (hr.mul hd.up))).add hN.up).add (c1 1)).mono (by decide)
  have hP : equiv_structure 1 y 20 (factorial_bound_N_q_d_t_u N q d t u) :=
    (((c1 2).mul ((hN.up.pow_step hN).weight_dominate (Nat.factorial_le_pow N))).add
      ((((c1 64).mul ((hd.add (c 1)).pow 3).up).mul (hu.add (c 1)).up).mul hN.up)).mono (by decide)
  exact (((((hg.add hr).add (he.mul hd.up)).add hd.up).add (c1 4)).mul (((hI.add hF).add hP).add (c1 1))).mono
    (by decide)

theorem five_param_level4_340_bound (hy : 20 ≤ y) (hN : equiv_structure 0 y 0 N) (hq : equiv_structure 0 y 0 q) (hd : equiv_structure 0 y 0 d)
    (ht : equiv_structure 0 y 0 t) (hu : equiv_structure 0 y 0 u) : equiv_structure 4 y 340 (five_arg_natural_function_composition N q d t u) := by
  have four_element_fin_vector := @tower_bound_large_y 4 y hy
  have hk : equiv_structure 3 y 160 (5 * large_bound_to_eighth N q d t u ^ 2) :=
    ((tower_bound_large_y (h := 3) hy 5).mul ((five_param_level3_150_bound hy hN hq hd ht hu).pow 2)).mono (by decide)
  have hs : equiv_structure 3 y 190 (combined_degree_bound_bounded_height_framework (5 * large_bound_to_eighth N q d t u ^ 2)) := (base_bound (by omega) hk.shift_y).shift_y_back.mono (by decide)
  have hB : equiv_structure 4 y 320 (tower_double_exp_bound.auxiliary_bound_gaussian_theta_transformations (combined_degree_bound_bounded_height_framework (5 * large_bound_to_eighth N q d t u ^ 2))) :=
    (tower_double_exp_bound.inductive_step_tower_bound (by omega) hs.shift_y).shift_y_back.mono (by decide)
  exact ((((((hB.add (four_element_fin_vector 1)).mul (hs.up.add (four_element_fin_vector 1))).add (four_element_fin_vector 1)).mul
    ((five_param_level1_90_bound hy hN hq hd ht hu).up.up.up.add (four_element_fin_vector 1))).add (hu.up.up.up.up.add (four_element_fin_vector 1))).add
    (((four_element_fin_vector 6).mul (hd.up.up.up.up.pow 2)).mul (hN.up.up.up.up.pow 2))).mono (by decide)

theorem extended_params_level4_370_bound (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (hs : equiv_structure 0 y 10 s) (hu : equiv_structure 0 y 20 u) :
    equiv_structure 4 y 370 (subspace_theorem_parameter five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) n (n + 1) d s u) := by
  have c := @tower_bound_large_y 0 y hy
  have four_element_fin_vector := @tower_bound_large_y 4 y hy
  have quadratic_form_real_part_nonnegativity : equiv_structure 0 y 0 n := equiv_structure_from_linear_bound hn
  have moller_character_formula : equiv_structure 0 y 0 d := equiv_structure_from_linear_bound hd
  have hR : equiv_structure 0 y 0 ((n + 1) ^ n) := power_bound_growth_bound_monotonicity (by omega) (by omega) hn
  have hnR : equiv_structure 0 y 10 (n + (n + 1) + 1) := ((quadratic_form_real_part_nonnegativity.add (quadratic_form_real_part_nonnegativity.add (c 1))).add (c 1)).mono (by decide)
  have height_one_spectrum_of_maximal : equiv_structure 0 y 20 (2 * (n + (n + 1) + 1) * (s + 1) - 1) :=
    ((((c 2).mul hnR).mul (hs.add (c 1))).weight_dominate (Nat.sub_le _ _)).mono (by decide)
  have h_subgroup_le := fun k =>
    (five_param_level4_340_bound (y := y + 20) (by omega)
      ((equiv_structure_from_power_of_two_bound ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right two_pos hn)) :
        equiv_structure 0 y 0 (n.choose k)).mono (by decide)).shift_y
      (hR.mono (by decide)).shift_y (moller_character_formula.mono (by decide)).shift_y height_one_spectrum_of_maximal.shift_y hu.shift_y).shift_y_back
  have hsum := Finset.sum_le_card_nsmul (Finset.range n)
    (fun k => five_arg_natural_function_composition (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) _
    fun k _ => h_subgroup_le k
  have h_energy_sum : equiv_structure 4 y 362 (∑ k ∈ Finset.range n,
      five_arg_natural_function_composition (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) :=
    (((equiv_structure_from_linear_bound hn : equiv_structure 4 y 0 n).mul (le_rfl : equiv_structure 4 y (20 + 340) _)).weight_dominate
      (hsum.trans_eq (by rw [Finset.card_range, smul_eq_mul]))).mono (by decide)
  have valuation_bound_3 : equiv_structure 0 y 12 (six_times_product_bound n (n + 1) d) :=
    ((c 6).mul ((((quadratic_form_real_part_nonnegativity.add (c 1)).pow 2).mul ((moller_character_formula.add (c 1)).pow 2)).mul ((hR.add moller_character_formula).add (c 2)))).mono
      (by decide)
  have hCe : equiv_structure 0 y 10 (exp_poly_linear_combo two_d_times_d_plus_one n (n + 1) d) :=
    ((((power_bound_growth_bound_monotonicity (by omega) (by omega) hn : equiv_structure 0 y 0 (2 ^ n)).mul quadratic_form_real_part_nonnegativity).add (quadratic_form_real_part_nonnegativity.pow 2)).add
      (quadratic_form_real_part_nonnegativity.mul (((c 2).mul moller_character_formula).mul (moller_character_formula.add (c 1))))).mono (by decide)
  have h_log_factorial_bound : equiv_structure 0 y 0 n.factorial :=
    (power_bound_growth_bound_monotonicity (by omega) (by omega) hn : equiv_structure 0 y 0 (n ^ n)).weight_dominate (Nat.factorial_le_pow n)
  have hsq := ((quadratic_form_real_part_nonnegativity.add (quadratic_form_real_part_nonnegativity.add (c 1))).add (c 2)).pow 2
  have hpre := ((((((valuation_bound_3.add hCe).add (c 1)).mul hsq).mul (moller_character_formula.add (c 1))).mul (h_log_factorial_bound.add (c 1))).mul (hs.add (c 1)))
  exact (hpre.up.up.up.up.mul ((four_element_fin_vector 1).add h_energy_sum)).mono (by decide)

theorem extended_params_level4_380_bound (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (ht : equiv_structure 0 y 0 t) :
    equiv_structure 4 y 380
      (helper_composition_with_zero_function five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two n d t) := by
  have c := @tower_bound_large_y 0 y hy
  have four_element_fin_vector := @tower_bound_large_y 4 y hy
  have quadratic_form_real_part_nonnegativity : equiv_structure 0 y 0 n := equiv_structure_from_linear_bound hn
  have moller_character_formula : equiv_structure 0 y 0 d := equiv_structure_from_linear_bound hd
  have hR : equiv_structure 0 y 0 ((n + 1) ^ n) := power_bound_growth_bound_monotonicity (by omega) (by omega) hn
  have hnR : equiv_structure 0 y 10 (n + (n + 1) + 1) := ((quadratic_form_real_part_nonnegativity.add (quadratic_form_real_part_nonnegativity.add (c 1))).add (c 1)).mono (by decide)
  have hs : equiv_structure 0 y 10 (n ^ 2 * (t + 1) - 1) :=
    (((quadratic_form_real_part_nonnegativity.pow 2).mul (ht.add (c 1))).weight_dominate (Nat.sub_le _ _)).mono (by decide)
  have hu : equiv_structure 0 y 20 (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1) :=
    ((((((c 2).mul hR).mul (quadratic_form_real_part_nonnegativity.pow 2)).mul hnR).mul (ht.add (c 1))).weight_dominate (Nat.sub_le _ _)).mono (by decide)
  have valuation_bound_3 : equiv_structure 0 y 12 (six_times_product_bound n (n + 1) d) :=
    ((c 6).mul ((((quadratic_form_real_part_nonnegativity.add (c 1)).pow 2).mul ((moller_character_formula.add (c 1)).pow 2)).mul ((hR.add moller_character_formula).add (c 2)))).mono
      (by decide)
  have h_monomial_decomp : equiv_structure 0 y 20 (cubic_exp_bound six_times_product_bound n (n + 1) d) :=
    ((quadratic_form_real_part_nonnegativity.mul valuation_bound_3).add ((((c 16).mul (hR.add (c 1))).mul (power_bound_growth_bound_monotonicity (by omega) (by omega) hn :
      equiv_structure 0 y 0 (2 ^ n))).mul ((quadratic_form_real_part_nonnegativity.add (c 1)).pow 3))).mono (by decide)
  have hB : equiv_structure 0 y 40 ((six_times_product_bound n (n + 1) d + cubic_exp_bound six_times_product_bound n (n + 1) d + two_d_plus_two d + 1) *
      (0 + 1) * (n + (n + 1) + 1) * (d + 1) * ((n + 1) ^ n + 1)) :=
    (((((((valuation_bound_3.add h_monomial_decomp).add ((c 2).mul moller_character_formula |>.add (c 2))).add (c 1)).mul ((c 0).add (c 1))).mul hnR).mul
      (moller_character_formula.add (c 1))).mul (hR.add (c 1))).mono (by decide)
  have hG := extended_params_level4_370_bound hy hn hd hs hu
  exact ((((((c 8).mul (quadratic_form_real_part_nonnegativity.pow 2)).mul (ht.add (c 1))).mul hB).up.up.up.up.mul (hG.add (four_element_fin_vector 1))).add
    (((power_bound_growth_bound_monotonicity (by omega) (by omega) hn : equiv_structure 0 y 0 (4 ^ n)).mul quadratic_form_real_part_nonnegativity).mul
      ((((c 2).mul (c 0)).add quadratic_form_real_part_nonnegativity).add (c 1))).up.up.up.up).mono (by decide)

theorem nested_level4_400_bound (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    equiv_structure 4 y 400 (bound_A_shifted (helper_composition_with_zero_function five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound)
      two_d_plus_two) n d 0) := by
  have c := @tower_bound_large_y 0 y hy
  have ht : equiv_structure 0 y 10 ((0 + 1) * (n.choose 2 + 1)) :=
    (((c 0).add (c 1)).mul ((equiv_structure_from_power_of_two_bound ((Nat.choose_le_two_pow n 2).trans
      (Nat.pow_le_pow_right two_pos hn)) : equiv_structure 0 y 0 (n.choose 2)).add (c 1))).mono (by decide)
  have hA := (extended_params_level4_380_bound (y := y + 10) (n := n) (d := d) (by omega) (by omega) (by omega) ht.shift_y).shift_y_back
  exact ((hA.add (((tower_bound_large_y (h := 4) hy 2).mul (equiv_structure_from_linear_bound hn)).mul (equiv_structure_from_linear_bound hn)))).mono
    (by decide)

theorem nested_exponent_level4_420_bound {e : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (he : e ≤ y) (hd : d ≤ y) :
    equiv_structure 4 y 420 (explicit_constant_formula_height_and_lattice_definitions (bound_A_shifted (helper_composition_with_zero_function five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound)
      two_d_plus_two)) doubled_count_formula n e d) := by
  have c := @tower_bound_large_y 0 y hy
  have c1 := @tower_bound_large_y 1 y hy
  have four_element_fin_vector := @tower_bound_large_y 4 y hy
  have moller_character_formula : equiv_structure 0 y 0 d := equiv_structure_from_linear_bound hd
  have hK : equiv_structure 1 y 20 (doubled_count_formula d) :=
    (((c1 2).mul moller_character_formula.up).mul ((moller_character_formula.up.mul ((((c 2).mul (power_bound_growth_bound_monotonicity (by omega) (by omega) hd :
      equiv_structure 0 y 0 (6 ^ d))).add (c 1)).up.pow_step (moller_character_formula.add (c 1)))).add (c1 1))).mono (by decide)
  have hM : equiv_structure 4 y 400 (sup_A_k_d (bound_A_shifted (helper_composition_with_zero_function five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one)
      (cubic_exp_bound six_times_product_bound) two_d_plus_two)) n d) := by
    unfold sup_A_k_d
    exact Finset.sup_le fun m hm => nested_level4_400_bound hy ((Finset.mem_range.1 hm).le.trans hn) hd
  have square_cubic_bound : equiv_structure 4 y 0 n := equiv_structure_from_linear_bound hn
  have bounded_rational_projection_from_linear_map : equiv_structure 4 y 0 e := equiv_structure_from_linear_bound he
  have residue_ring_homomorphism := hK.up.up.up
  have p := (four_element_fin_vector 2).mul ((square_cubic_bound.pow 2).add (four_element_fin_vector 2))
  exact ((((four_element_fin_vector 2).mul residue_ring_homomorphism).mul ((p.mul ((square_cubic_bound.add (four_element_fin_vector 1)).add (square_cubic_bound.mul bounded_rational_projection_from_linear_map))).add hM)).add
    ((residue_ring_homomorphism.mul ((p.mul square_cubic_bound).mul bounded_rational_projection_from_linear_map)).pow 2)).mono (by decide)

theorem height_bound_composition_inequality (n e d : ℕ) :
    explicit_constant_formula_height_and_lattice_definitions (bound_A_shifted (helper_composition_with_zero_function five_arg_natural_function_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound)
      two_d_plus_two)) doubled_count_formula n e d ≤ double_exponential_tower_bound n e d := by
  have key := nested_exponent_level4_420_bound (n := n) (e := e) (d := d) (y := n + e + d + 20) (by omega) (by omega) (by omega) (by omega)
  unfold double_exponential_tower_bound
  rw [show n + e + d + 440 = n + e + d + 20 + 420 by omega]
  exact key

end growth_bound_monotonicity

theorem vanishing_bound_uniform_instance : vanishing_bound_uniform double_exponential_tower_bound := fun n e d =>
  vanishing_sum_bound_monotone_in_constant (vanishing_bound_via_nested_composition n e d) (growth_bound_monotonicity.height_bound_composition_inequality n e d)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
