module

public import Proofs.eisenstein_triple_coprime
public import Proofs.eisenstein_lattice_bound
public import Proofs.tiling_lattice_padic_bound
public import Proofs.eisenstein_lattice_estimate

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_3 Matrix matroid_structure_entropy_decomposition_determinant_4.Sub
variable {A : matroid_structure_entropy_decomposition_determinant_3}

def threshold_Y_S : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem det_eq_one_eisenstein_lattice_construction (v : Fin 3) : (threshold_Y_S v).det = 1 := by
  fin_cases v <;> simp [threshold_Y_S, Matrix.det_fin_two]
theorem det_nonzero_over_Q (v : Fin 3) : (matrix_map_int_to_ring ℚ (threshold_Y_S v)).det ≠ 0 := by
  rw [matrix_map_int_to_ring, ← Int.cast_det, det_eq_one_eisenstein_lattice_construction]
  simp
theorem norm_le_one_eisenstein_lattice_construction (v : Fin 3) : matrix_max_abs_entry (threshold_Y_S v) ≤ 1 := by
  fin_cases v <;> decide
namespace four_distinct_indices
variable {a b c : ℕ} {E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M 4} {R₀ R₁ : ℕ} {ν : geometric_data A} (h : four_distinct_indices a b c E R₀ R₁ ν)
include h

theorem first_row_entry (v : Fin 3) : matrix_map_int_to_ring ℚ (threshold_Y_S v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.diagonal_product v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [threshold_Y_S]
theorem reduced_matrix_construction : Pairwise fun v w : Fin 3 => matrix_map_int_to_ring ℚ (threshold_Y_S v) 0 0 * matrix_map_int_to_ring ℚ (threshold_Y_S w) 0 1 ≠
    matrix_map_int_to_ring ℚ (threshold_Y_S v) 0 1 * matrix_map_int_to_ring ℚ (threshold_Y_S w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [threshold_Y_S] at hvw ⊢
def scaled_cardinality : bounded_matrix_family A 3 :=
  ⟨⟨fun v => matrix_map_int_to_ring ℚ (threshold_Y_S v), det_nonzero_over_Q, h.reduced_matrix_construction, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩,
    threshold_Y_S, fun _ => rfl, det_eq_one_eisenstein_lattice_construction, fun _ => h.fin _, 1, norm_le_one_eisenstein_lattice_construction⟩

theorem volume_equals_three_R0 : h.scaled_cardinality.total_rank_sum = 3 * R₀ := by
  simp [scaled_cardinality, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum]
theorem le_bound_three_step_matrix_construction (e : ℕ) (v : Fin 3) :
    h.scaled_cardinality.step_infimum_submodule e ≤ slope_at_prime (matrix_map_int_to_ring ℚ (threshold_Y_S v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
theorem lattice_function_decomposition {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.step_infimum_submodule e =
      h.scaled_cardinality.step_infimum_submodule e ⊓ (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁).preimage_2 (matrix_map_int_to_ring ℚ (truncated_binomial_matrix (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [recursive_decomposition_of E h.scaled_cardinality.tomatrix_step_function_data_structure h.first_row_entry (fun _ => rfl)
      (fun v => by fin_cases v <;> simp [scaled_cardinality, h.range]) e, cast_int_to_rat he, hR,
    eq_pullback (Nat.cast_ne_zero.2 h.c_is_nonzero) (E.det _) (congrFun h.diagonal_product (Fin.last 3))
      (hR ▸ h.z3_satisfies_R1) he]
  rfl
theorem prime_at_least_two : 2 * R₁ ≤ 2 * E.total_rank_sum := by
  rw [h.total_rank_sum]
  omega
theorem curry_factorizes_through_a :
    g_S_bound (fromCols (truncated_binomial_matrix (a : ℤ) c (2 * R₁) (2 * E.total_rank_sum))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (add_bounded_sub_properties (h.scaled_cardinality.step_infimum_submodule (2 * E.total_rank_sum)) (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁)) = ⊤ := by
  refine rank_condition_implies_top _ ?_
  rw [← h.lattice_function_decomposition h.prime_at_least_two, cardinality_formula_for _ le_rfl, cardinality_formula_for _ (by rw [h.volume_equals_three_R0, h.total_rank_sum]; omega),
    cardinality_of_eisenstein_lattice_construction h.z3_satisfies_R1, h.volume_equals_three_R0]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, scaled_cardinality, h.range, h.total_rank_sum, A.mass]
  ring
variable (d : entropy_structure A)

include d in
theorem log_sum_inequality_rank_three_eisenstein_bound_3 :
    A.defect_term a (E.z 3) (E.z 0) + A.defect_term b (E.z 3) (E.z 1) + A.defect_term c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁)) ≤
    ∑ ℓ ∈ prime_factors_finset_eisenstein_lattice_construction a ∪ prime_factors_finset_eisenstein_lattice_construction b ∪ prime_factors_finset_eisenstein_lattice_construction c, Real.log ℓ * A.local_relative_measure ℓ
      (fromCols (truncated_binomial_matrix (a : ℤ) c (2 * R₁) (2 * E.total_rank_sum)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (add_bounded_sub_properties (h.scaled_cardinality.step_infimum_submodule (2 * E.total_rank_sum)) (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁)) := by
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (boolean_component_weight : threshold_Y_S v 0 0 * a + threshold_Y_S v 0 1 * c = (u : ℤ)) := by
    have := log_weighted_sum_inequality d (field_element_membership _ h.scaled_cardinality.fin _) (h.fin _) (h.fin 3) h.z3_satisfies_R1 (det_eq_one_eisenstein_lattice_construction v)
      (h.le_bound_three_step_matrix_construction _ v) h.curry_factorizes_through_a hu fun j i => by rw [← boolean_component_weight]; exact entry_divisibility h.prime_at_least_two _ _ j i
    rwa [weighted_sum_linear_function h.z3_satisfies_R1 (R₀ - (E.z v.castSucc).step_mean) 1
      (f := fun j => (R₀ : ℝ) - j - (E.z v.castSucc).step_mean) fun j => by ring, one_mul] at this
  have ha := key 0 a h.a_is_nonzero (by simp [threshold_Y_S])
  have hb := key 1 b h.b_is_nonzero (by simp [threshold_Y_S]; have := h.add; omega)
  have hc := key 2 c h.c_is_nonzero (by simp [threshold_Y_S])
  simp only [Fin.reduceCastSucc] at ha hb hc
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨coprime_prime_sets_disjoint h.a_is_nonzero h.c_is_nonzero h.a_coprime_to_c,
    coprime_prime_sets_disjoint h.b_is_nonzero h.c_is_nonzero h.b_c_coprime_rank_three_eisenstein_bound⟩),
    Finset.sum_union (coprime_prime_sets_disjoint h.a_is_nonzero h.b_is_nonzero h.bridge_backward_map)]
  linarith
theorem congr_ae_exp {m : ℝ} (h_entropy_bound_5 : d.entropy_adjusted_by_matrix (step_submodule_from_function (E.z 0) R₀) (power_matrix_unit_fin (c / a) R₀) ≤
      (E.z 0).step_mean * Real.log (c / a) + m) :
    d.degree_plus_weighted_log ν (h.scaled_cardinality.step_infimum_submodule (2 * E.total_rank_sum)) - d.corrected_integral_def ν (E.z 3) + A.defect_term a (E.z 3) (E.z 0) +
        A.defect_term b (E.z 3) (E.z 1) + A.defect_term c (E.z 3) (E.z 2) + d.cross_entropy_sum (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.total_rank_sum + ∑ v, (E.z v).step_mean) * (R₁ - (E.z 3).step_mean) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.total_rank_sum + R₀)) + entropy_bound_m (2 * E.total_rank_sum + 2 * R₁) +
          2 * R₁ * (m + 3 * entropy_bound_m (4 * R₀ + 3)) +
          3 * entropy_bound_m ((2 * R₀ + 2) * (2 * R₁) + (2 * E.total_rank_sum + 2 * R₁))) ≤
      d.degree_plus_weighted_log ν (E.step_infimum_submodule (2 * E.total_rank_sum)) := by
  have hΓ := field_element_membership _ h.scaled_cardinality.fin (2 * E.total_rank_sum)
  have hS : A.sub_module_closure_inductive (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁) := fintype_submodule_property fun j => (h.fin 3).2 _
  have hs := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨h.divisor_disjoint_from_supp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _) h.a_is_nonzero,
      h.divisor_disjoint_from_supp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _) h.b_is_nonzero⟩,
      h.divisor_disjoint_from_supp (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.c_is_nonzero⟩
  have weight_le_of_val_zero_le := h.le_bound_three_step_matrix_construction (2 * E.total_rank_sum) 0
  rw [show matrix_map_int_to_ring ℚ (threshold_Y_S 0) = 1 by simp [threshold_Y_S], bool_fin_index_equals_step_submodule] at weight_le_of_val_zero_le
  have top := h.curry_factorizes_through_a
  rw [g_S_bound, fromCols_commutes_with_rational_map, sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, cast_int_to_rat h.prime_at_least_two] at top
  obtain ⟨q, hq, boolean_component_weight⟩ := main_lattice_estimate d h.a_pos (by have := h.add; omega) h.prime_at_least_two hΓ (h.fin 0) (h.int 0)
    (h.fin 3) weight_le_of_val_zero_le top h_entropy_bound_5
  have height_ineq_prime_sum := main_inequality_bound_eisenstein_lattice_construction d _ ν hΓ hS h.curry_factorizes_through_a _ hs hq
  rw [← h.lattice_function_decomposition h.prime_at_least_two, cast_int_to_rat h.prime_at_least_two] at height_ineq_prime_sum
  have degree_weighted_log_eq : d.degree_plus_weighted_log ν (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁) = -d.corrected_integral_def ν (E.z 3) := by
    rw [matrix_step_filtration_foundations.reverse_window_sequence, d.degree_of_direct_sum_decomposition ν fun j => (h.fin 3).2 _, d.height_as_finite_sum_of_step ν (h.fin 3) h.z3_satisfies_R1, neg_neg,
      sum_Ioc_reindex_matrix_submodule_construction_3 R₁ fun x => d.degree_plus_weighted_log ν ((E.z 3).step x)]
  have loc := h.log_sum_inequality_rank_three_eisenstein_bound_3 d
  have corollary_Q : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h.b_is_nonzero
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.c_is_nonzero
  rw [Real.log_div hc0.ne' (Nat.cast_ne_zero.2 h.a_is_nonzero)] at boolean_component_weight
  have hsum : ∑ j, sub_mod_rank (E.z 3) R₁ j * ((2 * E.total_rank_sum : ℕ) * Real.log 2 +
      ((2 * E.total_rank_sum : ℕ) - 1 - j) * Real.log c -
        (R₀ - j - (E.z 0).step_mean) * (Real.log c - Real.log a)) = _ :=
    weighted_sum_linear_function h.z3_satisfies_R1 ((2 * E.total_rank_sum : ℕ) * Real.log 2 + ((2 * E.total_rank_sum : ℕ) - 1) * Real.log c -
      (R₀ - (E.z 0).step_mean) * (Real.log c - Real.log a)) (Real.log a) fun j => by ring
  rw [hsum] at boolean_component_weight
  have h_log_le : Real.log b ≤ Real.log c :=
    Real.log_le_log corollary_Q (Nat.cast_le.2 (by have := h.add; omega))
  have log_c_le_log_2b : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero corollary_Q.ne']
    exact Real.log_le_log hc0
      (by exact_mod_cast (by have := h.le; have := h.add; omega : c ≤ 2 * b))
  have L2 := Real.log_nonneg one_le_two
  have pair_relation_def : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have geometric_fiber_pullbacks : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have good_point_analytic_differentiability := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (absolute_value_leq_norm (h.int 1) : |(E.z 1).step_mean| ≤ R₀)
  have h_mu_bound := abs_le.1 (absolute_value_leq_norm h.z3_satisfies_R1)
  have M0 := weight_sum_nonneg (z := E.z 3) (R := R₁)
  have gram_determinant_properties := weight_sum_upper_bound_eisenstein_lattice_construction (z := E.z 3) (R := R₁)
  have zero_lt_D_one := sub_nonneg.2 h_mu_bound.2
  have D1 : (R₁ : ℝ) - (E.z 3).step_mean ≤ 2 * R₁ := by linarith
  have schwarz_form_and_metric_smoothness := sub_nonneg.2 μ1.2
  have product_term_definition := mul_le_mul_of_nonneg_right (by linarith : Real.log c - Real.log 2 ≤ Real.log b)
    (mul_nonneg schwarz_form_and_metric_smoothness zero_lt_D_one)
  have zmod_two := mul_le_mul_of_nonneg_right h_log_le M0
  have parameter_bundle_sections := mul_le_mul_of_nonneg_left gram_determinant_properties good_point_analytic_differentiability
  have coordinate_projection_convergence :=
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).step_mean) ^ 2 ≤ 4 * R₁ ^ 2) good_point_analytic_differentiability
  have compactness_and_coefficient_bounds := mul_nonneg good_point_analytic_differentiability zero_lt_D_one
  have multiset_summability_identities := mul_le_mul_of_nonneg_left (mul_le_mul D1
    (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).step_mean ≤ 8 * R₀ + 2 * R₁) (by linarith)
    (by positivity)) L2
  push_cast [h.total_rank_sum, Fintype.card_fin, Fin.sum_univ_four] at boolean_component_weight height_ineq_prime_sum ⊢
  linarith
end four_distinct_indices
end eisenstein_lattice_construction
end entropy_decomposition_determinant
