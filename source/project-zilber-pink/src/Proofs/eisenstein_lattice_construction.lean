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

def onepoint_image_finset_probabilistic_independence_bounds : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem det_eq_one_eisenstein_lattice_construction (v : Fin 3) : (onepoint_image_finset_probabilistic_independence_bounds v).det = 1 := by
  fin_cases v <;> simp [onepoint_image_finset_probabilistic_independence_bounds, Matrix.det_fin_two]
theorem det_nonzero_over_Q (v : Fin 3) : (matrix_map_int_to_ring ℚ (onepoint_image_finset_probabilistic_independence_bounds v)).det ≠ 0 := by
  rw [matrix_map_int_to_ring, ← Int.cast_det, det_eq_one_eisenstein_lattice_construction]
  simp
theorem norm_le_one_eisenstein_lattice_construction (v : Fin 3) : matrix_max_abs_entry (onepoint_image_finset_probabilistic_independence_bounds v) ≤ 1 := by
  fin_cases v <;> decide
namespace four_distinct_indices
variable {a b c : ℕ} {E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M 4} {R₀ R₁ : ℕ} {ν : geometric_data A} (h : four_distinct_indices a b c E R₀ R₁ ν)
include h

theorem first_row_entry (v : Fin 3) : matrix_map_int_to_ring ℚ (onepoint_image_finset_probabilistic_independence_bounds v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.row_at_label v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [onepoint_image_finset_probabilistic_independence_bounds]
theorem reduced_matrix_construction : Pairwise fun v w : Fin 3 => matrix_map_int_to_ring ℚ (onepoint_image_finset_probabilistic_independence_bounds v) 0 0 * matrix_map_int_to_ring ℚ (onepoint_image_finset_probabilistic_independence_bounds w) 0 1 ≠
    matrix_map_int_to_ring ℚ (onepoint_image_finset_probabilistic_independence_bounds v) 0 1 * matrix_map_int_to_ring ℚ (onepoint_image_finset_probabilistic_independence_bounds w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [onepoint_image_finset_probabilistic_independence_bounds] at hvw ⊢
def scaled_cardinality : bounded_matrix_family A 3 :=
  ⟨⟨fun v => matrix_map_int_to_ring ℚ (onepoint_image_finset_probabilistic_independence_bounds v), det_nonzero_over_Q, h.reduced_matrix_construction, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩,
    onepoint_image_finset_probabilistic_independence_bounds, fun _ => rfl, det_eq_one_eisenstein_lattice_construction, fun _ => h.fin _, 1, norm_le_one_eisenstein_lattice_construction⟩

theorem volume_equals_three_R0 : h.scaled_cardinality.is_real_vector = 3 * R₀ := by
  simp [scaled_cardinality, matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector]
theorem le_bound_three_step_matrix_construction (e : ℕ) (v : Fin 3) :
    h.scaled_cardinality.atom_collection e ≤ negated_fin_embedding (matrix_map_int_to_ring ℚ (onepoint_image_finset_probabilistic_independence_bounds v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
theorem lattice_function_decomposition {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.atom_collection e =
      h.scaled_cardinality.atom_collection e ⊓ (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁).preimage_2 (matrix_map_int_to_ring ℚ (ev_add_eq_sum_D (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [recursive_decomposition_of E h.scaled_cardinality.tomatrix_step_function_data_structure h.first_row_entry (fun _ => rfl)
      (fun v => by fin_cases v <;> simp [scaled_cardinality, h.range]) e, cast_int_to_rat he, hR,
    eq_pullback (Nat.cast_ne_zero.2 h.c_is_nonzero) (E.det _) (congrFun h.row_at_label (Fin.last 3))
      (hR ▸ h.z3_satisfies_R1) he]
  rfl
theorem prime_at_least_two : 2 * R₁ ≤ 2 * E.is_real_vector := by
  rw [h.is_real_vector]
  omega
theorem surj_onto_image :
    g_S_bound (fromCols (ev_add_eq_sum_D (a : ℤ) c (2 * R₁) (2 * E.is_real_vector))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (finsum_is_O_of_each_is_O (h.scaled_cardinality.atom_collection (2 * E.is_real_vector)) (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁)) = ⊤ := by
  refine rank_condition_implies_top _ ?_
  rw [← h.lattice_function_decomposition h.prime_at_least_two, cardinality_formula_for _ le_rfl, cardinality_formula_for _ (by rw [h.volume_equals_three_R0, h.is_real_vector]; omega),
    cardinality_of_eisenstein_lattice_construction h.z3_satisfies_R1, h.volume_equals_three_R0]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, scaled_cardinality, h.range, h.is_real_vector, A.mass]
  ring
variable (d : entropy_structure A)

include d in
theorem log_sum_inequality_rank_three_eisenstein_bound_3 :
    A.power_param a (E.z 3) (E.z 0) + A.power_param b (E.z 3) (E.z 1) + A.power_param c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁)) ≤
    ∑ ℓ ∈ prime_count_in_range a ∪ prime_count_in_range b ∪ prime_count_in_range c, Real.log ℓ * A.local_relative_measure ℓ
      (fromCols (ev_add_eq_sum_D (a : ℤ) c (2 * R₁) (2 * E.is_real_vector)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (finsum_is_O_of_each_is_O (h.scaled_cardinality.atom_collection (2 * E.is_real_vector)) (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁)) := by
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (boolean_component_weight : onepoint_image_finset_probabilistic_independence_bounds v 0 0 * a + onepoint_image_finset_probabilistic_independence_bounds v 0 1 * c = (u : ℤ)) := by
    have := log_weighted_sum_inequality d (field_element_membership _ h.scaled_cardinality.fin _) (h.fin _) (h.fin 3) h.z3_satisfies_R1 (det_eq_one_eisenstein_lattice_construction v)
      (h.le_bound_three_step_matrix_construction _ v) h.surj_onto_image hu fun j i => by rw [← boolean_component_weight]; exact entry_divisibility h.prime_at_least_two _ _ j i
    rwa [weighted_sum_linear_function h.z3_satisfies_R1 (R₀ - (E.z v.castSucc).step_mean) 1
      (f := fun j => (R₀ : ℝ) - j - (E.z v.castSucc).step_mean) fun j => by ring, one_mul] at this
  have ha := key 0 a h.a_is_nonzero (by simp [onepoint_image_finset_probabilistic_independence_bounds])
  have hb := key 1 b h.b_is_nonzero (by simp [onepoint_image_finset_probabilistic_independence_bounds]; have := h.add; omega)
  have hc := key 2 c h.c_is_nonzero (by simp [onepoint_image_finset_probabilistic_independence_bounds])
  simp only [Fin.reduceCastSucc] at ha hb hc
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨coprime_prime_sets_disjoint h.a_is_nonzero h.c_is_nonzero h.a_c_coprime,
    coprime_prime_sets_disjoint h.b_is_nonzero h.c_is_nonzero h.b_c_coprime_rank_three_eisenstein_bound⟩),
    Finset.sum_union (coprime_prime_sets_disjoint h.a_is_nonzero h.b_is_nonzero h.distance_bound_for_approximants_probabilistic_independence_bounds)]
  linarith
theorem congr_ae_exp {m : ℝ} (h_entropy_bound_5 : d.entropy_adjusted_by_matrix (step_submodule_from_function (E.z 0) R₀) (power_matrix_unit_fin (c / a) R₀) ≤
      (E.z 0).step_mean * Real.log (c / a) + m) :
    d.degree_plus_weighted_log ν (h.scaled_cardinality.atom_collection (2 * E.is_real_vector)) - d.corrected_integral_def ν (E.z 3) + A.power_param a (E.z 3) (E.z 0) +
        A.power_param b (E.z 3) (E.z 1) + A.power_param c (E.z 3) (E.z 2) + d.cross_entropy_sum (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.is_real_vector + ∑ v, (E.z v).step_mean) * (R₁ - (E.z 3).step_mean) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.is_real_vector + R₀)) + entropy_bound_m (2 * E.is_real_vector + 2 * R₁) +
          2 * R₁ * (m + 3 * entropy_bound_m (4 * R₀ + 3)) +
          3 * entropy_bound_m ((2 * R₀ + 2) * (2 * R₁) + (2 * E.is_real_vector + 2 * R₁))) ≤
      d.degree_plus_weighted_log ν (E.atom_collection (2 * E.is_real_vector)) := by
  have hΓ := field_element_membership _ h.scaled_cardinality.fin (2 * E.is_real_vector)
  have hS : A.sub_module_closure_inductive (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁) := fintype_submodule_property fun j => (h.fin 3).2 _
  have hs := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨h.divisor_disjoint_from_supp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _) h.a_is_nonzero,
      h.divisor_disjoint_from_supp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _) h.b_is_nonzero⟩,
      h.divisor_disjoint_from_supp (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.c_is_nonzero⟩
  have weight_le_of_val_zero_le := h.le_bound_three_step_matrix_construction (2 * E.is_real_vector) 0
  rw [show matrix_map_int_to_ring ℚ (onepoint_image_finset_probabilistic_independence_bounds 0) = 1 by simp [onepoint_image_finset_probabilistic_independence_bounds], bool_fin_index_equals_step_submodule] at weight_le_of_val_zero_le
  have top := h.surj_onto_image
  rw [g_S_bound, int_matrix_map_from_cols, sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, cast_int_to_rat h.prime_at_least_two] at top
  obtain ⟨q, hq, boolean_component_weight⟩ := main_lattice_estimate d h.a_pos (by have := h.add; omega) h.prime_at_least_two hΓ (h.fin 0) (h.int 0)
    (h.fin 3) weight_le_of_val_zero_le top h_entropy_bound_5
  have height_ineq_prime_sum := main_inequality_bound_eisenstein_lattice_construction d _ ν hΓ hS h.surj_onto_image _ hs hq
  rw [← h.lattice_function_decomposition h.prime_at_least_two, cast_int_to_rat h.prime_at_least_two] at height_ineq_prime_sum
  have degree_weighted_log_eq : d.degree_plus_weighted_log ν (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁) = -d.corrected_integral_def ν (E.z 3) := by
    rw [matrix_step_filtration_foundations.reverse_window_sequence, d.degree_of_direct_sum_decomposition ν fun j => (h.fin 3).2 _, d.height_as_finite_sum_of_step ν (h.fin 3) h.z3_satisfies_R1, neg_neg,
      sum_Ioc_reindex_matrix_submodule_construction_3 R₁ fun x => d.degree_plus_weighted_log ν ((E.z 3).step x)]
  have loc := h.log_sum_inequality_rank_three_eisenstein_bound_3 d
  have corollary_Q : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h.b_is_nonzero
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.c_is_nonzero
  rw [Real.log_div hc0.ne' (Nat.cast_ne_zero.2 h.a_is_nonzero)] at boolean_component_weight
  have hsum : ∑ j, sub_mod_rank (E.z 3) R₁ j * ((2 * E.is_real_vector : ℕ) * Real.log 2 +
      ((2 * E.is_real_vector : ℕ) - 1 - j) * Real.log c -
        (R₀ - j - (E.z 0).step_mean) * (Real.log c - Real.log a)) = _ :=
    weighted_sum_linear_function h.z3_satisfies_R1 ((2 * E.is_real_vector : ℕ) * Real.log 2 + ((2 * E.is_real_vector : ℕ) - 1) * Real.log c -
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
  have bad_reduction_condition : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have good_point_structure_analytic_rigidity_jet_transfer := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (absolute_value_leq_norm (h.int 1) : |(E.z 1).step_mean| ≤ R₀)
  have h_mu_bound := abs_le.1 (absolute_value_leq_norm h.z3_satisfies_R1)
  have M0 := weight_sum_nonneg (z := E.z 3) (R := R₁)
  have good_point_struct := weight_sum_upper_bound_eisenstein_lattice_construction (z := E.z 3) (R := R₁)
  have zero_pos_def := sub_nonneg.2 h_mu_bound.2
  have D1 : (R₁ : ℝ) - (E.z 3).step_mean ≤ 2 * R₁ := by linarith
  have schwarz_form_and_metric_smoothness := sub_nonneg.2 μ1.2
  have solve_linear_system := mul_le_mul_of_nonneg_right (by linarith : Real.log c - Real.log 2 ≤ Real.log b)
    (mul_nonneg schwarz_form_and_metric_smoothness zero_pos_def)
  have zmod_two := mul_le_mul_of_nonneg_right h_log_le M0
  have uniform_scaling_bound := mul_le_mul_of_nonneg_left good_point_struct good_point_structure_analytic_rigidity_jet_transfer
  have surjectivity_from_section :=
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).step_mean) ^ 2 ≤ 4 * R₁ ^ 2) good_point_structure_analytic_rigidity_jet_transfer
  have compactness_and_coefficient_bounds := mul_nonneg good_point_structure_analytic_rigidity_jet_transfer zero_pos_def
  have prime_ideal_from_open_set := mul_le_mul_of_nonneg_left (mul_le_mul D1
    (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).step_mean ≤ 8 * R₀ + 2 * R₁) (by linarith)
    (by positivity)) L2
  push_cast [h.is_real_vector, Fintype.card_fin, Fin.sum_univ_four] at boolean_component_weight height_ineq_prime_sum ⊢
  linarith
end four_distinct_indices
end eisenstein_lattice_construction
end entropy_decomposition_determinant
