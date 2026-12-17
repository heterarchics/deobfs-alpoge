module

public import Proofs.eisenstein_triple_reduced
public import Proofs.lattice_rank_height
public import Proofs.scaled_point_padic_bound
public import Proofs.eisenstein_lattice_height

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open normed_smul_metric_space adelic_structure Matrix matroid_structure_entropy_decomposition_determinant_2.Sub
variable {A : adelic_structure}

def sl3_generators : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem generator_det_one (v : Fin 3) : (sl3_generators v).det = 1 := by fin_cases v <;> simp [sl3_generators]

theorem generator_det_nonzero_over_Q (v : Fin 3) : (matrix_map_int_to_ring ℚ (sl3_generators v)).det ≠ 0 := by
  rw [matrix_map_int_to_ring, ← Int.cast_det, generator_det_one]
  simp

theorem generator_word_length_bound (v : Fin 3) : matrix_max_abs_entry (sl3_generators v) ≤ 1 :=
  Finset.sup_le fun ⟨i, j⟩ _ => by fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [sl3_generators]

namespace four_distinct_indices
variable {a b c : ℕ} {E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M 4} {R₀ R₁ : ℕ} {ν : geometric_data A} (h : four_distinct_indices a b c E R₀ R₁ ν)
include h

theorem generator_entry_zero_eq (v : Fin 3) : matrix_map_int_to_ring ℚ (sl3_generators v) 0 = E.g v.castSucc 0 := by
  rw [congrFun h.prodLift_x v.castSucc]
  ext i
  fin_cases v <;> fin_cases i <;> simp [sl3_generators]

theorem reduced_matrix_construction : Pairwise fun v w : Fin 3 => matrix_map_int_to_ring ℚ (sl3_generators v) 0 0 * matrix_map_int_to_ring ℚ (sl3_generators w) 0 1 ≠
    matrix_map_int_to_ring ℚ (sl3_generators v) 0 1 * matrix_map_int_to_ring ℚ (sl3_generators w) 0 0 := fun v w hvw => by
  simpa only [h.generator_entry_zero_eq] using E.reduced_matrix_construction ((Fin.castSucc_injective 3).ne hvw)

def weighted_cardinality : bounded_matrix_family A 3 :=
  ⟨⟨fun v => matrix_map_int_to_ring ℚ (sl3_generators v), generator_det_nonzero_over_Q, h.reduced_matrix_construction, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩, sl3_generators,
    fun _ => rfl, generator_det_one, fun _ => h.fin _, 1, generator_word_length_bound⟩

theorem rank_three_degree_equals_three_R0 : h.weighted_cardinality.total_rank_sum = 3 * R₀ := by simp [weighted_cardinality, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum]

theorem rank_three_height_bound (e : ℕ) (v : Fin 3) : h.weighted_cardinality.step_infimum_submodule e ≤ pair_index_to_nat (matrix_map_int_to_ring ℚ (sl3_generators v)) (E.z v.castSucc) R₀ e := iInf_le _ v

theorem height_decomposition_at_threshold {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.step_infimum_submodule e = h.weighted_cardinality.step_infimum_submodule e ⊓ (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁).reindex_T (matrix_map_int_to_ring ℚ (truncated_binomial_matrix (a : ℤ) c (2 * R₁) e)) := by
  rw [decomposition_succ_eval_eq E h.weighted_cardinality.tomatrix_step_function_data_structure h.generator_entry_zero_eq (fun _ => rfl) (fun v => by rw [h.range]; fin_cases v <;> rfl),
    truncated_binomial_coe_int he, ← transformed_step_submodule_specific_matrix (Nat.cast_ne_zero.2 h.parameter_c_is_nonzero) (E.det 3) (congrFun h.prodLift_x 3) h.z3_satisfies_property_R1 he, h.range]
  rfl

theorem prime_at_least_two : 2 * R₁ ≤ 2 * E.total_rank_sum := by rw [h.total_rank_sum]; omega

theorem surjective_cover : mapped_sub (fromCols (truncated_binomial_matrix (a : ℤ) c (2 * R₁) (2 * E.total_rank_sum)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (sub_equiv_congr (h.weighted_cardinality.step_infimum_submodule (2 * E.total_rank_sum)) (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁)) = ⊤ := by
  refine rank_additivity_implies_top _ ?_
  rw [← h.height_decomposition_at_threshold h.prime_at_least_two, decomposition_eval_cardinality_formula E le_rfl, decomposition_eval_cardinality_formula h.weighted_cardinality.tomatrix_step_function_data_structure (by rw [h.rank_three_degree_equals_three_R0, h.total_rank_sum]; omega),
    step_submodule_cardinality_formula h.z3_satisfies_property_R1, h.rank_three_degree_equals_three_R0, A.mass, h.total_rank_sum]
  simp [weighted_cardinality, Fin.sum_univ_four, Fin.sum_univ_three, h.range]
  ring

variable (d : entropy_structure A)

include d in
theorem log_sum_inequality_rank_three_eisenstein_bound_2 :
    A.power_param a (E.z 3) (E.z 0) + A.power_param b (E.z 3) (E.z 1) + A.power_param c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁)) ≤
    ∑ ℓ ∈ prime_count_in_range a ∪ prime_count_in_range b ∪ prime_count_in_range c, Real.log ℓ * A.local_relative_measure ℓ
      (fromCols (truncated_binomial_matrix (a : ℤ) c (2 * R₁) (2 * E.total_rank_sum)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (sub_equiv_congr (h.weighted_cardinality.step_infimum_submodule (2 * E.total_rank_sum)) (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁)) := by
  have one := fun (v : Fin 3) {u : ℕ} (hu : u ≠ 0) (e : sl3_generators v 0 0 * a + sl3_generators v 0 1 * c = u) =>
    main_inequality_log d (mass_le_height_of_z_bound h.weighted_cardinality.tomatrix_step_function_data_structure h.weighted_cardinality.fin _) (h.fin v.castSucc) (h.fin 3) h.z3_satisfies_property_R1 (generator_det_one v)
      (h.rank_three_height_bound _ v) h.surjective_cover hu fun j i => e ▸ truncated_binomial_product_divisibility h.prime_at_least_two _ _ j i
  have h₀ := one 0 h.parameter_a_is_nonzero (by simp [sl3_generators])
  have h₁ := one 1 h.parameter_b_is_nonzero (by simp [sl3_generators, ← h.add])
  have h₂ := one 2 h.parameter_c_is_nonzero (by simp [sl3_generators])
  rw [linear_functional_step_complement h.z3_satisfies_property_R1 (R₀ - step_function_structure_entropy_decomposition_determinant.step_mean _) 1 fun _ => by rw [one_mul, sub_right_comm]] at h₀ h₁ h₂
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨coprime_prime_factors_disjoint h.parameter_a_is_nonzero h.parameter_c_is_nonzero h.a_and_c_are_coprime,
    coprime_prime_factors_disjoint h.parameter_b_is_nonzero h.parameter_c_is_nonzero h.b_and_c_are_coprime⟩), Finset.sum_union (coprime_prime_factors_disjoint h.parameter_a_is_nonzero h.parameter_b_is_nonzero h.frobenius_composition)]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at h₀ h₁ h₂
  linarith

theorem interval_index_set {m : ℝ} (h_entropy_bound_4 : d.entropy_adjusted_by_matrix (step_submodule_from_function (E.z 0) R₀) (power_matrix_unit_fin (c / a) R₀) ≤
      (E.z 0).step_mean * Real.log (c / a) + m) :
    d.degree_plus_weighted_log ν (h.weighted_cardinality.step_infimum_submodule (2 * E.total_rank_sum)) - d.deficiency_minus_weighted_log ν (E.z 3) + A.power_param a (E.z 3) (E.z 0) + A.power_param b (E.z 3) (E.z 1) +
        A.power_param c (E.z 3) (E.z 2) + d.cross_entropy_sum (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.total_rank_sum + ∑ v, (E.z v).step_mean) * (R₁ - (E.z 3).step_mean) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.total_rank_sum + R₀)) + entropy_bound_m (2 * E.total_rank_sum + 2 * R₁) + 2 * R₁ * (m + 3 * entropy_bound_m (4 * R₀ + 3)) +
          3 * entropy_bound_m ((2 * R₀ + 2) * (2 * R₁) + (2 * E.total_rank_sum + 2 * R₁))) ≤
      d.degree_plus_weighted_log ν (E.step_infimum_submodule (2 * E.total_rank_sum)) := by
  have hΓ := mass_le_height_of_z_bound h.weighted_cardinality.tomatrix_step_function_data_structure h.weighted_cardinality.fin (2 * E.total_rank_sum)
  have hS : ∀ j : Fin (2 * R₁), A.sub_module_closure_inductive ((E.z 3).step (R₁ - j)) := fun _ => (h.fin 3).2 _
  have surjective_cover := h.surjective_cover
  rw [mapped_sub, fromCols_rational_map_commutes, sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, truncated_binomial_coe_int h.prime_at_least_two] at surjective_cover
  have first : h.weighted_cardinality.step_infimum_submodule (2 * E.total_rank_sum) ≤ step_submodule_eisenstein_lattice_construction (E.z 0) R₀ (2 * E.total_rank_sum) := by
    simpa [sl3_generators, transformed_step_submodule_identity] using h.rank_three_height_bound (2 * E.total_rank_sum) 0
  obtain ⟨q, hq, real⟩ := main_height_estimate_eisenstein_lattice_construction d h.a_pos (h.add ▸ Nat.le_add_right a b) h.prime_at_least_two hΓ (h.fin 0) (h.int 0)
    (h.fin 3) first surjective_cover h_entropy_bound_4
  have height_ineq_prime_sum := height_inequality_with_prime_sum d _ ν hΓ (vanishing_pi_subunit hS) h.surjective_cover (prime_count_in_range a ∪ prime_count_in_range b ∪ prime_count_in_range c)
    (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨h.disjoint_divisor_support ⟨b * c * (a + c), by ring⟩ h.parameter_a_is_nonzero, h.disjoint_divisor_support ⟨a * c * (a + c), by ring⟩ h.parameter_b_is_nonzero⟩,
        h.disjoint_divisor_support ⟨a * b * (a + c), by ring⟩ h.parameter_c_is_nonzero⟩) hq
  have star : d.degree_plus_weighted_log ν (matrix_step_filtration_foundations.reverse_window_sequence (E.z 3) R₁) = -d.deficiency_minus_weighted_log ν (E.z 3) := by
    rw [d.defect_as_finite_sum ν (h.fin 3) h.z3_satisfies_property_R1, neg_neg, sum_Ioc_eq_sum_fin R₁ fun i => d.degree_plus_weighted_log ν ((E.z 3).step i)]
    exact d.degree_sum_over_family ν hS
  have loc := h.log_sum_inequality_rank_three_eisenstein_bound_2 d
  rw [← matrix_step_filtration_foundations.reverse_window_sequence, ← h.height_decomposition_at_threshold h.prime_at_least_two, star, truncated_binomial_coe_int h.prime_at_least_two, Fintype.card_fin, Fintype.card_fin] at height_ineq_prime_sum
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 h.a_pos
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.parameter_b_is_nonzero)
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.parameter_c_is_nonzero)
  have low : Real.log b ≤ Real.log c := Real.log_le_log hb (by exact_mod_cast h.add ▸ Nat.le_add_left b a)
  have high : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hb.ne']
    exact Real.log_le_log hc (by exact_mod_cast (by have := h.add; have := h.le; omega : c ≤ 2 * b))
  rw [Real.log_div hc.ne' ha.ne', linear_functional_step_complement h.z3_satisfies_property_R1 (((2 * E.total_rank_sum : ℕ) : ℝ) * Real.log 2 +
    (((2 * E.total_rank_sum : ℕ) : ℝ) - 1) * Real.log c - (R₀ - (E.z 0).step_mean) * (Real.log c - Real.log a)) (Real.log a)
    fun _ => by ring] at real
  obtain ⟨m₃, m₃'⟩ := abs_le.1 (abs_v_bounded_by_R h.z3_satisfies_property_R1)
  obtain ⟨m₁, m₁'⟩ := abs_le.1 (abs_v_bounded_by_R (h.int 1))
  simp only [Fin.castSucc_one] at m₁ m₁'
  have Υ : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have W : (R₀ - (E.z 1).step_mean) * (R₁ - (E.z 3).step_mean) - weighted_step_sum (E.z 3) R₁ ≤ 2 * R₀ * (2 * R₁) := by
    have := mul_le_mul (show R₀ - (E.z 1).step_mean ≤ 2 * R₀ by linarith) (show R₁ - (E.z 3).step_mean ≤ 2 * R₁ by linarith)
      (by linarith) (by positivity)
    linarith [weighted_step_sum_nonneg (z := E.z 3) (R := R₁)]
  have e₁ := mul_le_mul_of_nonneg_left W (sub_nonneg.2 low)
  have e₂ := mul_le_mul_of_nonneg_right (show Real.log c - Real.log b ≤ Real.log 2 by linarith)
    (show (0 : ℝ) ≤ 2 * R₀ * (2 * R₁) by positivity)
  have e₃ := mul_le_mul_of_nonneg_left (show R₁ - (E.z 3).step_mean ≤ 2 * R₁ by linarith)
    (show (0 : ℝ) ≤ 2 * E.total_rank_sum * Real.log 2 by positivity)
  have e₄ := mul_le_mul_of_nonneg_left (weighted_step_sum_upper_bound (z := E.z 3) (R := R₁)) Υ
  have e₅ := mul_le_mul_of_nonneg_left
    (show (R₁ - (E.z 3).step_mean) * (R₁ - 1 - (E.z 3).step_mean) ≤ 4 * R₁ ^ 2 by nlinarith) Υ
  have total_rank_sum : (E.total_rank_sum : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast h.total_rank_sum
  rw [Fin.sum_univ_four]
  push_cast at real
  rw [total_rank_sum] at real e₃ ⊢
  linarith

end four_distinct_indices
end eisenstein_lattice_construction
end entropy_decomposition_determinant
