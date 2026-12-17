module

public import Proofs.node_poly_submodule_lift
public import Proofs.weighted_sum_transform
public import Proofs.log_sieve_bound
public import Proofs.step_function_difference
public import Proofs.submodule_relation_props

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

namespace sub_unit_step_constructions

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem sub_unit_sum_decomposition {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) :
    finite_strict_complete_distance.is_pow_of_succ (sub_module_lift U) = ∑ v, ∑ m, finite_strict_complete_distance.is_pow_of_succ (U v m) := by
  unfold sub_module_lift
  rw [finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank]
  simp only [matrix_step_filtration_foundations.card_pi_unit_eq_sum]

theorem sum_over_fin_two (f : Fin (2 * 1) → ℝ) : ∑ m, f m = f ⟨0, by norm_num⟩ + f ⟨1, by norm_num⟩ :=
  Fin.sum_univ_two f

def step_zero_sub_unit (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => if (m : ℕ) = 0 then ⊥ else (z v).step 0

def constant_top_bottom_sub_unit : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun _ m => if (m : ℕ) = 0 then ⊥ else ⊤

def reversed_step_sub_unit (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => (z v).step (((1 : ℕ) : ℝ) - m)

theorem step_one_equals_reversed_sub_unit (z : Fin k → A.M.F) : step_sub_module z 1 = sub_module_lift (reversed_step_sub_unit z) := rfl

theorem measure_of_three_sub_unit_constructions (z : Fin k → A.M.F) :
    finite_strict_complete_distance.is_pow_of_succ (sub_module_lift (reversed_step_sub_unit z)) = ∑ v, (finite_strict_complete_distance.is_pow_of_succ ((z v).step 1) + finite_strict_complete_distance.is_pow_of_succ ((z v).step 0)) ∧
    finite_strict_complete_distance.is_pow_of_succ (sub_module_lift (step_zero_sub_unit z)) = ∑ v, finite_strict_complete_distance.is_pow_of_succ ((z v).step 0) ∧
    finite_strict_complete_distance.is_pow_of_succ (sub_module_lift (constant_top_bottom_sub_unit (A := A) (k := k))) = ∑ _v : Fin k, (1 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_unit_sum_decomposition]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_over_fin_two]
    simp [reversed_step_sub_unit]
  · rw [sub_unit_sum_decomposition]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_over_fin_two]
    simp [step_zero_sub_unit, finite_strict_complete_distance.rank_bot_zero]
  · rw [sub_unit_sum_decomposition]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_over_fin_two]
    simp [constant_top_bottom_sub_unit, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_top_formula, A.toadmissible_structure_entropy_decomposition_determinant.mass]

theorem step_measure_bounded_by_one (y : A.M.F) (a : ℝ) : finite_strict_complete_distance.is_pow_of_succ (y.step a) ≤ 1 := by
  calc finite_strict_complete_distance.is_pow_of_succ (y.step a) ≤ finite_strict_complete_distance.is_pow_of_succ (⊤ : A.M.Sub Unit) := finite_strict_complete_distance.rank_monotone_in_naturals le_top
    _ = 1 := by simp [finite_strict_complete_distance.rank_top_formula, A.toadmissible_structure_entropy_decomposition_determinant.mass]

theorem deep_decomposition (z : Fin k → A.M.F) (hz : ∀ v, A.finite_step_range_condition (z v)) :
    (∀ v, Monotone (reversed_step_sub_unit z v)) ∧ (∀ v, Monotone (step_zero_sub_unit z v)) ∧ (∀ v, Monotone (constant_top_bottom_sub_unit (A := A) (k := k) v)) ∧
    (∀ v m, step_zero_sub_unit z v m ≤ reversed_step_sub_unit z v m) ∧ (∀ v m, step_zero_sub_unit z v m ≤ constant_top_bottom_sub_unit (A := A) (k := k) v m) ∧
    (∀ v m, A.sub_module_closure_inductive (reversed_step_sub_unit z v m)) ∧ (∀ v m, A.sub_module_closure_inductive (step_zero_sub_unit z v m)) ∧ (∀ v m, A.sub_module_closure_inductive (constant_top_bottom_sub_unit (A := A) (k := k) v m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v m m' h
    show (z v).step _ ≤ (z v).step _
    apply (z v).anti
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [step_zero_sub_unit]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [constant_top_bottom_sub_unit]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m
    simp only [step_zero_sub_unit, reversed_step_sub_unit]
    split_ifs with h1
    · exact bot_le
    · apply (z v).anti
      have : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
      push_cast
      linarith
  · intro v m
    simp only [step_zero_sub_unit, constant_top_bottom_sub_unit]
    split_ifs
    · exact le_rfl
    · exact le_top
  · intro v m
    exact (hz v).2 _
  · intro v m
    simp only [step_zero_sub_unit]
    split_ifs
    · exact matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good
    · exact (hz v).2 _
  · intro v m
    simp only [constant_top_bottom_sub_unit]
    split_ifs
    · exact matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good
    · exact matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good

end sub_unit_step_constructions

open sub_unit_step_constructions

theorem main_bound_with_log_factor : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (node : Fin k → ℤ) (H R : ℕ)
    (z : Fin k → A.M.F), Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, A.finite_step_range_condition (z v)) →
    (∀ v, is_step_function_matrix_step_filtration_foundations (z v) R) →
      degree_drop node d 1 (step_sub_module z 1) ≤ C * k * Real.log (2 * H) * ∑ v, norm_from_origin (z v) ^ 2 + C * entropy_bound_m (6 * k) := by
  obtain ⟨C0, valuation_compat_3⟩ := difference_lipschitz
  refine ⟨2 * max C0 0, by positivity, fun A d k node H R z hinj hH extended_node_to_base hz hR => ?_⟩
  have h_apply_3 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have nonvanishing_log_representation : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have filter_eval_clear_denominator : 0 ≤ entropy_bound_m (6 * k) := nonneg_entropy_decomposition_determinant_5 _
  have h_nonneg_c_prime : 0 ≤ max C0 0 := le_max_right _ _
  have map_alg_ne_zero : C0 ≤ max C0 0 := le_max_left _ _
  obtain ⟨h_mem_filter_3, hmM, h_abs_m_bound, padic_val_bound, h_card_sum, w_in_s, h_bound_result_5, hwB⟩ := deep_decomposition z hz
  have h1 := valuation_compat_3 A d k node H 1 (reversed_step_sub_unit z) (step_zero_sub_unit z) hinj hH extended_node_to_base le_rfl h_mem_filter_3 hmM padic_val_bound w_in_s h_bound_result_5
  have h2 := valuation_compat_3 A d k node H 1 (constant_top_bottom_sub_unit (A := A)) (step_zero_sub_unit z) hinj hH extended_node_to_base le_rfl h_abs_m_bound hmM h_card_sum hwB h_bound_result_5
  have h0 : degree_drop node d 1 (sub_module_lift (constant_top_bottom_sub_unit (A := A) (k := k))) = 0 := base_case_vanishes node d hinj
  obtain ⟨phi_one_is_lift, iterated_schwartz_lemma_alg_closed, h_lin_indep_4⟩ := measure_of_three_sub_unit_constructions z
  rw [phi_one_is_lift, iterated_schwartz_lemma_alg_closed] at h1
  rw [h_lin_indep_4, iterated_schwartz_lemma_alg_closed] at h2
  have hA : ∑ v, (finite_strict_complete_distance.is_pow_of_succ ((z v).step 1) + finite_strict_complete_distance.is_pow_of_succ ((z v).step 0)) - ∑ v, finite_strict_complete_distance.is_pow_of_succ ((z v).step 0) =
      ∑ v, finite_strict_complete_distance.is_pow_of_succ ((z v).step 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ _v : Fin k, (1 : ℝ) - ∑ v, finite_strict_complete_distance.is_pow_of_succ ((z v).step 0) = ∑ v, (1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step 0)) := by
    rw [← Finset.sum_sub_distrib]
  rw [hA] at h1
  rw [hB] at h2
  simp only [Nat.cast_one, mul_one] at h1 h2
  have h_coeff_eq_5 := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  rw [h0] at h2'
  have ha : 0 ≤ ∑ v, finite_strict_complete_distance.is_pow_of_succ ((z v).step 1) := Finset.sum_nonneg fun v _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _
  have hb : 0 ≤ ∑ v, (1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step 0)) :=
    Finset.sum_nonneg fun v _ => by linarith [step_measure_bounded_by_one (z v) 0]
  have hD : ∑ v, finite_strict_complete_distance.is_pow_of_succ ((z v).step 1) + ∑ v, (1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step 0)) ≤ ∑ v, norm_from_origin (z v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := step_function_difference_bound.step_function_difference_leq_squared (hR v)
    linarith
  have hN : 0 ≤ ∑ v, norm_from_origin (z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hK : C0 * k * Real.log (2 * H) ≤ max C0 0 * k * Real.log (2 * H) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right map_alg_ne_zero hk) nonvanishing_log_representation
  have hK0 : 0 ≤ max C0 0 * k * Real.log (2 * H) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hK (add_nonneg ha hb)
  have e2 := mul_le_mul_of_nonneg_right hD hK0
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right map_alg_ne_zero filter_eval_clear_denominator
  have bounded_rational_projection_from_linear_map := mul_nonneg hN hK0
  rw [step_one_equals_reversed_sub_unit]
  nlinarith [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, h_coeff_eq_5, h2']

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights
