import Proofs.witt_vector_term_submodule
import Proofs.admissible_approximation_framework
import Proofs.filtration_submodule_def
import Proofs.witt_vector_poly_evaluation
import Proofs.witt_vector_weight_bounds
import Proofs.graded_ideal_membership
import Proofs.witt_weight_filtration
import Proofs.submodule_weight_bounds
import Proofs.nullspace_transcendence_size
import Proofs.hilbert_nullstellensatz_core
import Proofs.hilbert_nullstellensatz_scale_factor
import Proofs.family_reindex_expansion
import Proofs.graded_ideal_witt_constructions
import Proofs.weight_submodule_monotone
import Proofs.height_integer_embedding
import Proofs.tower_exponent_bounds
import Proofs.valid_weighted_assignment
import Proofs.witt_filtration_frobenius
import Proofs.witt_vector_filtration
import Proofs.sieve_parameter_inequalities
import Proofs.witt_vector_evaluation
import Proofs.finsupp_weight_bounds
import Proofs.witt_vector_variables
import Proofs.expression_node_count
import Proofs.tau_upper_bound
import Proofs.finrank_valuation_bound
import Proofs.parametric_integral_rename
import Proofs.cardinality_exponential_bound
import Proofs.transfer_mod_p_approximation
import Proofs.cardinality_power_relation
import Proofs.mv_polynomial_weight_setup
import Proofs.house_bound_norm
import Proofs.witt_vector_height_bounds
import Proofs.minkowski_reduced_basis

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
  bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality height_bound_monomial_system

private theorem height2_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ normalized_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem map_totalDegree_le_number_field_main_result {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem diophantine_approximation_bound_number_field_main_result {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : structured_object_property e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    parametric_property_universal (fun F _ _ ι κ _ _ => main_dichotomy_statement_algebraic_number_theory_minkowski F ι κ) e₀ n a (aux_bound_F n B a) := by
  intro F _ _ ι κ _ _ s k J h_partition h_param_3 hsa hak left_kernel_of_one_minus_eps pl w g τ γ M hτ intertwining_structured_decomposition_partition_3 omega1_relation h_main
  letI := adelic_transcendence_setup.size_bound_instance a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : good_state_structure ι κ Unit n s k := adelic_transcendence_setup.main_cardinality_inequality h_partition h_param_3 (by simpa using a1) a1 hak hn
      (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (weighted_degree_support.bound_d_n_M (Fintype.card ι) n (ceil_ratio_k k s))
        (scaled_recursive_bound (Fintype.card ι) n (ceil_ratio_k k s)))
  have card : Fintype.card (diagram_energy_bounds ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa h_partition]
  have hι := h_partition.trans hak
  have hκ := h_param_3.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have from_membership : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using from_membership
  obtain ⟨hk, hwf⟩ := sz_bound_and_solution_property_transcendence_size_parameter ι κ Unit n s k hι hκ hU hn hnk hL
  have h_size_ge_one : 1 ≤ size_parameter_class.sz k := le_trans from_membership hk.le
  have cq_ne_zero : ((aux_bound_F n B a k : ℕ) : ℝ) ≤ J := le_trans ((error_bound_basic_properties e₀ F).2.2.1 _) left_kernel_of_one_minus_eps
  have h_pos : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < aux_bound_F n B a k from Nat.mul_pos (Nat.succ_pos _) h_size_ge_one)) cq_ne_zero
  obtain ⟨x, hA, hG, -⟩ := existence_of_valid_assignment_top_level ι Unit s k hι hU from_membership hs (fun j _ => g j) τ γ
      (fun j _ => normalized_norm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, div_nonneg
        (height2_nonneg _) h_pos.le, by rw [div_le_iff₀ h_pos]; linarith [(intertwining_structured_decomposition_partition_3 j hj).2.2.1]⟩,
      (intertwining_structured_decomposition_partition_3 j hj).2.2.2.1, by simpa using (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2⟩)
  have b_le_g_sub_u : B (5 * a ^ 2) (size_parameter_class.sz k) ≤ aux_bound_F n B a k :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_size_ge_one)
  have j_squared_eq_neg_one : step_three e₀ (B (5 * a ^ 2) (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x).k) F ≤ J :=
      le_trans ((error_bound_basic_properties e₀ F).2.1 _ _ b_le_g_sub_u) left_kernel_of_one_minus_eps
  have hM' : normalized_norm M ≤ ((main_structure_instance_transcendence_size_parameter ι κ Unit n s k x).k : ℝ) * J :=
    h_main.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos.le)
  obtain ⟨q, hq, h_extra_18, cubic_diophantine_bound_for_helper_fn⟩ := hM F _ J (hwf x) (over_result_main ι κ n s k x)
      (tau_upper_bound_transcendence_size_parameter ι κ Unit n s k x from_membership) rfl card j_squared_eq_neg_one M omega1_relation hM'
  refine ⟨q, hq, h_extra_18, ?_⟩
  intro y e ρ h_y_decomp hρ h_representation
  obtain ⟨p, hp, σ, N, hpq, h_fixes_mem, hkp, transition_bound, h_scaled_bound_5, term_vfuvbh⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (main_theorem_number_field_main_result_3 support_cardinality_bound_reexport F ι κ n s k hι hκ hn hnk hL
        (B (5 * a ^ 2) (size_parameter_class.sz k)) J pl w g τ γ M q y e ρ x cq_ne_zero hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.1⟩) h_y_decomp
          (fun i => (hρ i).1) h_representation hA)
  refine ⟨p, hp, σ, hpq, h_fixes_mem, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, bounded_integral_power_and_root⟩ := witt_frobenius_compatibility_main_result F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact main_theorem_number_field_main_result_2 distance_properties_holds rank_ratio_bound_holds comap_submodule_monotone_in_data explicit_bound_for_main_theorem
    (over_main_assembly_number_field_main_result_3 comap_submodule_monotone_in_data product_in_ideal_class_transcendence_size_parameter witt_vector_main_result_witt_vector_submodule_bounds over_base_case_monomial_instance over_atom_case_instance over_decomposition_proved) over_instance_main ι κ n s k hι hκ hn
        hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => normalized_norm (truncated_oval_component (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => normalized_norm (w i) / J)
    (fun c => ⟨(map_totalDegree_le_number_field_main_result σ (ρ c)).trans (hρ c).1.1, bounded_integral_power_and_root c⟩) hkp transition_bound h_scaled_bound_5
    (fun i => by show normalized_norm (y (pl i)) / J = normalized_norm (w i) / J; rw [h_representation i i.2]) hG
        (term_vfuvbh _ hrep) hA

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio variable_index_mapping log_scaled_ceil_bound)
open bounded_height_framework.E.diophantine_approximation_main_5 (decay_rate_formula)
open Module diophantine_approximation_main_5
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open log_regulator_mahler_bounds in
theorem prime_log_bound : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  step_three e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (four_times_k k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (scaled_k_pow8 k : ℝ) * (Q' + 1) * Real.log q ≤ four_times_k k * J ∧ Real.log q ≤
      decay_rate_formula k * J ∧
    Q' * Real.log q ≤ four_times_k k * J ∧ Q' * Real.log (3 + aux_diameter_fn F) ≤ four_times_k k * J := by
  intro F _ _ k Q' q J hk left_kernel_of_one_minus_eps hq h_extra_18
  obtain ⟨l_pos, -, hB, hBc, -⟩ := error_bound_basic_properties e₀ F
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have truncated_lemma_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ from_membership
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_sq_eq : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have imaginary_part_inequality : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have a_sq_le_j : a ^ 2 ≤ J := h_sq_eq ▸ (hB _).trans left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 < J := by nlinarith
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ((four_times_k k : ℕ) : ℝ) = 4 * k := by simp [four_times_k]
  have scaled_k_pow8_eq : ((scaled_k_pow8 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [scaled_k_pow8]
  have four_k_eq : (four_times_k k : ℝ) * J = 4 * k * J := by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
  have term_xorjil : J ≤ (four_times_k k : ℝ) * J := by rw [four_k_eq]; nlinarith
  have four_a_sq_bound : 4 * a ^ 2 ≤ (four_times_k k : ℝ) * J := by rw [four_k_eq]; nlinarith
  have integral_valued_implies_bounded_denominator : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have log_bound := a_log_prime_bound a ((four_times_k k : ℝ) * J) q (by nlinarith) four_a_sq_bound hq h_extra_18
  have scaled_k_pow8_eq_2 : (scaled_k_pow8 k : ℝ) * (Q' + 1) = a / 10 := by rw [scaled_k_pow8_eq, ha]; ring
  refine ⟨j_squared_eq_neg_one, integral_valued_implies_bounded_denominator, by rw [scaled_k_pow8_eq_2]; exact log_bound, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle integral_valued_implies_bounded_denominator.le
        _ ≤ (four_times_k k : ℝ) * J := log_bound
        _ = 4 * k * J := four_k_eq
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [decay_rate_formula, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle integral_valued_implies_bounded_denominator.le
      _ ≤ (four_times_k k : ℝ) * J := log_bound
  · have hr := log_regulator_degree_bound F l_pos
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [h_sq_eq, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have nonvanishing_log_representation : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have H_product_rule : 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F ≤
        (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by nlinarith
    have h_four_q_le_a_sq : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by linarith
    calc (Q' : ℝ) * Real.log (3 + aux_diameter_fn F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
          mul_le_mul_of_nonneg_left hr h_log_height_nonneg_2
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
          mul_le_mul h_four_q_le_a_sq H_product_rule hS (by positivity)
      _ ≤ step_three e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := left_kernel_of_one_minus_eps
      _ ≤ (four_times_k k : ℝ) * J := term_xorjil

omit he in
private theorem nonneg_t_from_height_bound {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (h : log_house x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ log_house x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 left_kernel_of_one_minus_eps
  linarith

theorem diophantine_approximation_main_tower_exponent_height_bounds : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    step_three e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (four_times_k k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + degree_bound_polynomial_unit_cancellation q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          aux_diameter_fn F * w (z (u j) : F)) →
  (∀ l : index_type_v1 ι Unit s, degree_weight_assignment n k q J τ z u l * Real.log q ≤ evaluation_with_poly_map n k τ u l * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment n k q J z u c l) - degree_weight_assignment n k q J τ z u l * Real.log q) ≤ four_times_k k * J) ∧
  (scaled_k_pow8 k : ℝ) * (Q' + 1) * Real.log q ≤ four_times_k k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c left_kernel_of_one_minus_eps hz h_u_exists_4 hq norm_inv_two_rat_le_one hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨j_squared_eq_neg_one, -, v_le_bound_expr, inv_log_sq_bound, hQq, h_one_le_gr⟩ := prime_log_bound he F k Q' q J hk left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one
  have hz' : ∀ l, log_house (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, nonneg_t_from_height_bound j_squared_eq_neg_one (hz l).1, (hz l).2⟩
  have h_comap_bound := evaluation_log_inequalities_holds F ι n s k hn hnk Q' J z u τ q c j_squared_eq_neg_one hq inv_log_sq_bound hz'
  have h_main_result := prime_log_inequality_cases_zero_one height_function_axioms_number_field_p_adic_transfer_3 F ι n s k hn hnk Q' J z u τ q c j_squared_eq_neg_one hq inv_log_sq_bound hQq hz'
      (fun j => (h_u_exists_4 j j.2).1)
  have h_result_6 := prime_log_inequality_cases_two_three height_function_axioms_number_field_p_adic_transfer_3 F ι n s k hn hnk Q' J z u τ q c j_squared_eq_neg_one hq inv_log_sq_bound hQq h_one_le_gr hz'
      (fun j => h_u_exists_4 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, v_le_bound_expr⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_comap_bound.1 l
  · exact h_comap_bound.2
  · fin_cases a
    · exact h_main_result j 0 (Or.inl rfl)
    · exact h_main_result j 1 (Or.inr rfl)
    · exact h_result_6 j 2 (Or.inl rfl)
    · exact h_result_6 j 3 (Or.inr rfl)

theorem bound_transfer_6a2_to_a (hR : division_approximation_property_algebraic_number_theory_minkowski) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : parametric_property_universal (fun F _ _ ι κ _ _ => main_dichotomy_statement_algebraic_number_theory_minkowski F ι κ) e₀ n (6 * a ^ 2) B) :
    parametric_property_universal (fun F _ _ ι κ _ _ => house_bound_reduction_property F ι κ) e₀ n a (E.squared_polynomial_bound B) := by
  intro F _ _ ι κ _ _ s k J h_partition h_param_3 hsa hak left_kernel_of_one_minus_eps z ρ u g τ γ M hz hρ hu omega1_relation h_main
  have hι := h_partition.trans hak
  have hκ := h_param_3.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', h_a_le_k⟩ := tower_data_probabilistic_independence_bounds.cardinality_bounds_ramsey_complexity_bounds (φ := Unit) h_partition h_param_3
      (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, independent_on_Z, -, -⟩ := error_bound_basic_properties e₀ F
  obtain ⟨-, -, -, -, -, degree_le_x, from_membership⟩ :=
    bounded_height_framework.E.diophantine_approximation_main_5.bounding_constant_existence_2 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have b_le_g_sub_u : B (scaled_k_pow8 k) + 1 ≤ E.squared_polynomial_bound B k := by
    unfold E.squared_polynomial_bound scaled_k_pow8
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) :=
          Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_pos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le b_le_g_sub_u) ((independent_on_Z _).trans left_kernel_of_one_minus_eps)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (1 : ℝ) ≤ four_times_k k := by exact_mod_cast (show 1 ≤ four_times_k k by unfold four_times_k; omega)
  have hJ' : step_three e₀ (B (scaled_k_pow8 k)) F ≤ four_times_k k * J :=
    ((hmono _ _ (Nat.le_of_succ_le b_le_g_sub_u)).trans left_kernel_of_one_minus_eps).trans (le_mul_of_one_le_left h_pos.le eval2_homogeneous_scaling_compatible_embedding_lifting)
  obtain ⟨g_nonzero_tau, hτ', intertwining_structured_decomposition_partition_3, h_m_prime_ne_zero, h_height_bound_12⟩ := diophantine_approximation_main_result_diophantine_approximation_main_9 F ι n s k hι hn hnk hs J z u g τ γ M h_pos hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) omega1_relation h_main
  obtain ⟨q, hq, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hA F (index_type_v1 ι Unit s) (index_type_v2 κ Unit s) s (scaled_k_pow8 k)
      (four_times_k k * J) hι' hκ' hs' h_a_le_k hJ'
    (index_injection s) (fun j => z (u j)) g (evaluation_with_poly_map n k τ u) (shifted_ratio k γ) (product_with_multiplier s z u M) hτ'
    (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2.1,
        (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2.2.1⟩)
    h_m_prime_ne_zero h_height_bound_12
  have hDiv := implies_diophantine_approximation_main_9_2 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + degree_bound_polynomial_unit_cancellation q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + degree_bound_polynomial_unit_cancellation q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          aux_diameter_fn F * w (z (u j) : F) := by
    intro j hj w
    have h := (intertwining_structured_decomposition_partition_3 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have h_height_error_eq : step_three e₀ ((10 ^ 4 * k ^ 8 * (B (scaled_k_pow8 k) + 1)) ^ 2) F ≤ J := left_kernel_of_one_minus_eps
  obtain ⟨hadm, -⟩ := diophantine_approximation_main_tower_exponent_height_bounds he F ι n s k hι hn hnk hs (B (scaled_k_pow8 k)) J z u τ q c h_height_error_eq hz
    (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).2.1, (hu j hj).2.1⟩) hq norm_inv_two_rat_le_one hc
  have alg_indep_result : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨g_nonzero_tau l, (hz l).2⟩
  obtain ⟨hrel, h_alg_indep⟩ := polynomial_evaluation_main_result F ι κ n s k hι hκ hn hnk hs (E.squared_polynomial_bound B k)
      (B (scaled_k_pow8 k)) J z ρ u τ q c h_pos b_le_g_sub_u alg_indep_result hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_forall_b_y⟩ := cubic_diophantine_bound_for_helper_fn (algebraic_value_assignment n k q J z u c) (degree_weight_assignment n k q J τ z u)
    (generator_assignment n k τ (left_weight_function n k τ ρ) ρ u) hadm hrel h_alg_indep
  obtain ⟨rational_units_to_U_map, q_le_u⟩ := coprime_implies_unit_mod_p_diophantine_approximation_main_9_2 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : index_type_v1 ι Unit s → witt_vector_over_Zp p := fun l =>
      (↑rational_units_to_U_map⁻¹ : witt_vector_over_Zp p) ^ degree_weight_assignment n k q J τ z u l * σ (algebraic_value_assignment n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : witt_vector_over_Zp p) ^ degree_weight_assignment n k q J τ z u l * z' l = σ (algebraic_value_assignment n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← q_le_u, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have is_unit_preserved_under_ring_map := ring_homomorphism_degree_bound_main_result F ι κ n s k τ ρ u (witt_vector_over_Zp p) σ alg_indep_result (fun i => (hρ i).1.1)
  have hK2 : p_adic_vanishing_condition p n s (scaled_k_pow8 k) z' (generator_assignment n k τ (left_weight_function n k τ ρ)
      (fun i => MvPolynomial.map σ (ρ i)) u)
      (index_injection s) g (evaluation_with_poly_map n k τ u) (shifted_ratio k γ) := by
    have e : (fun i => MvPolynomial.map σ (generator_assignment (s := s) n k τ (left_weight_function n k τ ρ) ρ u i)) =
        generator_assignment n k τ (left_weight_function n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext is_unit_preserved_under_ring_map.1
    rw [← e]
    exact h_forall_b_y z' hz'
  have hmt : ((q : ℕ) : witt_vector_over_Zp p) ^ log_scaled_ceil_bound n k q J * z' zero_label = 1 := (hz' zero_label).trans (map_one σ)
  have h_one_le_pow := transfer_property_mod_p_diophantine_approximation_main_9_3 ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i))
      (left_weight_function n k τ ρ) alg_indep_result
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2.2.2⟩) is_unit_preserved_under_ring_map.2 _ z' hmt hK2
  have existence_special_eigenvector : (fun l => (((q : ℕ) : witt_vector_over_Zp p) ^ log_scaled_ceil_bound n k q J) ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) = fun l =>
      σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [existence_special_eigenvector] at h_one_le_pow
  refine ⟨p, hp, σ, ?_, degree_le_x.trans hkp, h_one_le_pow⟩
  have e : σ (product_with_multiplier s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [product_with_multiplier, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system Module diophantine_approximation_main_5.filtration_height_bounds

private theorem ring_hom_commutes_with_triple_sum_elim {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ}
    (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (triple_sum_elim z U V l)) =
        triple_sum_elim (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem mvpoly_map_commutes_with_substitution_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (mv_polynomial_substitution_map ρ u m i)) =
        mv_polynomial_substitution_map (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [mv_polynomial_substitution_map, map_rename]
  · simp [mv_polynomial_substitution_map]

private theorem unit_of_prod_factor {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S)
    (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open diophantine_approximation_main_5.filtration_height_bounds.geometric_height_bound_statements in
theorem number_field_bound_consequences :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    step_three e₀ (growth_bound_formula_algebraic_number_theory_minkowski B k) F ≤ J →
    2 ≤ number_field_height_bound_filtration_height_bounds F ∧ 0 < J ∧ step_three e₀ (B (degree_bound_sq_filtration_height_bounds k)) F ≤ 2 * J ∧
    (B (degree_bound_sq_filtration_height_bounds k) : ℝ) * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ J ∧ Real.log (9 * number_field_height_bound_filtration_height_bounds F) ≤ J / 4 := by
  intro F _ _ B k J hk left_kernel_of_one_minus_eps
  obtain ⟨hb, hmono, -, ideal_restriction_norm_bound, -⟩ := error_bound_basic_properties e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (degree_bound_sq_filtration_height_bounds k) := Nat.cast_nonneg _
  have hq : (growth_bound_formula_algebraic_number_theory_minkowski B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (degree_bound_sq_filtration_height_bounds k) + 1) := by
    simp only [growth_bound_formula_algebraic_number_theory_minkowski, degree_bound_sq_filtration_height_bounds]
    push_cast
    ring
  have integral_valued_implies_bounded_denominator : 100 * ((B (degree_bound_sq_filtration_height_bounds k) : ℝ) + 1) ≤ growth_bound_formula_algebraic_number_theory_minkowski B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (degree_bound_sq_filtration_height_bounds k) : ℝ) + 1)
        (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have norm_inv_two_rat_le_one : 100 * (k : ℝ) ≤ growth_bound_formula_algebraic_number_theory_minkowski B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_norm_bound_7 := ideal_restriction_norm_bound (growth_bound_formula_algebraic_number_theory_minkowski B k) 1 he
  rw [pow_one] at h_norm_bound_7
  have hab : 0 ≤ Real.log (finrank ℚ F) * normalized_log_discriminant_algebraic_number_theory_minkowski F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F ≤
      (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    nlinarith
  have neg_j_tau_product : (growth_bound_formula_algebraic_number_theory_minkowski B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ J := by
    linarith
  have h_pow_bound_2 : 100 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
      (growth_bound_formula_algebraic_number_theory_minkowski B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have j_squared_eq_neg_one : 0 < J := by linarith
  have hμ := discriminant_number_field_positive F
  have h_log_disc_identity := log_discriminant_number_field_identity F
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_log_nine_le_eight : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤
      10 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have complexification_tensor_lift : Real.log (9 * number_field_height_bound_filtration_height_bounds F) ≤ 9 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, j_squared_eq_neg_one, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp hb
    unfold number_field_height_bound_filtration_height_bounds
    nlinarith
  · have hle : B (degree_bound_sq_filtration_height_bounds k) ≤ growth_bound_formula_algebraic_number_theory_minkowski B k := by
      have : (B (degree_bound_sq_filtration_height_bounds k) : ℝ) ≤ growth_bound_formula_algebraic_number_theory_minkowski B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (degree_bound_sq_filtration_height_bounds k) : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
        (growth_bound_formula_algebraic_number_theory_minkowski B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
        (growth_bound_formula_algebraic_number_theory_minkowski B k : ℝ) * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem bound_transfer_3a_to_a (hE : number_field_ideal_element_bound) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : parametric_property_universal (fun F _ _ ι κ _ _ => house_bound_reduction_property F ι κ) e₀ n (3 * a) B) :
    parametric_property_universal (fun F _ _ ι κ _ _ => nonzero_element_reduction_property F ι κ) e₀ n a (growth_bound_formula_algebraic_number_theory_minkowski B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak left_kernel_of_one_minus_eps
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM h_main
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, j_squared_eq_neg_one, h_height_error_eq, hB', algebra_map_mem, galois_gl_finite_fiber_3⟩ := number_field_bound_consequences he F B k J hk left_kernel_of_one_minus_eps
  have approx_z_exists : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ normalized_norm (z (u j)) ≤ normalized_norm U ∧
      log_house U ≤ log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧ log_house V ≤
          log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧
      log_house m ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ∧ normalized_norm m ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) :=
    fun j => factorization_height_control_from_hypotheses (fractional_ideal_product_log_bound hE) house_and_log_bound_from_predicate_filtration_height_bounds_3 F (z (u j)) (hu j j.2).2.1
  choose U V m choose_property_x using approx_z_exists
  have h_log_le_sub_one : k ≤ degree_bound_sq_filtration_height_bounds k := by unfold degree_bound_sq_filtration_height_bounds; nlinarith
  have three_k_le_deg_bound : 3 * k ≤ degree_bound_sq_filtration_height_bounds k := by unfold degree_bound_sq_filtration_height_bounds; nlinarith
  have triple_sum_card_le : Fintype.card (triple_sum_type ι s) ≤ 3 * a := by
    simp only [triple_sum_type, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_card_pair_sum : Fintype.card (pair_sum_type κ s) ≤ 3 * a := by
    simp only [pair_sum_type, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (degree_bound_sq_filtration_height_bounds k) ≤ growth_bound_formula_algebraic_number_theory_minkowski B k := by
    unfold growth_bound_formula_algebraic_number_theory_minkowski degree_bound_sq_filtration_height_bounds
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have log_height_upper_bound_height_bounds_and_monotonicity := height_bound_for_triple_sum_elimination F ι s J z u τ U V j_squared_eq_neg_one galois_gl_finite_fiber_3 hz fun j =>
      ⟨(choose_property_x j).2.2.2.2.1, (choose_property_x j).2.2.2.2.2.1⟩
  have group_action_jet_smoothness := trivial_reflexive_eq_conclusion F ι κ s k (growth_bound_formula_algebraic_number_theory_minkowski B k)
      (B (degree_bound_sq_filtration_height_bounds k)) J z ρ u U V m hk hQ j_squared_eq_neg_one hρ fun j =>
    ⟨(choose_property_x j).1, (mul_le_mul_of_nonneg_left (choose_property_x j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_height_bound_12⟩ := auxiliary_construction_property_filtration_height_bounds_3 F ι s k J z u g γ M U V m hk hs j_squared_eq_neg_one algebra_map_mem
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_main
    fun j => ⟨(choose_property_x j).2.1, (choose_property_x j).2.2.1, (choose_property_x j).2.2.2.1, (choose_property_x j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_forall_b_y⟩ :=
      hB F (triple_sum_type ι s) (pair_sum_type κ s) s (degree_bound_sq_filtration_height_bounds k) (2 * J) triple_sum_card_le h_card_pair_sum
    (by omega) (by omega) h_height_error_eq (triple_sum_elim z U V) (mv_polynomial_substitution_map ρ u m) (variable_index_map_filtration_height_bounds u s) g (weight_function_triple τ)
    (fun j => γ j / 2) (M * ∏ j, m j) log_height_upper_bound_height_bounds_and_monotonicity group_action_jet_smoothness hst hM' h_height_bound_12
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_log_le_sub_one hkp, ?_⟩
  rw [ring_hom_commutes_with_triple_sum_elim, mvpoly_map_commutes_with_substitution_map] at h_forall_b_y
  refine lifting_property_witt_polynomial_filtration_height_bounds_3 null_space_monotonicity_under_isomorphism filtration_scaling_compatibility_instance
      (witt_vector_inequality_under_map_filtration_height_bounds_3 filtration_scaling_compatibility_instance evaluation_index_map_compatibility_filtration_height_bounds_2) submodule_span_inequality_witt_filtration_height_bounds_3 evaluation_index_map_compatibility_filtration_height_bounds_2 main_result_6
    eval2_rename_witt_vector_compatibility_filtration_height_bounds_3 p ι κ n s k (degree_bound_sq_filtration_height_bounds k) (fun l => σ (z l))
        (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn three_k_le_deg_bound ?_ (fun j hj => (hu j hj).1) h_forall_b_y
  have H_product_rule : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact unit_of_prod_factor _ H_product_rule

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality

end

end
