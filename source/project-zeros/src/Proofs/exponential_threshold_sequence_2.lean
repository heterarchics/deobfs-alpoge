module

public import Proofs.iterated_sequence_build
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : main_structure_spectral_character_approximation L)

private theorem sequence_nonneg_diophantine_approximation_main_10 (j : ℕ) : 0 ≤ E.exponential_threshold_diophantine_approximation_main_10 j := by
  unfold exponential_threshold_diophantine_approximation_main_10
  have := E.g.beta_pos_x
  positivity

private theorem sequence_lower_bound_by_beta (j : ℕ) : E.g.β ≤ E.exponential_threshold_diophantine_approximation_main_10 j := by
  unfold exponential_threshold_diophantine_approximation_main_10
  have hb := E.g.beta_pos_x
  have hη := E.g.h_eta_pos_4
  have h1 : 1 ≤ Real.exp (j * E.N₁ * E.g.η) := Real.one_le_exp (by positivity)
  nlinarith

private theorem sequence_monotone_diophantine_approximation_main_10 {i j : ℕ} (h : i ≤ j) : E.exponential_threshold_diophantine_approximation_main_10 i ≤ E.exponential_threshold_diophantine_approximation_main_10 j := by
  unfold exponential_threshold_diophantine_approximation_main_10
  have hb := E.g.beta_pos_x
  have hη := E.g.h_eta_pos_4
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr

private theorem P_at_least_five : (5 : ℝ) ≤ E.P := by
  have := E.lower_bound_on_M
  exact_mod_cast this

private theorem sequence_periodic_scaling_diophantine_approximation_main_10 (j : ℕ) : E.exponential_threshold_diophantine_approximation_main_10 (j + E.m₁) = E.P * E.exponential_threshold_diophantine_approximation_main_10 j := by
  unfold exponential_threshold_diophantine_approximation_main_10
  have hP : (0 : ℝ) < E.P := by linarith [P_at_least_five E]
  push_cast
  rw [show ((j : ℝ) + E.m₁) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + E.N₁ * E.m₁ * E.g.η by ring, Real.exp_add,
    E.eta_decay_rate, Real.exp_log hP]
  ring

private theorem index_range_bound_diophantine_approximation_main_10 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) :
    V.2 < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.alg_closure_zmod_p_unitary_approximation_setup - 1 - V.2 < E.m₁ := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
  have hx2 : x.2 < E.alg_closure_zmod_p_unitary_approximation_setup := Finset.mem_range.1 (Finset.mem_product.1 hx).2
  have hm : 0 < E.m₁ := E.m_one_ge_one
  have h1 := Nat.div_add_mod (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) hm
  simp only [galois_action_shift]
  rw [mul_comm] at h1
  generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁ = M at h1 ⊢
  omega

private theorem index_multiple_of_period {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.step_count V) : k * E.m₁ ≤ V.2 := by
  unfold step_count at hk
  exact (Nat.le_div_iff_mul_le E.m_one_ge_one).1 (by omega)

private theorem index_second_component_eq_k {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) {k : ℕ}
    (hk : k < E.step_count V) : E.reverse_step_index (E.iterate_pair V k).2 = k := by
  obtain ⟨hV2, hVr⟩ := index_range_bound_diophantine_approximation_main_10 E hV
  have final_assembly_result := index_multiple_of_period E hk
  have hm : 0 < E.m₁ := E.m_one_ge_one
  simp only [reverse_step_index, iterate_pair]
  have e : E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (V.2 - k * E.m₁) = (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - V.2) + k * E.m₁ := by
    generalize k * E.m₁ = M at final_assembly_result ⊢
    omega
  rw [e, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hVr, zero_add]

private theorem exists_interval_containing_j (f : ℕ → ℕ) {h j : ℕ} (hj : j < modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds f h) :
    ∃ i < h, modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds f i ≤ j ∧ j < modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds f (i + 1) := by
  induction h with
  | zero => simp [modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds] at hj
  | succ h ih =>
    by_cases hlt : j < modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds f h
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨h, by omega, by omega, hj⟩

private theorem value_bounded_by_floor_division (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) :
    E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2 / E.P ≤ E.normalized_iterated_value f V k ∧
      E.normalized_iterated_value f V k ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2 := by
  have hP : (1 : ℝ) ≤ E.P := by linarith [P_at_least_five E]
  have h0 := sequence_nonneg_diophantine_approximation_main_10 E (E.iterate_pair V k).2
  have hd : E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2 / E.P ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2 := div_le_self h0 hP
  unfold normalized_iterated_value
  split_ifs
  · exact ⟨le_rfl, hd⟩
  · exact ⟨hd, le_rfl⟩

theorem roundtrip_first_and_second_lt {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) {k : ℕ} (hk : k < E.step_count V) :
    E.galois_action_shift (E.iterate_pair V k) = V ∧ (E.iterate_pair V k).2 < E.alg_closure_zmod_p_unitary_approximation_setup := by
  obtain ⟨hV2, -⟩ := index_range_bound_diophantine_approximation_main_10 E hV
  have final_assembly_result := index_multiple_of_period E hk
  have hn := index_second_component_eq_k E hV hk
  refine ⟨?_, ?_⟩
  · change (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ E.reverse_step_index (E.iterate_pair V k).2 * (E.iterate_pair V k).1,
      (E.iterate_pair V k).2 + E.reverse_step_index (E.iterate_pair V k).2 * E.m₁) = V
    rw [hn]
    simp only [iterate_pair]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, inv_mul_cancel_left]
    · exact Nat.sub_add_cancel final_assembly_result
  · simp only [iterate_pair]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hV2

theorem roundtrip_second_and_index_bound (x : (L ≃ₐ[ℚ] L) × ℕ) (hx : x.2 < E.alg_closure_zmod_p_unitary_approximation_setup) :
    E.iterate_pair (E.galois_action_shift x) (E.reverse_step_index x.2) = x ∧ E.reverse_step_index x.2 < E.step_count (E.galois_action_shift x) := by
  have hm : 0 < E.m₁ := E.m_one_ge_one
  refine ⟨?_, ?_⟩
  · simp only [iterate_pair, galois_action_shift, reverse_step_index]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, mul_inv_cancel_left]
    · exact Nat.add_sub_cancel _ _
  · simp only [step_count, galois_action_shift, reverse_step_index]
    rw [Nat.add_mul_div_right _ _ hm]
    generalize x.2 / E.m₁ = A
    generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ = B
    omega

theorem cumulative_at_size_equals_total (f : quotient_valid_sections L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) :
    modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) (E.step_count V) = E.fiber_sum f V := by
  unfold modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds fiber_sum
  refine Finset.sum_nbij' (E.iterate_pair V) (fun x => E.reverse_step_index x.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k < E.step_count V := Finset.mem_range.1 hk
    obtain ⟨h1, h2⟩ := roundtrip_first_and_second_lt E hV hk'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨h2, h1⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (roundtrip_second_and_index_bound E x hx.1).2
    rw [hx.2] at h
    exact Finset.mem_range.2 h
  · intro k hk
    exact index_second_component_eq_k E hV (Finset.mem_range.1 hk)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (roundtrip_second_and_index_bound E x hx.1).1
    rw [hx.2] at h
    exact h
  · intro k hk
    simp only [eval_iterated, if_pos (Finset.mem_range.1 hk)]

theorem value_nonneg (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : 0 ≤ E.normalized_iterated_value f V k := by
  exact le_trans (div_nonneg (sequence_nonneg_diophantine_approximation_main_10 E _) (Nat.cast_nonneg _)) (value_bounded_by_floor_division E f V k).1

theorem value_antitone_in_k (f : quotient_valid_sections L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) {k k' : ℕ} (degree_le_x : k ≤ k')
    (hk' : k' < E.step_count V) : E.normalized_iterated_value f V k' ≤ E.normalized_iterated_value f V k := by
  have hP : (0 : ℝ) < E.P := by linarith [P_at_least_five E]
  have hkm' := index_multiple_of_period E hk'
  have hkk' : k * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ degree_le_x
  have hle : E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k').2 ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2 :=
    sequence_monotone_diophantine_approximation_main_10 E (Nat.sub_le_sub_left hkk' _)
  unfold normalized_iterated_value
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right hle hP.le
  · exact absurd (fun k'' hk'' => h1 k'' (lt_of_lt_of_le hk'' degree_le_x)) h2
  · have hlt : k < k' := by
      rcases lt_or_eq_of_le degree_le_x with h | h
      · exact h
      · subst h
        exact absurd h2 h1
    have from_membership : (k + 1) * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at from_membership
    simp only [iterate_pair]
    have e1 : V.2 - k * E.m₁ = (V.2 - k * E.m₁ - E.m₁) + E.m₁ := by
      generalize k * E.m₁ = M at from_membership hkk' ⊢
      generalize k' * E.m₁ = M' at from_membership hkk' hkm' ⊢
      omega
    have e2 : V.2 - k' * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
      generalize k * E.m₁ = M at from_membership hkk' ⊢
      generalize k' * E.m₁ = M' at from_membership hkk' hkm' ⊢
      omega
    rw [e1, sequence_periodic_scaling_diophantine_approximation_main_10, le_div_iff₀ hP]
    have := sequence_monotone_diophantine_approximation_main_10 E e2
    nlinarith
  · exact hle

theorem value_zero_beyond_threshold (f : quotient_valid_sections L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) {j : ℕ}
    (hj : E.fiber_sum f V ≤ j) : E.build_sequence_diophantine_approximation_main_10 f V j = 0 := by
  unfold build_sequence_diophantine_approximation_main_10
  apply modular_action_structure.support_function_variation.zero_beyond_total
  rw [cumulative_at_size_equals_total E f hV]
  exact hj

theorem antitone_and_nonneg (f : quotient_valid_sections L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) :
    Antitone (E.build_sequence_diophantine_approximation_main_10 f V) ∧ ∀ j, 0 ≤ E.build_sequence_diophantine_approximation_main_10 f V j := by
  have hμ : ∀ i < E.step_count V, 0 ≤ E.normalized_iterated_value f V i := fun i _ => value_nonneg E f V i
  exact ⟨modular_action_structure.support_function_variation.antitone_partial_sum_weighted_bounds hμ, fun j => modular_action_structure.support_function_variation.nonneg_partial_sum_weighted_bounds_2 hμ j⟩

theorem consecutive_difference_bound (f : quotient_valid_sections L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup) (wronskian_vanishing_membership : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) (j : ℕ) :
    (E.build_sequence_diophantine_approximation_main_10 f V j - E.build_sequence_diophantine_approximation_main_10 f V (j + 1) = 0 ∨
        E.g.β / E.sc.T ≤ E.build_sequence_diophantine_approximation_main_10 f V j - E.build_sequence_diophantine_approximation_main_10 f V (j + 1)) ∧
      E.build_sequence_diophantine_approximation_main_10 f V j - E.build_sequence_diophantine_approximation_main_10 f V (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) := by
  have lam_pow_bound := P_at_least_five E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.beta_pos_x
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have nonneg_product_13 := sequence_nonneg_diophantine_approximation_main_10 E (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁)
  unfold build_sequence_diophantine_approximation_main_10
  by_cases hj : modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) (E.step_count V) ≤ j
  · rw [modular_action_structure.support_function_variation.zero_beyond_total hj, modular_action_structure.support_function_variation.zero_beyond_total (le_trans hj (Nat.le_succ j))]
    exact ⟨Or.inl (by ring), by linarith⟩
  · push_neg at hj
    obtain ⟨i, hi, h1, h2⟩ := exists_interval_containing_j (E.eval_iterated f V) hj
    rw [modular_action_structure.support_function_variation.succ_difference_single_term hi h1 h2]
    have hdi : E.eval_iterated f V i ≠ 0 := by
      rw [modular_action_structure.support_function_variation.partial_sum_succ] at h2
      omega
    have hfi : f (E.iterate_pair V i).1 (E.iterate_pair V i).2 ≠ 0 := by
      simpa only [eval_iterated, if_pos hi] using hdi
    have hbelow := hf _ _ hfi
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := value_bounded_by_floor_division E f V i
    refine ⟨Or.inr ?_, ?_⟩
    · have hbl := sequence_lower_bound_by_beta E (E.iterate_pair V i).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V i).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    · exact pfaffian_as_determinant_of_submatrix.trans (sequence_monotone_diophantine_approximation_main_10 E (by omega))

theorem sum_bound_by_f_times_Lambda {ι : Type} [Fintype ι] {f : ι → quotient_valid_sections L} {n m F : ℕ} {Λ : ℝ}
    (h : E.good_family_conditions_diophantine_approximation_main_10 f n m F Λ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) (j : ℕ) :
    E.build_sequence_diophantine_approximation_main_10 (sum_family f) V j ≤ F * Λ / E.P := by
  have lam_pow_bound := P_at_least_five E
  have hP : (0 : ℝ) < E.P := by linarith
  have hΛ := h.lam_nonneg
  have bound_monotone_exponent : ∀ k < E.step_count V, E.eval_iterated (sum_family f) V k ≠ 0 →
      E.exponential_threshold_diophantine_approximation_main_10 ((E.iterate_pair V k).2 + 1) ≤ Λ := by
    intro k hk hdk
    have hsum : ∑ a, f a (E.iterate_pair V k).1 (E.iterate_pair V k).2 ≠ 0 := by
      simpa only [eval_iterated, if_pos hk, sum_family] using hdk
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact h.poly_sqrt_over_sqrt_le_power a _ _ ha
  have h_finite_set_3 : ∀ i < E.step_count V, E.eval_iterated (sum_family f) V i ≠ 0 → E.normalized_iterated_value (sum_family f) V i ≤ Λ / E.P := by
    intro i hi hdi
    unfold normalized_iterated_value
    split_ifs with first_map_eq
    · exact div_le_div_of_nonneg_right ((sequence_monotone_diophantine_approximation_main_10 E (Nat.le_succ _)).trans (bound_monotone_exponent i hi hdi)) hP.le
    · push_neg at first_map_eq
      obtain ⟨k, hk, hdk⟩ := first_map_eq
      have final_assembly_result := index_multiple_of_period E hi
      have from_membership : (k + 1) * E.m₁ ≤ i * E.m₁ := Nat.mul_le_mul_right _ hk
      rw [add_mul, one_mul] at from_membership
      have hk' := bound_monotone_exponent k (lt_trans hk hi) hdk
      simp only [iterate_pair] at hk' ⊢
      have e1 : E.exponential_threshold_diophantine_approximation_main_10 (V.2 - k * E.m₁) = E.P * E.exponential_threshold_diophantine_approximation_main_10 (V.2 - k * E.m₁ - E.m₁) := by
        rw [← sequence_periodic_scaling_diophantine_approximation_main_10]
        congr 1
        generalize k * E.m₁ = M at from_membership ⊢
        generalize i * E.m₁ = M' at from_membership final_assembly_result ⊢
        omega
      have e2 : V.2 - i * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
        generalize k * E.m₁ = M at from_membership ⊢
        generalize i * E.m₁ = M' at from_membership final_assembly_result ⊢
        omega
      have h3 := sequence_monotone_diophantine_approximation_main_10 E e2
      have h4 := sequence_monotone_diophantine_approximation_main_10 E (Nat.le_succ (V.2 - k * E.m₁))
      rw [le_div_iff₀ hP]
      nlinarith
  calc E.build_sequence_diophantine_approximation_main_10 (sum_family f) V j ≤ E.build_sequence_diophantine_approximation_main_10 (sum_family f) V 0 :=
        (antitone_and_nonneg E (sum_family f) hV).1 (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range (E.step_count V), (E.eval_iterated (sum_family f) V i : ℝ) * E.normalized_iterated_value (sum_family f) V i := by
        unfold build_sequence_diophantine_approximation_main_10
        exact modular_action_structure.support_function_variation.gl2_maps_zero_to_three
    _ ≤ ∑ i ∈ Finset.range (E.step_count V), (E.eval_iterated (sum_family f) V i : ℝ) * (Λ / E.P) := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hd : E.eval_iterated (sum_family f) V i = 0
        · simp [hd]
        · exact mul_le_mul_of_nonneg_left (h_finite_set_3 i (Finset.mem_range.1 hi) hd) (Nat.cast_nonneg _)
    _ = (E.fiber_sum (sum_family f) V : ℝ) * (Λ / E.P) := by
        rw [← Finset.sum_mul, ← cumulative_at_size_equals_total E (sum_family f) hV]
        unfold modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds
        push_cast
        rfl
    _ ≤ F * (Λ / E.P) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.flat_sum_bounded_by_M V) (div_nonneg hΛ hP.le)
    _ = F * Λ / E.P := by ring

theorem partial_value_properties (f : quotient_valid_sections L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup) (wronskian_vanishing_membership : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) {k : ℕ} (hk : k < E.step_count V) (finrank_pos_3 : E.eval_iterated f V k ≠ 0) :
    (∀ j, E.build_scaled_sequence f V k j ≤ E.build_sequence_diophantine_approximation_main_10 f V j) ∧ (∀ j, E.fiber_sum f V ≤ j → E.build_scaled_sequence f V k j = 0) ∧
      ∀ j, E.build_scaled_sequence f V k j - E.build_scaled_sequence f V k (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ E.build_scaled_sequence f V k j - E.build_scaled_sequence f V k (j + 1) ∧
          E.build_scaled_sequence f V k j - E.build_scaled_sequence f V k (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2) := by
  have lam_pow_bound := P_at_least_five E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.beta_pos_x
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have hμ : ∀ i < E.step_count V, 0 ≤ E.normalized_iterated_value f V i := fun i _ => value_nonneg E f V i
  have hanti : ∀ i k, i ≤ k → k < E.step_count V → E.normalized_iterated_value f V k ≤ E.normalized_iterated_value f V i :=
    fun i k hik hk => value_antitone_in_k E f hV hik hk
  have hle : ∀ j, E.build_scaled_sequence f V k j ≤ E.build_sequence_diophantine_approximation_main_10 f V j := fun j =>
    (modular_action_structure.support_function_variation.adjusted_le_partial (hμ k hk) j).trans (modular_action_structure.support_function_variation.le_partial_sum_weighted_bounds hμ hanti hk j)
  refine ⟨hle, fun j hj => ?_, fun j => ?_⟩
  · have h1 := hle j
    rw [value_zero_beyond_threshold E f hV hj] at h1
    have h0 : 0 ≤ E.build_scaled_sequence f V k j := le_max_left _ _
    linarith
  · have ht : 0 < E.g.β / E.sc.T := div_pos hb hT
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := value_bounded_by_floor_division E f V k
    have htμ : E.g.β / E.sc.T ≤ E.normalized_iterated_value f V k := by
      have hbl := sequence_lower_bound_by_beta E (E.iterate_pair V k).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    rcases modular_action_structure.support_function_variation.adjusted_step_dichotomy hμ ht hk htμ j with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2.trans pfaffian_as_determinant_of_submatrix⟩

end spectral_character_approximation.main_structure_spectral_character_approximation

end
