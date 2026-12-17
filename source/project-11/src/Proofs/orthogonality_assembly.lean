import Proofs.computable_solution_bounds
import Proofs.place_sup_norm_bounds
import Proofs.valuation_log_exponent
import Proofs.pluecker_wedge_invariance
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}


set_option maxHeartbeats 600000 in
theorem final_namespace_assembly : main_conclusion_from_bounds := by
  intro G C₃ C₇ Cₛ w_complexity hMin hMk h_transfer_4 hSc hSP h_step_bound n R d t hn K _ _ hd L T h_infinite_place main_upper_bound_expression hF x hx hlhs hA
  obtain ⟨hHs, h_decomposition, polynomial_evaluation_main_result, -, -, -, h_twist_cond, transfer_eq⟩ := main_result_height_axioms_conjunction
  by_cases hD0 : (∃ w i, L (h_infinite_place w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (main_upper_bound_expression v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, boolean_component_weight, i, h0⟩
    · exact ⟨h_infinite_place w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨main_upper_bound_expression v i, (hF.2 v boolean_component_weight).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (h_infinite_place w₀ ⟨0, quadratic_form_real_part_nonnegativity⟩)
  have finrank_pos_2 : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, h_meet_step, l_pos, h_shifted_eval⟩ := h_twist_cond K n R L T
  obtain ⟨h_rel_bound_3, exists_uniform_rank_bound⟩ := polynomial_evaluation_main_result K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast finrank_pos_2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have h_matrix_eq : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hhh' : place_product_bound L T = 1 + sup_height_over_rows L + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T) := rfl
  obtain ⟨m, hm, hInt, h_log_decomposition⟩ := hSc n R d K hd L
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + sup_height_over_rows L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have h_l_prime_eq : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have h_bounded_integral_vecs : bounded_integral_vectors L' h₁ := by
    intro r j
    rw [h_l_prime_eq, hh₁]
    exact hInt r j
  have h1_nonneg : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h1_le_ch : h₁ ≤ (Cₛ n R d : ℝ) * place_product_bound L T := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  have log_m_bound : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact h_log_decomposition r
  have minpoly_nat_degree_ne_zero : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h_extra_hypothesis_2 : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (minpoly_nat_degree_ne_zero _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : pair_nonvanishing_indexed_family L' T h_infinite_place main_upper_bound_expression := ⟨fun w => h_extra_hypothesis_2 _ (hF.1 w), fun v boolean_component_weight => h_extra_hypothesis_2 _ (hF.2 v boolean_component_weight)⟩
  obtain ⟨μ, hμ, h_is_integral_5, h_weight_lt, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (w_complexity d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have obtain_cover : c ≤ (w_complexity d : ℝ) * place_product_bound L T := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at h_weight_lt
  rw [← hx', ← hc] at hμf
  have h_log_height_nonneg : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have h_x_ne_zero : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact h_is_integral_5 j
  have psi_single_dot_v_eq_psi_v : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (h_infinite_place w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [psi_single_dot_v_eq_psi_v]
    exact mul_ne_zero (mul_ne_zero (minpoly_nat_degree_ne_zero _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (main_upper_bound_expression v i) ⬝ᵥ x' ≠ 0 := fun v boolean_component_weight i => by
    rw [psi_single_dot_v_eq_psi_v]
    exact mul_ne_zero (mul_ne_zero (minpoly_nat_degree_ne_zero _) hμ) (hT v boolean_component_weight i)
  have h_index_monotone : ∀ w i, L (h_infinite_place w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (main_upper_bound_expression v i) ⬝ᵥ x' ≠ 0 := fun v boolean_component_weight i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v boolean_component_weight i)
  have hgx' : degree_weight_finsupp x' = degree_weight_finsupp x := by
    rw [hx']
    exact hHs K n x μ hμ
  have h_lhs_eq : lhs L T h_infinite_place main_upper_bound_expression x' = lhs L T h_infinite_place main_upper_bound_expression x := by
    rw [hx']
    exact h_decomposition K n R L T h_infinite_place main_upper_bound_expression x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => finite_place_log_exponent v (L' (main_upper_bound_expression v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (h_infinite_place w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have h_det_bound : x' ∈ energy_vector (zeta_function_structure.mk_place_matrix_data L' T h_infinite_place main_upper_bound_expression) a := by
    rw [ha]
    exact x_in_admissible_set L' T h_infinite_place main_upper_bound_expression (fun r j => (h_bounded_integral_vecs r j).1) h_x_ne_zero hT'
  have number_field_height_bound_main : archimedean_height (zeta_function_structure.mk_place_matrix_data L' T h_infinite_place main_upper_bound_expression) b x' = 1 := by
    rw [hb]
    exact log_sum_equals_one L' T h_infinite_place main_upper_bound_expression quadratic_form_real_part_nonnegativity hI'
  have log_le_log_height : 0 ≤ Real.log n := Real.log_nonneg hnR
  have h_log_le_n : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = degree_weight_finsupp x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := infinite_place_dot_product_bound w (fun j => (h_bounded_integral_vecs r j).2) x'
      have h2 := h_weight_lt w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infinite_place_sup_norm_height_and_lattice_definitions w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (degree_weight_finsupp x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, h_regulator_bound⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have h_nonneg_2 : 0 ≤ S₀ := by
    rw [h_regulator_bound]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ degree_weight_finsupp x + S₀ := by
    rw [hB, h_regulator_bound]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) h_matrix_eq
    linarith
  have h_lin_indep : ∀ w i, b w i ≤ degree_weight_finsupp x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have h_moment_condition : -lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L' T h_infinite_place main_upper_bound_expression) a b ≤ d * (R * degree_weight_finsupp x + S₀) := by
    have h1 := combined_log_bound_height_and_lattice_definitions L' T h_infinite_place main_upper_bound_expression hF' (fun r j => (h_bounded_integral_vecs r j).1) h_x_ne_zero hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * degree_weight_finsupp x + S₀) := by
          rw [hB, h_regulator_bound]
          ring
  obtain ⟨xs, lam, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hMin n R K L' T h_infinite_place main_upper_bound_expression hF' a b
  obtain ⟨ring_equiv_mul_div_identity, hlm⟩ := transfer_eq K n R L' T h_infinite_place main_upper_bound_expression hF' a b xs lam aeval_homogeneous_scaling_span_integrality_transcendence
  have hli : LinearIndependent K xs := aeval_homogeneous_scaling_span_integrality_transcendence.1
  have htop : bool_injection xs n = ⊤ := n_eq_top hli
  obtain ⟨drop_first_var_aeval, transition_matrix_existence, h_not_in_image⟩ : ∃ drop_first_var_aeval, x' ∈ bool_injection xs drop_first_var_aeval ∧ ∀ k < drop_first_var_aeval, x' ∉ bool_injection xs k := by
    classical
    have hex : ∃ k, x' ∈ bool_injection xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have drop_first_var_ge_one : 1 ≤ drop_first_var_aeval := by
    rcases Nat.eq_zero_or_pos drop_first_var_aeval with h0 | h0
    · rw [h0, zero_eq_bot_height_and_lattice_definitions, Submodule.mem_bot] at transition_matrix_existence
      exact absurd transition_matrix_existence h_log_height_nonneg
    · exact h0
  have h_drop_le : drop_first_var_aeval ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact h_not_in_image n hcon (by rw [htop]; exact Submodule.mem_top)
  have h_lambda_le_one : lam ⟨drop_first_var_aeval - 1, by omega⟩ ≤ 1 := by
    have h1 := (aeval_homogeneous_scaling_span_integrality_transcendence.2 ⟨drop_first_var_aeval - 1, by omega⟩).2.2 x' h_det_bound (h_not_in_image (drop_first_var_aeval - 1) (by omega))
    rwa [number_field_height_bound_main] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + w_complexity d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have submatrix_from_rows : (iteration_complexity_parameter G C₃ C₇ Cₛ w_complexity n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold iteration_complexity_parameter
    push_cast
    ring
  obtain ⟨m_pos_x, h_product_lower_bound_2, h_vec_mul_zero_2, h_product_lower, h_intro_2⟩ := bound_product_lower_bounds (C₃ n R d) (C₇ n R d) (Cₛ n R d) (w_complexity d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at h_vec_mul_zero_2 h_product_lower h_intro_2
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have r_pow_nonneg : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have homogeneous_ideal_mem : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have lift_to_o_zero : (0 : ℝ) ≤ place_product_bound L T := by linarith
  have h_mul_le_6 : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * place_product_bound L T ≤ (iteration_complexity_parameter G C₃ C₇ Cₛ w_complexity n R d t : ℝ) * place_product_bound L T := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [submatrix_from_rows]; linarith) lift_to_o_zero
  have hsS : minkowski_bound_constant K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * place_product_bound L T := by
    have e : minkowski_bound_constant K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    rw [e]
    linarith
  have minkowski_bound_2 : minkowski_bound_constant K h₁ + Real.log (product_abs_norms_finite_places T) + S₀ ≤ M * place_product_bound L T := by
    have e : minkowski_bound_constant K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have choice_I2_lower_bound : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * place_product_bound L T + Cₛ n R d * place_product_bound L T + w_complexity d * place_product_bound L T) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * place_product_bound L T := le_mul_of_one_le_right (by linarith) h_shifted_eval
      linarith
    have choice_alpha_exponential_bound : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + w_complexity d)) * place_product_bound L T ≤ M * place_product_bound L T :=
      mul_le_mul_of_nonneg_right h_product_lower_bound_2 lift_to_o_zero
    have choice_lower_bound : 1 + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T) ≤ place_product_bound L T := by
      rw [hhh']
      linarith
    have choice_K_times_bound_choice_cardinality_bounds_2 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + w_complexity d)) * place_product_bound L T =
        place_product_bound L T + Cₛ n R d * place_product_bound L T + R * (n * place_product_bound L T + Cₛ n R d * place_product_bound L T + w_complexity d * place_product_bound L T) := by
      ring
    rw [e, h_regulator_bound]
    linarith
  have h_height_error_eq : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (minkowski_bound_constant K h₁ + Real.log (product_abs_norms_finite_places T) + S₀) ≤ degree_weight_finsupp x := by
    rw [← hg]
    have choice_I2_lower_bound : g * (minkowski_bound_constant K h₁ + Real.log (product_abs_norms_finite_places T) + S₀) ≤ g * (M * place_product_bound L T) :=
      mul_le_mul_of_nonneg_left minkowski_bound_2 hg0
    have choice_alpha_exponential_bound := h_mul_le_6 (g * M) h_vec_mul_zero_2
    have choice_lower_bound : g * (M * place_product_bound L T) = g * M * place_product_bound L T := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos quadratic_form_real_part_nonnegativity 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos quadratic_form_real_part_nonnegativity 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have h_nonneg_cast : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have height_of_finite_family_nonneg : (t : ℝ) + 1 ≠ 0 := by positivity
  have n_plus_r_ne_zero : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have pow_ne_zero_r : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, drop_first_var_aeval ≤ k ∧
      degree_weight_finsupp x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    obtain ⟨k, hk, h_witness_9, sieve_nonzero_cond⟩ := hE
    have from_membership : 1 ≤ k := le_trans drop_first_var_ge_one h_witness_9
    have hω := h_step_bound n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ h_bounded_integral_vecs h1_nonneg T h_infinite_place main_upper_bound_expression hF' a b xs lam aeval_homogeneous_scaling_span_integrality_transcendence (degree_weight_finsupp x) S₀ h_nonneg_2 h_lin_indep h_moment_condition k hk from_membership sieve_nonzero_cond
      h_height_error_eq
    rw [hu₁] at hω
    rw [hs₁] at sieve_nonzero_cond
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * degree_weight_finsupp x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        degree_weight_finsupp x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * degree_weight_finsupp (max_minors_matrix (restrict_columns xs k hk.le)) ≤
        degree_weight_finsupp x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω r_pow_nonneg
    have eval_rename_sum_inr_eq_aeval_map : (C₇ n R d : ℝ) * minkowski_bound_constant K h₁ < degree_weight_finsupp x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have choice_I2_lower_bound : (C₇ n R d : ℝ) * minkowski_bound_constant K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * place_product_bound L T) :=
        mul_le_mul_of_nonneg_left hsS h7
      have choice_alpha_exponential_bound := mul_le_mul_of_nonneg_right choice_I2_lower_bound
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have choice_K_times_bound_choice_cardinality_bounds_2 := h_mul_le_6 _ h_product_lower
      linarith
    have gen_val_le_one := h_transfer_4 n R d K hd L' h₁ h_bounded_integral_vecs h1_nonneg T h_infinite_place main_upper_bound_expression hF' a b xs lam aeval_homogeneous_scaling_span_integrality_transcendence k hk from_membership
      (by linarith)
    refine ⟨bool_injection xs k, pluecker_from L hli hk from_membership ?_, ?_⟩
    · have e := invariant_row_scaling L minpoly_nat_degree_ne_zero (max_minors_matrix (restrict_columns xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact gen_val_le_one
    · have h1 : x' ∈ bool_injection xs k := monotone_height_and_lattice_definitions_3 xs h_witness_9 transition_matrix_existence
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    exfalso
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = degree_weight_finsupp x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    have zero_character_bounded_denominator : 0 ≤ q := by
      rw [hq']
      exact div_nonneg exists_uniform_rank_bound hq.le
    have h_k_exists : ∀ k (hk : k < n), drop_first_var_aeval ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q := by
      intro k hk h_witness_9
      have := hE k hk h_witness_9
      rwa [hs₁, ← hq'] at this
    have hsum := log_sum_bound_polynomial_system_degree_bounds lam ring_equiv_mul_div_identity hlm drop_first_var_ge_one h_drop_le (fun _ => h_lambda_le_one) zero_character_bounded_denominator h_k_exists
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = degree_weight_finsupp x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have v_le_bound_expr : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have main_conjunction_third_group_holds := hMk n R d K hd L' h₁ h_bounded_integral_vecs h1_nonneg T h_infinite_place main_upper_bound_expression hF' a b xs lam aeval_homogeneous_scaling_span_integrality_transcendence
    rw [Real.log_prod (fun j _ => (ring_equiv_mul_div_identity j).ne')] at main_conjunction_third_group_holds
    have h_step_result := (abs_le.mp main_conjunction_third_group_holds).1
    have h_sum_in_span : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤ d * (ε' / 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans v_le_bound_expr) (by linarith)
    have hV := scaled_lhs_upper_bound L L' m h_l_prime_eq T h_infinite_place main_upper_bound_expression h_log_height_nonneg h_x_ne_zero hm log_m_bound h_index_monotone hT''
    rw [← ha, ← hb, hd] at hV
    have moller_character_formula : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hrel : Real.log (height_product_height_and_lattice_definitions x) = d * degree_weight_finsupp x := by
      have e : degree_weight_finsupp x = Real.log (height_product_height_and_lattice_definitions x) / (Module.finrank ℚ K : ℝ) := rfl
      rw [e, hd]
      field_simp
    have h_lam_pos : 0 < lhs L T h_infinite_place main_upper_bound_expression x' := lhs_positivity L T h_infinite_place main_upper_bound_expression h_log_height_nonneg h_index_monotone hT''
    have complexification_tensor_lift : Real.log (lhs L T h_infinite_place main_upper_bound_expression x') ≤ -(n * (d * degree_weight_finsupp x)) - d * ε' := by
      have h1 := Real.log_le_log h_lam_pos (h_lhs_eq.symm ▸ hlhs)
      rw [Real.log_rpow h_rel_bound_3, hrel] at h1
      have e : -((n : ℝ) + 1 / ((t : ℝ) + 1)) * ((d : ℝ) * degree_weight_finsupp x) =
          -(n * (d * degree_weight_finsupp x)) - d * ε' := by
        rw [hε']
        ring
      linarith
    have hip : 0 < ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (infinite_place_norm_positive w h_log_height_nonneg) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x') ≤ d * degree_weight_finsupp x + c := by
      have h1 : Real.log (height_product_height_and_lattice_definitions x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x') +
          Real.log (∏ᶠ v : FinitePlace K, finite_place_sup_norm v x') := by
        unfold height_product_height_and_lattice_definitions
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (infinite_place_norm_positive w h_log_height_nonneg) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (height_product_height_and_lattice_definitions x') = d * degree_weight_finsupp x := by
        have e : degree_weight_finsupp x' = Real.log (height_product_height_and_lattice_definitions x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finite_place_sup_norm v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have h_det_norm_eq := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have aeval_ring_hom_transcendence_composite_result : (C₃ n R d : ℝ) * minkowski_bound_constant K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * place_product_bound L T) := by
      have choice_I2_lower_bound := mul_le_mul_of_nonneg_left hsS h3
      have choice_alpha_exponential_bound : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * place_product_bound L T ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * place_product_bound L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have j_cusp_form_discriminant_decay : (n : ℝ) * c ≤ d * ((n : ℝ) * w_complexity d * place_product_bound L T) := by
      have choice_I2_lower_bound := mul_le_mul_of_nonneg_left obtain_cover (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have choice_alpha_exponential_bound : (n : ℝ) * w_complexity d * place_product_bound L T ≤ d * ((n : ℝ) * w_complexity d * place_product_bound L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have h_main_implication : (n : ℝ) * Real.log (product_abs_norms_finite_places T) ≤ d * ((n : ℝ) * place_product_bound L T) := by
      have h1 : Real.log (product_abs_norms_finite_places T) ≤ place_product_bound L T := by
        rw [hhh']
        linarith
      have choice_I2_lower_bound := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have choice_alpha_exponential_bound : (n : ℝ) * place_product_bound L T ≤ d * ((n : ℝ) * place_product_bound L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have commutator_prop_imp : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * place_product_bound L T) := by
      have choice_I2_lower_bound := mul_le_mul_of_nonneg_left h1_le_ch (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    have morphism_evaluation_at_points : (d : ℝ) * (ε' / 2) ≤ d * (place_product_bound L T * ((n : ℝ) * (w_complexity d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by
      have e : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * place_product_bound L T) +
          d * ((n : ℝ) * w_complexity d * place_product_bound L T) + d * ((n : ℝ) * place_product_bound L T) +
          d * ((n : ℝ) * Cₛ n R d * place_product_bound L T) = d * (place_product_bound L T * ((n : ℝ) * (w_complexity d + Cₛ n R d + 1) +
            (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by ring
      have e2 : (n : ℝ) * (d * degree_weight_finsupp x + c) = n * (d * degree_weight_finsupp x) + n * c := by ring
      linarith
    have hZ' := le_of_mul_le_mul_left morphism_evaluation_at_points (by linarith : (0 : ℝ) < d)
    have hH : degree_weight_finsupp x ≤ 2 * ((t : ℝ) + 1) * ((n : ℝ) * (w_complexity d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1)) * place_product_bound L T := by
      have e : degree_weight_finsupp x = 2 * ((t : ℝ) + 1) * (ε' / 2) := by
        rw [hε']
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hZ' (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
      linarith
    have := h_mul_le_6 _ h_intro_2
    linarith

theorem orthogonal_constant_function_under_auxiliary_hypotheses : main_theorem_part2_polynomial_system_degree_bounds := by
  intro G C₃ C₇ Cₛ w_complexity hMin hMk h_transfer_4 h_poly_identity h_valuation_norm hSc hSP h_step_bound n R d t hn K _ _ hd L T h_infinite_place main_upper_bound_expression hF x hx
    hlhs hA
  obtain ⟨-, -, -, -, -, h_measurable, h_twist_cond, -⟩ := main_result_height_axioms_conjunction
  obtain ⟨hD, h_meet_step, l_pos, h_shifted_eval⟩ := h_twist_cond K n R L T
  have hhh' : place_product_bound L T = 1 + sup_height_over_rows L + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T) := rfl
  have hs : (0 : ℝ) ≤ Cₛ n R d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have submatrix_from_rows : (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) ≤ (iteration_complexity_parameter G C₃ C₇ Cₛ w_complexity n R d t : ℝ) := by
    unfold iteration_complexity_parameter
    push_cast
    have : (0 : ℝ) ≤ 8 * n ^ 2 * (t + 1) * ((C₃ n R d + C₇ n R d + w_complexity d + 1) * (Cₛ n R d + 1) *
        (n + R + 1) * (d + 1) * (R ^ n + 1)) * (G n R d (n ^ 2 * (t + 1) - 1)
          (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) := by positivity
    linarith
  have hK : (4 : ℝ) ^ n * n * (Cₛ n R d + n) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
    have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have lift_to_o_zero : (0 : ℝ) ≤ place_product_bound L T := by linarith
  rcases final_namespace_assembly G C₃ C₇ Cₛ w_complexity hMin hMk h_transfer_4 hSc hSP h_step_bound n R d t hn K hd L T h_infinite_place main_upper_bound_expression hF x
    hx hlhs hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := h_measurable K n R L r hr0
    have e1 : place_product_bound L T ≤ (iteration_complexity_parameter G C₃ C₇ Cₛ w_complexity n R d t : ℝ) * place_product_bound L T := by
      have : (1 : ℝ) ≤ iteration_complexity_parameter G C₃ C₇ Cₛ w_complexity n R d t := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hn1)
            (by linarith)
        linarith
      exact le_mul_of_one_le_left lift_to_o_zero this
    rw [hhh'] at e1 ⊢
    linarith
  · obtain ⟨m, hm, hInt, -⟩ := hSc n R d K hd L
    have minpoly_nat_degree_ne_zero : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
    have hU' : is_special_submodule (fun r => (m r : K) • L r) U :=
      ⟨hU.1, hU.2.1, by rw [invariant_row_scaling L minpoly_nat_degree_ne_zero]; exact hU.2.2⟩
    have h_mul_le_max : (0 : ℝ) ≤ (Cₛ n R d : ℝ) * (1 + sup_height_over_rows L) := mul_nonneg hs (by linarith)
    have h_main_result_2 := h_poly_identity n R K (fun r => (m r : K) • L r) _ hInt h_mul_le_max U hU'
    obtain ⟨y, hy0, hyU, hyh⟩ := h_valuation_norm n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have e1 : (Cₛ n R d : ℝ) * (1 + sup_height_over_rows L) ≤ Cₛ n R d * place_product_bound L T :=
      mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) hs
    have e2 : (n : ℝ) ≤ n * place_product_bound L T := le_mul_of_one_le_right (by linarith) h_shifted_eval
    have eval_rename_sum_inr_eq_aeval_map : (4 : ℝ) ^ n * n * ((Cₛ n R d : ℝ) * (1 + sup_height_over_rows L) + n) ≤
        (4 : ℝ) ^ n * n * (Cₛ n R d + n) * place_product_bound L T := by
      have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
      have choice_I2_lower_bound := mul_le_mul_of_nonneg_left
        (by linarith : (Cₛ n R d : ℝ) * (1 + sup_height_over_rows L) + n ≤ (Cₛ n R d + n) * place_product_bound L T) this
      linarith
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right (hK.trans submatrix_from_rows) lift_to_o_zero
    linarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
