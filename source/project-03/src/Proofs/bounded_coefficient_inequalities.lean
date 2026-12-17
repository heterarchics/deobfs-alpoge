import Proofs.support_weight_truncation

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem tau_bounds {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (h : hilbert_nullstellensatz_core.diophantine_approximation_conditions s k Q J z ρ u g τ γ) (l : ι) : 0 ≤ τ l ∧ τ l ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.1 l
  have h0 : 0 ≤ negation_vector (z l) := Real.log_nonneg (le_max_left _ _)
  exact ⟨by nlinarith, h2⟩

theorem gamma_bounds {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (hφ : Fintype.card φ ≤ k) (h : hilbert_nullstellensatz_core.diophantine_approximation_conditions s k Q J z ρ u g τ γ) {j : ℕ} (hj : j < s) :
    0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4 := by
  obtain ⟨hf, -, h_diag_bound, hγ⟩ := h.2.2 j hj
  refine ⟨h_diag_bound, ?_⟩
  have log_height_bound_2 : ∀ f, (g j f : ℝ) * (negation_vector (eval z (u j f)) / J) ≤ (k : ℝ) * (1 / 4) := by
    intro f
    obtain ⟨-, hg, -, hl⟩ := hf f
    have h0 : 0 ≤ negation_vector (eval z (u j f)) := Real.log_nonneg (le_max_left _ _)
    have hx : negation_vector (eval z (u j f)) / J ≤ 1 / 4 := by
      rw [div_le_iff₀ left_kernel_of_one_minus_eps]
      linarith
    exact mul_le_mul (by exact_mod_cast hg) hx (div_nonneg h0 left_kernel_of_one_minus_eps.le) (Nat.cast_nonneg k)
  have hsum : ∑ f, (g j f : ℝ) * (negation_vector (eval z (u j f)) / J) ≤
      (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
    calc _ ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum fun f _ => log_height_bound_2 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) (by positivity)
  have from_membership : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  nlinarith

end

theorem count_bound_formula_equals_four_n_plus_one_k_squared (n k : ℕ) : (count_bound_formula n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold count_bound_formula
  push_cast
  ring

theorem nat_ceil_count_bound_times_x_upper_bound {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(count_bound_formula n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [count_bound_formula_equals_four_n_plus_one_k_squared]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

theorem bound_witt_vector_weight_filtration {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : degree_bound_with_growth n k γ i ≤ 3 * k ^ 5 := by
  have hc := nat_ceil_count_bound_times_x_upper_bound (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold degree_bound_with_growth
  linarith

theorem node_scale_times_derivation_embedding_bound {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (h_diag_bound : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : node_scale_map n k * (degree_bound_with_growth n k γ i : ℝ) ≤ shifted_ratio k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have r_nonneg : (0 : ℝ) < (count_bound_formula n k : ℝ) := by rw [count_bound_formula_equals_four_n_plus_one_k_squared]; positivity
  have hr0 : (0 : ℝ) ≤ (count_bound_formula n k : ℝ) * γ i := mul_nonneg r_nonneg.le h_diag_bound
  have hD1 : (degree_bound_with_growth n k γ i : ℝ) ≤ (count_bound_formula n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold degree_bound_with_growth
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have local_cont_diff_congruence_2 : (degree_bound_with_growth n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast bound_witt_vector_weight_filtration hk hn hγ
  have hA : 1 / (count_bound_formula n k : ℝ) * (degree_bound_with_growth n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (count_bound_formula n k : ℝ) * (degree_bound_with_growth n k γ i : ℝ)
        ≤ 1 / (count_bound_formula n k : ℝ) * ((count_bound_formula n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [count_bound_formula_equals_four_n_plus_one_k_squared]
          field_simp
  have hB : decay_rate_formula k * (degree_bound_with_growth n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ decay_rate_formula k := by unfold decay_rate_formula; positivity
    calc decay_rate_formula k * (degree_bound_with_growth n k γ i : ℝ) ≤ decay_rate_formula k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left local_cont_diff_congruence_2 hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold decay_rate_formula
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) * (degree_bound_with_growth n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (four_times_k k : ℝ) := by unfold four_times_k; push_cast; positivity
  unfold node_scale_map shifted_ratio
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (four_times_k k : ℝ) - (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) / (four_times_k k : ℝ) * (degree_bound_with_growth n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) * (degree_bound_with_growth n k γ i : ℝ)) / (four_times_k k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem main_result_bounded_coefficients_inequalities : bounded_coefficients_inequalities_statement := by
  intro ι κ φ _ _ _ n s k hφ hn hnk diophantine_condition J z ρ u g τ γ left_kernel_of_one_minus_eps h
  have hk : 1 ≤ k := by omega
  have transition_matrix_existence : 0 < k := by omega
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := tau_bounds left_kernel_of_one_minus_eps h l
    have hr0 : (0 : ℝ) ≤ (count_bound_formula n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨h0, (Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold sum_lo_sq_times
    apply Nat.ceil_le.2
    rw [count_bound_formula_equals_four_n_plus_one_k_squared]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨h_diag_bound, hγ⟩ := gamma_bounds left_kernel_of_one_minus_eps hφ h hi
    refine ⟨h_diag_bound, hγ, ?_, ?_, node_scale_times_derivation_embedding_bound hk hnk h_diag_bound hγ⟩
    · unfold degree_bound_with_growth
      push_cast
      linarith [Nat.le_ceil ((count_bound_formula n k : ℝ) * γ i)]
    · have hc := nat_ceil_count_bound_times_x_upper_bound (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right transition_matrix_existence (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right transition_matrix_existence (by norm_num)
      have e : degree_bound_coefficient_witt_vector_weight_filtration n k = 12 * ((n + 1) * k ^ 5) := by unfold degree_bound_coefficient_witt_vector_weight_filtration count_bound_formula; ring
      rw [e]
      unfold degree_bound_with_growth
      linarith
  · have exponential_size_bound : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have product_le_exponential : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right transition_matrix_existence (by norm_num)
    have card_le_two_pow_threshold : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right transition_matrix_existence (by norm_num)
    have e : degree_bound_coefficient_witt_vector_weight_filtration n k = 12 * ((n + 1) * k ^ 5) := by unfold degree_bound_coefficient_witt_vector_weight_filtration count_bound_formula; ring
    rw [e]
    unfold scaled_k_pow8
    linarith

end bounded_height_framework.E.diophantine_approximation_main_4
