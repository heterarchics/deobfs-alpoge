import Proofs.witt_vector_approximation_4

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
open bounded_height_framework_2.E.diophantine_approximation_main_2 (count_bound_formula sum_lo_sq_times scaled_k_pow8 node_scale_map shifted_ratio derivation_along_embedding degree_bound_coefficient_witt_vector_weight_filtration decay_rate_formula four_times_k)

private theorem formula_diophantine_approximation_main_9 (n k : ℕ) : (count_bound_formula n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold count_bound_formula
  push_cast
  ring

private theorem nat_ceil_count_bound_times_x_upper_bound {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(count_bound_formula n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [formula_diophantine_approximation_main_9]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem derivation_embedding_bound {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : derivation_along_embedding n k γ i ≤ 3 * k ^ 5 := by
  have hc := nat_ceil_count_bound_times_x_upper_bound (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold derivation_along_embedding
  linarith

private theorem node_scale_product_bound {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (h_diag_bound_2 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : node_scale_map n k * (derivation_along_embedding n k γ i : ℝ) ≤ shifted_ratio k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have r_nonneg : (0 : ℝ) < (count_bound_formula n k : ℝ) := by rw [formula_diophantine_approximation_main_9]; positivity
  have hr0 : (0 : ℝ) ≤ (count_bound_formula n k : ℝ) * γ i := mul_nonneg r_nonneg.le h_diag_bound_2
  have hD1 : (derivation_along_embedding n k γ i : ℝ) ≤ (count_bound_formula n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold derivation_along_embedding
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have local_cont_diff_congruence : (derivation_along_embedding n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast derivation_embedding_bound hk hn hγ
  have hA : 1 / (count_bound_formula n k : ℝ) * (derivation_along_embedding n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (count_bound_formula n k : ℝ) * (derivation_along_embedding n k γ i : ℝ)
        ≤ 1 / (count_bound_formula n k : ℝ) * ((count_bound_formula n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [formula_diophantine_approximation_main_9]
          field_simp
  have hB : decay_rate_formula k * (derivation_along_embedding n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ decay_rate_formula k := by unfold decay_rate_formula; positivity
    calc decay_rate_formula k * (derivation_along_embedding n k γ i : ℝ) ≤ decay_rate_formula k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left local_cont_diff_congruence hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold decay_rate_formula
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) * (derivation_along_embedding n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (four_times_k k : ℝ) := by unfold four_times_k; push_cast; positivity
  unfold node_scale_map shifted_ratio
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (four_times_k k : ℝ) - (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) / (four_times_k k : ℝ) * (derivation_along_embedding n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) * (derivation_along_embedding n k γ i : ℝ)) / (four_times_k k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem parameter_inequality_bounds_main : parameter_inequality_bounds_diophantine_approximation_main_9 := by
  intro ι n s k τ γ g hn hnk hτ h_n
  have hk : 1 ≤ k := by omega
  have transition_matrix_existence : 0 < k := by omega
  have e : degree_bound_coefficient_witt_vector_weight_filtration n k = 12 * ((n + 1) * k ^ 5) := by unfold degree_bound_coefficient_witt_vector_weight_filtration count_bound_formula; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (count_bound_formula n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold sum_lo_sq_times
    apply Nat.ceil_le.2
    rw [formula_diophantine_approximation_main_9]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, h_diag_bound_2, hγ⟩ := h_n i hi
    refine ⟨?_, ?_, node_scale_product_bound hk hnk h_diag_bound_2 hγ⟩
    · unfold derivation_along_embedding
      push_cast
      linarith [Nat.le_ceil ((count_bound_formula n k : ℝ) * γ i)]
    · have hc := nat_ceil_count_bound_times_x_upper_bound (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right transition_matrix_existence (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right transition_matrix_existence (by norm_num)
      rw [e]
      unfold derivation_along_embedding
      linarith
  · have box_power : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have box_scalar_multiple : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right transition_matrix_existence (by norm_num)
    have card_le_two_pow_threshold : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right transition_matrix_existence (by norm_num)
    rw [e]
    unfold scaled_k_pow8
    linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
