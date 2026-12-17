import Proofs.diophantine_complexity_bounds_2

open MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace bounded_height_framework.adelic_transcendence_setup

private theorem valuation_decomposition_two_parts (p : ℕ) [Fact p.Prime] (n : ℕ) (ω : Fin 2 → ℝ) (x : grid_index_type (const_fin_fun 2 n)) :
    dual_vector_sum_formula p ω x = ω 0 * dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {0}) x + ω 1 * dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {1}) x := by
  simp [weighted_sum_fintype_formula, Fin.sum_univ_two, indicator_function_graded_ideal_witt_constructions]

private theorem weighted_sum_upper_bound_diophantine_complexity_bounds {t₀ t₁ x₀ x₁ D N : ℝ} (ht₀ : 0 ≤ t₀) (h_t0_le_quarter : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁)
    (t1_le_quarter : t₁ ≤ 1 / 4) (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 t1_le_quarter) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 h_t0_le_quarter) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h_t0_le_quarter) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 t1_le_quarter) (sub_nonneg.2 h₁)]

private theorem error_term_def {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + (e + m + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * D - (((e + 1 : ℕ) : ℝ) + m + 1) * (4 * m + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have coroot_commutes_with_other_e : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' coroot_commutes_with_other_e zero_le_one (by linarith)]

theorem main_theorem_opaque_prop_b : valuation_set_filtration_properties := by
  intro h_intro_66 h_product_bound_5 p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [constrained_submodule_diophantine_complexity_bounds, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, h_matrix_identity⟩ := hP
  have hk' : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have h_cast_left : (N : ℝ) ≤ k := by
    have : N ≤ k := le_trans (le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left (N + 1) (by positivity))) hk'
    exact_mod_cast this
  have h_top_le_preimage : algebra_map_embedding p K r m P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 ((h_intro_66 p K r m).1 1 N P hPN) a ha).trans h_cast_left
  have algebra_map_in_graded_ideal : algebra_map_embedding p K r m P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (weight_function_diophantine_complexity_bounds D N κ τ 0) := by
    refine (h_intro_66 p K r m).1 τ _ P (mem_closed_sublevel_iff.2 fun a ha => ?_)
    have h1 := mem_closed_sublevel_iff.1 hPN a ha
    have h0 := mem_closed_sublevel_iff.1 (hPi 0) a ha
    have h_coeff_eq_4 := mem_closed_sublevel_iff.1 (hPi 1) a ha
    rw [valuation_decomposition_two_parts] at h1 ⊢
    rw [weight_function_diophantine_complexity_bounds]
    exact weighted_sum_upper_bound_diophantine_complexity_bounds (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using h_coeff_eq_4)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_top_le_preimage, algebra_map_in_graded_ideal⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  simp only [null, sup_bot_eq]
  by_cases h0 : fin_to_finsupp_polynomial_split_and_degree_bounds r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (algebra_map_embedding p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) h_top_le_preimage
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ (e : ℕ) * D := by
    simp only [fin_to_finsupp_polynomial_split_and_degree_bounds] at h0; omega
  have he : 1 ≤ (e : ℕ) := by
    rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have boolean_component_weight := h_matrix_identity v ((e : ℕ) + 1) (by omega) (by omega)
  have log_height_division_bound := h_product_bound_5 p K r m N (fin_to_finsupp_polynomial_split_and_degree_bounds r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN boolean_component_weight
    (by simpa [fin_to_finsupp_polynomial_split_and_degree_bounds] using error_term_def hm he hG)
  simpa [choose_witness] using log_height_division_bound

end bounded_height_framework.adelic_transcendence_setup
