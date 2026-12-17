module
public import Proofs.diophantine_approximation_3

@[expose] public section

open MvPolynomial

namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

private theorem nonneg_filtered_submodule_main_theorem (x : ℤ) : 0 ≤ bounded_height_framework.negation_vector x := Real.log_nonneg (le_max_left _ _)

private theorem zero_filtered_submodule_main_theorem : bounded_height_framework.negation_vector 0 = 0 := by
  simp [bounded_height_framework.negation_vector]

private theorem sub_triangle_ineq (x y : ℤ) : bounded_height_framework.negation_vector (x - y) ≤ bounded_height_framework.negation_vector x + bounded_height_framework.negation_vector y + Real.log 2 := by
  unfold bounded_height_framework.negation_vector
  have hu : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have boolean_component_weight : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have hxu : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have hyv : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  have distance_triangle_ineq : |((x - y : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := by
    have h := abs_add_le (x : ℝ) (-(y : ℝ))
    rw [abs_neg, ← sub_eq_add_neg] at h
    push_cast
    exact h
  have hmax : max 1 |((x - y : ℤ) : ℝ)| ≤ 2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)| := by
    apply max_le <;> nlinarith
  calc Real.log (max 1 |((x - y : ℤ) : ℝ)|)
      ≤ Real.log (2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)|) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (max 1 |(x : ℝ)|) + Real.log (max 1 |(y : ℝ)|) + Real.log 2 := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
        ring

theorem rename_monomial_coeff_factorization {ι ι' : Type} {e : ι → ι'} (he : Function.Injective e)
    (F : MvPolynomial ι ℤ) (b m : ι' →₀ ℕ) :
    (rename e F * monomial b 1).coeff m = 0 ∨ ∃ c, (rename e F * monomial b 1).coeff m = F.coeff c := by
  rw [coeff_mul_monomial']
  split_ifs with h
  · rw [mul_one]
    by_cases hd : ∃ u, Finsupp.mapDomain e u = m - b
    · obtain ⟨u, hu⟩ := hd
      rw [← hu]
      exact Or.inr ⟨u, coeff_rename_mapDomain e he F u⟩
    · push_neg at hd
      exact Or.inl (coeff_rename_eq_zero e F _ fun u hu => absurd hu (hd u))
  · exact Or.inl rfl

theorem monomial_totalDegree_le_degree {ι : Type} (b : ι →₀ ℕ) :
    (monomial b (1 : ℤ)).totalDegree ≤ b.degree :=
  (totalDegree_monomial b one_ne_zero).le

theorem rename_multiply_height_bound_filtered_submodule_main_theorem_3 : rename_multiply_height_bound_filtered_submodule_main_theorem_2 := by
  unfold rename_multiply_height_bound_filtered_submodule_main_theorem_2
  intro ι ι' e k k' Q J F a a' he qj_le_mu hF ha ha'
  unfold bounded_height_framework.height_bound_algebraic_independence at hF ⊢
  obtain ⟨total_coeff_degree, hcoeff⟩ := hF
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have left_kernel_of_one_minus_eps : 0 ≤ J := by linarith
  have h_j_bound_5 : ∀ c : ℤ, (c = 0 ∨ ∃ d, c = F.coeff d) → 3 * (Q : ℝ) * bounded_height_framework.negation_vector c ≤ J := by
    rintro c (rfl | ⟨d, rfl⟩)
    · rw [zero_filtered_submodule_main_theorem, mul_zero]
      exact left_kernel_of_one_minus_eps
    · have h := hcoeff d
      push_cast at h
      exact h
  have h_deriv_degree_le : ∀ b : ι' →₀ ℕ, k + b.degree ≤ k' → (rename e F * monomial b 1).totalDegree ≤ k' := by
    intro b hb
    calc (rename e F * monomial b 1).totalDegree
        ≤ (rename e F).totalDegree + (monomial b (1 : ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ F.totalDegree + b.degree :=
          Nat.add_le_add (totalDegree_rename_le _ _) (monomial_totalDegree_le_degree b)
      _ ≤ k' := by omega
  refine ⟨⟨h_deriv_degree_le a ha, fun m => ?_⟩, ⟨?_, fun m => ?_⟩⟩
  · have h1 := h_j_bound_5 _ (rename_monomial_coeff_factorization he F a m)
    have h2 := mul_nonneg h_log_height_nonneg_2 (nonneg_filtered_submodule_main_theorem ((rename e F * monomial a 1).coeff m))
    nlinarith
  · rw [mul_sub]
    exact (totalDegree_sub _ _).trans (max_le (h_deriv_degree_le a ha) (h_deriv_degree_le a' ha'))
  · rw [mul_sub, coeff_sub]
    have h1 := h_j_bound_5 _ (rename_monomial_coeff_factorization he F a m)
    have h2 := h_j_bound_5 _ (rename_monomial_coeff_factorization he F a' m)
    have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h3 := mul_le_mul_of_nonneg_left nonvanishing_log_representation h_log_height_nonneg_2
    have h4 := mul_le_mul_of_nonneg_left (sub_triangle_ineq ((rename e F * monomial a 1).coeff m)
      ((rename e F * monomial a' 1).coeff m)) h_log_height_nonneg_2
    nlinarith

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
