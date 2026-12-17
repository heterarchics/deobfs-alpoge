import Proofs.langlands_chamber_conditions

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

private theorem ht_nonneg_height_degree_bounds_3 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem vector_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ conductor_sum c := by
  unfold conductor_sum
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c j)]

private theorem house_degree_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski K := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem field_quantity_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ height_bound_constant_def K := by
  unfold height_bound_constant_def
  linarith [Real.log_natCast_nonneg (finrank ℚ K), house_degree_nonneg K]

private theorem n_le_n_plus_one_pow_n (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem k_le_explicit_bound (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem parameter_bounds_under_arithmetic_hypotheses : weight_and_valuation_bounds := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK h_kernel_bound_3 hKW hT h_first_3 left_kernel_of_one_minus_eps
  refine ⟨(k_le_explicit_bound k K s y).trans (hT.trans (h_kernel_bound_3.trans h_first_3)),
    hK.trans ((n_le_n_plus_one_pow_n K).trans (hKW.trans h_first_3)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (vector_height_nonneg c) (field_quantity_nonneg F))).trans left_kernel_of_one_minus_eps

end bounded_height_framework_2.witt_vector_valuation_filtration
