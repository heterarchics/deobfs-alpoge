module
public import Proofs.computable_height_bound_params
public import Proofs.sparse_set_count_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

open bounded_height_framework.squarefree_value_density_3.sub_3

theorem cardinality_bound_from_gap_condition_computable_height_bound_parameters_2 : cardinality_bound_from_gap_condition_computable_height_bound_parameters_3 := by
  intro P η l₀ M hη h_lift_solution hP X
  classical
  set K := 2 * (l₀ + 1) with h_k_def_2
  set X₀ := 2 * M + 2 with h_x_zero_def
  have h_complexity_eq : (linear_bound_param l₀ M : ℝ) = 20 * (K : ℝ) + 2 * X₀ := by
    simp only [h_k_def_2, h_x_zero_def, linear_bound_param]; push_cast; ring
  rw [h_complexity_eq]
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    have hC : (0 : ℝ) ≤ 20 * (K : ℝ) + 2 * X₀ := by positivity
    rcases Nat.eq_zero_or_pos X with rfl | hpos
    · have h0 : (1 - η) ≠ 0 := by linarith
      simp [Real.zero_rpow h0]
    have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η) :=
      Real.one_le_rpow (by exact_mod_cast hpos) (by linarith)
    by_cases hX : X < X₀
    · have h1 : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ X := by
        have : {m ∈ Finset.Icc 1 X | P m}.card ≤ X :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      have h2 : (X : ℝ) ≤ X₀ := by exact_mod_cast hX.le
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h_log_height_nonneg_4 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
      nlinarith
    · replace hX := not_lt.1 hX
      have hY : X / 2 < X := Nat.div_lt_self hpos (by norm_num)
      have hsplit : {m ∈ Finset.Icc 1 X | P m} ⊆
          {m ∈ Finset.Icc 1 (X / 2) | P m} ∪ {m ∈ Finset.Icc (X / 2 + 1) X | P m} := by
        intro m hm
        have hm' := Finset.mem_filter.1 hm
        have h_def_4 := Finset.mem_Icc.1 hm'.1
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        by_cases h : m ≤ X / 2
        · exact Or.inl ⟨⟨h_def_4.1, h⟩, hm'.2⟩
        · exact Or.inr ⟨⟨by omega, h_def_4.2⟩, hm'.2⟩
      have ideal_restriction_norm_bound := ih (X / 2) hY
      have bound_monotone_exponent := upper_half_count_bound P η l₀ M hη h_lift_solution hP (X := X) hX
      have half_r_s_eq := complementary_power_bound h_lift_solution X
      have hcard : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤
          {m ∈ Finset.Icc 1 (X / 2) | P m}.card + {m ∈ Finset.Icc (X / 2 + 1) X | P m}.card := by
        exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have house_pow_le_pow_house : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η) := by positivity
      calc ({m ∈ Finset.Icc 1 X | P m}.card : ℝ)
          ≤ (20 * (K : ℝ) + 2 * X₀) * ((X / 2 : ℕ) : ℝ) ^ (1 - η) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            linarith
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (3 / 4 * (X : ℝ) ^ (1 - η)) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            gcongr
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (X : ℝ) ^ (1 - η) := by nlinarith

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
