module

public import Proofs.discriminant_height_bounds_3

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Module Height height_discriminant_degree_bounds

theorem height_bound_implication_main : height_bound_implication_height_discriminant_degree_bounds := by
  intro M₁ C₁ D small_height_approximation hT hA hB g n
  obtain ⟨hM₁, h_threshold_le_t⟩ := hT (8 * g) n
  refine ⟨by positivity, dvd_mul_right 8 _, fun M hM hdvd d => ?_⟩
  have z_sub_x_ne_zero : 8 ∣ M := (dvd_mul_right 8 _).trans hdvd
  have h1 : M₁ (8 * g) n ∣ M := (dvd_mul_left _ 8).trans hdvd
  intro K _ X S σ U t u hK hX cone_satisfaction_2 exp_nilpotent_intertiner
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, log_ratio_nonneg, hfac, opaque_X_property_from_group_data⟩ :=
    hA g M hM z_sub_x_ne_zero d K X S σ U t u hK hX cone_satisfaction_2 exp_nilpotent_intertiner
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, log_ratio_nonneg, hfac, ?_⟩
  have hθ := h_threshold_le_t M hM h1 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hB (D g M d) d K L hKL hK log_ratio_nonneg S opaque_X_property_from_group_data
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set rank_preserving_extension : ℕ → ℝ := fun k => (C₁ (8 * g) n M k : ℝ) with twisted_period_cond
  have boolean_weight : rank_preserving_extension (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D g M d + 1), rank_preserving_extension k := by
    have b : rank_preserving_extension (finrank ℚ L) / finrank ℚ L ≤ rank_preserving_extension (finrank ℚ L) :=
      div_le_self (Nat.cast_nonneg _) house_one_le_one_house_function_and_theta_polynomials
    have c : rank_preserving_extension (finrank ℚ L) ≤ ∑ k ∈ Finset.range (D g M d + 1), rank_preserving_extension k :=
      Finset.single_le_sum (f := rank_preserving_extension) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le log_ratio_nonneg))
    linarith
  have independent_on_Z : (0 : ℝ) ≤ 8 * g + 1 / (n + 1 : ℝ) := by positivity
  have h_theta_5 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + 1 / (n + 1 : ℝ)) * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
        rank_preserving_extension (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    simpa [twisted_period_cond] using hθ
  have hmul := mul_le_mul_of_nonneg_left hdisc independent_on_Z
  unfold explicit_height_bound_formula_height_discriminant_degree_bounds
  simp only [twisted_period_cond] at boolean_weight h_theta_5
  nlinarith

end bounded_height_framework_2.gaussian_theta_transformations
