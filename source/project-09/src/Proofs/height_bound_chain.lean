import Proofs.height_bound_growth

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open elimination_height_bounds diophantine_approximation_height_bounds NumberField Height MvPolynomial Module V V.height_bound_system System

private theorem log_discriminant_nonneg_height_bound_growth_functions (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem main_height_bound_chain_holds : main_height_bound_chain_height_bound_growth_functions := by
  intro block_to_move_alt option_eval_helper filtration_shift_parameters euler 𝒟 a b frames S Λ ε hε lead hl
  obtain ⟨k, M, hcov⟩ := block_to_move_alt S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose galois_orbit_finiteness_2 hCf using hG
  obtain ⟨e, H, hH, h_j_bound_5, existence_special_eigenvector⟩ := hcov G
  obtain ⟨c, hc⟩ := option_eval_helper S Λ lead hl
  classical
  refine ⟨e, fun d => if hd : d ∈ 𝒟 then ∑ j, |galois_orbit_finiteness_2 j d hd| + |c| * d else 0, ?_⟩
  intro F _ _ x v total_coeff_degree hΛ hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_j_bound_5, hx⟩
  right
  obtain ⟨j, z, witness_exists_4, h_eventually_eq, hzx⟩ := existence_special_eigenvector F x v hyp hn hx
  obtain ⟨α, γ, hα, hγ, intertwining_structured_decomposition_partition_3⟩ := hc F x v hΛ hyp hn
  have hfr := hCf j (finrank ℚ F) total_coeff_degree F rfl x v z hyp hn witness_exists_4 h_eventually_eq hzx α γ hα hγ
  have complex_sign_to_zmod2 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dite_eq_left h
  have house_one_le_one_house_function_and_theta_polynomials : z.val 1 = 1 := by
    rw [complex_sign_to_zmod2 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, log_height_by_label S.β x b := by
    refine filtration_shift_parameters (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, house_one_le_one_house_function_and_theta_polynomials]
    · intro i
      rcases (M j).x_inl_formula i with h | ⟨l, h⟩
      · left
        simp only [h, house_one_le_one_house_function_and_theta_polynomials]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, complex_sign_to_zmod2 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push Not at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := log_discriminant_nonneg_height_bound_growth_functions F
  have hbL : 1 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL
    linarith
  have h1 : galois_orbit_finiteness_2 j (finrank ℚ F) total_coeff_degree ≤ ∑ i, |galois_orbit_finiteness_2 i (finrank ℚ F) total_coeff_degree| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (galois_orbit_finiteness_2 i (finrank ℚ F) total_coeff_degree))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + b * Real.log |(discr F : ℝ)|)
  have h5 : |c| * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) * (1 + b * Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h3 hbL
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left hy hε.le
  beta_reduce at hfr ⊢
  rw [dite_eq_left total_coeff_degree]
  nlinarith

end bounded_height_framework.decomposition_data_divisor_weight_renamings
