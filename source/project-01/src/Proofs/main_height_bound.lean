module

public import Proofs.galois_degree_discriminant_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Module height_discriminant_degree_bounds

theorem main_height_bound_theorem : main_height_bound_theorem_height_discriminant_degree_bounds_2 := by
  intro M₀ h_chart_nonvanishing D construction_data_bounded_families_cusp_forms hθ h₁ h₂ h₃ h₄ h₅ h₆ g n d K _ A hd hg every_mv_polynomial_is_bounded S hS m hm
  obtain ⟨_, h_theta_5⟩ := hθ g n
  set M := 8 * M₀ g n
  have hM : 0 < M := by positivity
  obtain ⟨_, subfield_membership_2⟩ := h₁ M hM (dvd_mul_right 8 _) g d
  set D' := D M g d
  have h_finrank_bound_4 := h₄ D' d
  obtain ⟨σ, Ω, sym_implies, h_g_d_c⟩ := every_mv_polynomial_is_bounded
  subst hg
  obtain ⟨L, _, _, _, j, i, y, _, total_coeff_degree, hi, hy, hζ, bound_helper, hunr⟩ :=
    subfield_membership_2 K A σ Ω S hd rfl sym_implies h_g_d_c hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ M hM (dvd_mul_right 8 _) K A σ Ω sym_implies h_g_d_c L j i y hi hy bound_helper
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.function_field_adjoin (intermediate_field_from_ratio hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, eval_ne_zero⟩ := id h_g_d_c
  have h_ih_result_6 := h₆ M hM (dvd_mul_right 8 _) K A σ Ω U t u N sym_implies eval_ne_zero L j i y hi hy bound_helper
  have hL := h_theta_5 M hM (dvd_mul_left (M₀ A.dim n) 8) (finrank ℚ L) Ω sym_implies L i y rfl hy hζ h_ih_result_6
    F ρ hρ m' hm'
  have hdisc := h_finrank_bound_4 K L hd total_coeff_degree S hunr
  have tower_degree_lower_bound : finrank ℚ L ≤ D' * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d total_coeff_degree
  set T := ∑ d' ∈ Finset.range (D' * d + 1), (h_chart_nonvanishing A.dim n M d' : ℝ)
  have h_theta_le : (h_chart_nonvanishing A.dim n M (finrank ℚ L) : ℝ) ≤ T :=
    Finset.single_le_sum (f := fun d' => (h_chart_nonvanishing A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le tower_degree_lower_bound))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set k : ℝ := (finrank K L : ℝ)
  set B : ℝ := (A.dim : ℝ) + 1 / (n + 1 : ℝ)
  have hB : 0 ≤ B := by positivity
  have h_l1_norm_height : B * construction_data_bounded_families_cusp_forms D' d ≤ B * |construction_data_bounded_families_cusp_forms D' d| := mul_le_mul_of_nonneg_left (le_abs_self _) hB
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_prod_bound : 0 ≤ B * |construction_data_bounded_families_cusp_forms D' d| + T := add_nonneg (mul_nonneg hB (abs_nonneg _)) hT
  have finrank_eq_3 : B * Real.log |(discr L : ℝ)| + (h_chart_nonvanishing A.dim n M (finrank ℚ L) : ℝ) ≤
      k * (B * X + (B * |construction_data_bounded_families_cusp_forms D' d| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (k * X + construction_data_bounded_families_cusp_forms D' d) :=
      mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (k : EReal) * m.adjusted_height ≤
      ((k * (B * X + (B * |construction_data_bounded_families_cusp_forms D' d| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 finrank_eq_3))
  have hbound := ereal_mul_le_cancel_left (by linarith) key
  refine hbound.trans (EReal.coe_le_coe_iff.2 ?_)
  have hceil : B * |construction_data_bounded_families_cusp_forms D' d| + T ≤ (explicit_height_constant_height_discriminant_degree_bounds M₀ h_chart_nonvanishing D construction_data_bounded_families_cusp_forms A.dim n d : ℝ) := by
    unfold explicit_height_constant_height_discriminant_degree_bounds
    exact Nat.le_ceil _
  linarith

end bounded_height_framework_2.gaussian_theta_transformations
