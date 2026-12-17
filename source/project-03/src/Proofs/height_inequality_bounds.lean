module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

open NumberField IsDedekindDomain Module height_discriminant_degree_bounds
open scoped Nat

namespace height_inequality_bounds

theorem height_monotonicity_height_inequality_bounds {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : transcendence_basis_data_gaussian_theta_transformations L K g} {H H' : ℝ} (h : height_bound_property_smooth_frame_approximation_height_bounds m H) (le : H ≤ H') : height_bound_property_smooth_frame_approximation_height_bounds m H' := by
  obtain ⟨L₁, _, _, a, hL⟩ := h
  exact ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => by
    obtain ⟨I, h₀, h₁, h₂⟩ := hL L' K' b hb
    exact ⟨I, h₀, h₁, h₂.trans le⟩⟩

theorem function_bounds (D d : ℕ) :
    0 ≤ discriminant_error_term D d ∧ discriminant_error_term D d ≤ D * d * (D + D !) := by
  have h₁ : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have h₂ : 0 ≤ Real.log (D ! : ℕ) := Real.log_natCast_nonneg _
  have h₃ : Real.log D ≤ D := Real.log_le_self (Nat.cast_nonneg _)
  have h₄ : Real.log (D ! : ℕ) ≤ (D ! : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  unfold discriminant_error_term
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity)⟩

theorem bound_le_iterate_2000 {h B h_scale_4 X complex_valued_graded E c₁ T c₂ d k q g : ℝ} (hh : 2 * h ≤ B * h_scale_4 + c₁)
    (hΔ : h_scale_4 ≤ k * X + complex_valued_graded) (hq : q = d * k) (hd : 1 ≤ d) (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hBg : B ≤ g + 1) (hCD : 0 ≤ complex_valued_graded) (hCE : complex_valued_graded ≤ E) (hc₁ : 0 ≤ c₁) (h_case : c₁ ≤ T) :
    2 * h / q + c₂ ≤ B * (X / d) + ((g + 1) * E + T + c₂) := by
  have hdk : 1 ≤ d * k := one_le_mul_of_one_le_of_one_le hd hk
  have moller_character_formula : d ≠ 0 := by positivity
  have hR : 0 ≤ B * complex_valued_graded + c₁ := by positivity
  have main : 2 * h / q ≤ B * (X / d) + (B * complex_valued_graded + c₁) := by
    rw [hq, div_le_iff₀ (by positivity)]
    have e : (B * (X / d) + (B * complex_valued_graded + c₁)) * (d * k) = B * X * k + (B * complex_valued_graded + c₁) * (d * k) := by
      field_simp
    have h₁ : B * h_scale_4 ≤ B * (k * X + complex_valued_graded) := mul_le_mul_of_nonneg_left hΔ hB
    have h₂ : B * complex_valued_graded + c₁ ≤ (B * complex_valued_graded + c₁) * (d * k) := le_mul_of_one_le_right hR hdk
    nlinarith
  have h_sup_le_sup : B * complex_valued_graded ≤ (g + 1) * E :=
    (mul_le_mul_of_nonneg_right hBg hCD).trans (mul_le_mul_of_nonneg_left hCE (by linarith))
  linarith

end height_inequality_bounds

open height_inequality_bounds in
public theorem counting_function_comparison_main_result : height_inequality_bounds := by
  intro h_equiv h_nonzero_conductor h_snd_eq_zero subfield_membership_2 height_bounds_all hdisc hrel M₁ M₂ C₁ C₂ hθ aeval_homogeneous_scaling_span_integrality_transcendence n K _ A every_mv_polynomial_is_bounded S hS m hm
  obtain ⟨_, h_theta_4⟩ := hθ A.dim n
  obtain ⟨_, h_smooth_frac⟩ := aeval_homogeneous_scaling_span_integrality_transcendence A.dim
  obtain ⟨M, matrix_def_proof⟩ : ∃ M, 8 * M₁ A.dim n * M₂ A.dim = M := ⟨_, rfl⟩
  have hM : 0 < M := by rw [← matrix_def_proof]; positivity
  have z_sub_x_ne_zero : 8 ∣ M := ⟨M₁ A.dim n * M₂ A.dim, by rw [← matrix_def_proof, mul_assoc]⟩
  have h1 : M₁ A.dim n ∣ M := ⟨8 * M₂ A.dim, by rw [← matrix_def_proof]; ring⟩
  have h2 : M₂ A.dim ∣ M := ⟨8 * M₁ A.dim n, by rw [← matrix_def_proof]; ring⟩
  obtain ⟨_, h_pos_zero_two⟩ := h_snd_eq_zero M hM z_sub_x_ne_zero A.dim (finrank ℚ K)
  obtain ⟨σ, Ω, sym_implies, h_g_d_c⟩ := id every_mv_polynomial_is_bounded
  obtain ⟨L, _, _, _, j, i, y, h_extra_48, total_coeff_degree, hi, hy, hζ, bound_helper, hunr⟩ :=
    h_pos_zero_two K A σ Ω S rfl rfl sym_implies h_g_d_c hS
  haveI := h_extra_48
  obtain ⟨F, _, _, ρ, ψ, hρ, hψ⟩ := subfield_membership_2 M hM z_sub_x_ne_zero K A σ Ω sym_implies h_g_d_c L j i y hi hy bound_helper
  obtain ⟨m', hypothesis_name, hcoeff, gauss_theta_result⟩ :=
    height_bounds_all A.dim K L A.functionField_abelian_scheme_morphisms (intermediate_field_from_ratio hM ρ) ψ hψ m
  have hm' : m'.place_good_condition := fun s => by rw [gauss_theta_result]; exact hm _
  have hc : nonzero_conductor_element m := h_nonzero_conductor n K A every_mv_polynomial_is_bounded S hS m hm
  obtain ⟨hmul, hdn⟩ :=
    h_equiv A.dim K L A.functionField_abelian_scheme_morphisms (intermediate_field_from_ratio hM ρ) ψ m m' hψ hypothesis_name hcoeff gauss_theta_result
  obtain ⟨U, t, u, N, eval_ne_zero⟩ := id h_g_d_c
  have hr := hrel M hM z_sub_x_ne_zero K A σ Ω U t u N sym_implies eval_ne_zero L j i y hi hy bound_helper
  have hst := h_smooth_frac M hM h2 Ω sym_implies L i y hy hζ hr F ρ hρ m' hm' (hmul.2 hc)
  have hh := h_theta_4 M hM h1 Ω sym_implies L i y hy
  obtain ⟨D, hd_def⟩ : ∃ D, explicit_degree_bound_height_discriminant_degree_bounds M A.dim (finrank ℚ K) = D := ⟨_, rfl⟩
  rw [hd_def] at total_coeff_degree hunr
  have hΔ := hdisc D (finrank ℚ K) K L rfl total_coeff_degree S hunr
  have hrank : finrank ℚ K * finrank K L = finrank ℚ L := Module.finrank_mul_finrank ℚ K L
  have pos_power_term : 0 < finrank ℚ L := Module.finrank_pos
  have h_k_pos : 0 < finrank K L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hrank; omega
  have finrank_pos_6 : 0 < finrank ℚ K := Module.finrank_pos
  have log_ratio_nonneg : finrank ℚ L ≤ D * finrank ℚ K := by
    rw [← hrank, mul_comm]; exact Nat.mul_le_mul_right _ total_coeff_degree
  have h_case : (C₁ A.dim n M (finrank ℚ L) : ℝ) ≤
      ∑ d' ∈ Finset.range (D * finrank ℚ K + 1), (C₁ A.dim n M d' : ℝ) :=
    Finset.single_le_sum (f := fun d' => (C₁ A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le log_ratio_nonneg))
  have hBg : (A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ) ≤ A.dim + 1 := by
    have : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [(A.dim.cast_nonneg : (0 : ℝ) ≤ A.dim)]
  obtain ⟨hCD, hCE⟩ := function_bounds D (finrank ℚ K)
  refine height_monotonicity_height_inequality_bounds (hdn _ hst) ?_
  simp only [degree_bound_formula_smooth_frame_approximation_height_bounds, matrix_def_proof, hd_def]
  push_cast
  exact bound_le_iterate_2000 hh hΔ (by exact_mod_cast hrank.symm) (by exact_mod_cast finrank_pos_6)
    (by exact_mod_cast h_k_pos) (by positivity) hBg hCD hCE (Nat.cast_nonneg _) h_case

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
