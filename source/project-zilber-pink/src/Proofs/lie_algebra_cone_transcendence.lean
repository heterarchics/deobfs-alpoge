import Proofs.uniformly_expressible_decomp
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
open Matrix Complex Filter Topology Metric
open almost_complex_lattice_automorphic.L
theorem x_eps_minus_p_factors (hc : Lie.main_structural_properties) (coe : Lie.coefficient_integral_formula) (aut : N.structural_axioms) (cone : image_density_property) : eigenform_growth_bound_property := by
  intro D b x h hP
  obtain ⟨g, N, d, W, g₁, hd, h_surj_3, h1, h2, h3⟩ := mem_open_map_mul hc coe aut cone D b x h hP
  obtain ⟨C, c, hg, hb⟩ := (cone D).2.2.2.2
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg _ ho).2.2.2.2
  obtain ⟨w, hw1, hw⟩ := finite_matrix_is_bounded (W.map (Int.castRingHom ℝ))
  obtain ⟨a, imaginary_part_inequality, ha⟩ := finite_matrix_is_bounded g₁
  let β : ℝ → ℝ → ℝ := fun u S => Fintype.card (Fin N → Fin D.n) * w *
    (Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * a * (C * (1 + u))) * (C * S)) ^ Fintype.card (Fin N)
  let Λ : ℝ → ℝ := fun S => C * S ^ c * (Fintype.card (Fin N → Fin D.n) * β ‖D.y₀‖ S * β ‖D.y₀‖ S * d.factorial)
  let Z : ℝ → ℝ := fun S => (1 + S ^ 2 * (C * S ^ c)) * β (C * (S ^ 2 * Λ S)) S
  have k : ∀ {t : ℝ}, 0 ≤ t → polynomial_growth_bound_matrix_dominated_growth (fun S : ℝ => S) fun _ => t := polynomial_growth_bound_matrix_dominated_growth.const
  have pβ : ∀ f : ℝ → ℝ, polynomial_growth_bound_matrix_dominated_growth (fun S => S) f → polynomial_growth_bound_matrix_dominated_growth (fun S => S) fun S => β (f S) S := fun f hf =>
    (k (by positivity)).mul ((((k (Nat.cast_nonneg _)).mul ((k (by positivity)).mul ((k hC).mul hf.big_o_add_one))).mul
      ((k hC).mul polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth)).pow _)
  have section_map_morphism_pullback : polynomial_growth_bound_matrix_dominated_growth (fun S : ℝ => S) fun S => C * S ^ c := (k hC).mul (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth.pow c)
  have poly_approximation : polynomial_growth_bound_matrix_dominated_growth (fun S => S) Λ := section_map_morphism_pullback.mul ((((k (Nat.cast_nonneg _)).mul (pβ _ (k (norm_nonneg _)))).mul
    (pβ _ (k (norm_nonneg _)))).mul (k (Nat.cast_nonneg _)))
  have h_orthogonal_family_z : polynomial_growth_bound_matrix_dominated_growth (fun S => S) Z := ((polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth.pow 2).mul section_map_morphism_pullback).big_o_add_one.mul (pβ _ ((k hC).mul ((polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth.pow 2).mul poly_approximation)))
  obtain ⟨C₂, c₂, hC₂, one_point_weighted_sum_probabilistic_independence_bounds⟩ := ((k zero_le_three).mul h_orthogonal_family_z.big_o_add_one).pow (Fintype.card (Fin N → Fin D.n) * Fintype.card (Fin d))
  obtain ⟨_, _, -, h_z_nonneg⟩ := h_orthogonal_family_z
  obtain ⟨C₁, c₁, hC₁, hΛ⟩ := poly_approximation
  have main : ∀ y ∈ D.X, ∀ γ, preserves_structure D.L D.y₀ γ → ∀ S, 1 + ‖y‖ ≤ S → 1 ≤ ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) y‖ ^ 2 * Λ S ∧
      (‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) y‖ ≤ S → abs_val_le_pow ((W * t_pow_r_eq (Fin N) γ.1).map (Int.castRingHom ℝ)) (Z S)) := fun y hy γ hγ S hS => by
    obtain ⟨σ, p, k, q, R, hσ, ad_scaling_real_extended, rk, integrality_conditions_main, hk, hq, hR, e1, e2, g_inverse_lipschitz⟩ := h3 y hy γ hγ
    have hS1 : 1 ≤ S := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hS
    have property_C_monotone : ∀ m u, uniformly_expressible_family D m → ‖m *ᵥ D.y₀‖ ≤ u → abs_val_le_pow (W.map (Int.castRingHom ℝ) * t_pow_r_eq (Fin N) (g₁ * m * q⁻¹)) (β u S) :=
      fun m u multiplicative_theta_operator_algebra hu => hw.mul ((ha.mul (B := m) fun i j => (hb m multiplicative_theta_operator_algebra i j).1.trans (by gcongr)).mul (B := q⁻¹)
        fun i j => (hb q integrality_conditions_main i j).2.trans (by rw [hq]; gcongr)).t_pow_r_eq
    have l1 := integer_matrix_scaling_lower_bound hd _ (fun u v e => h_surj_3 (by
      have := congrArg (· ᵥ* t_pow_r_eq (Fin N) (gl_int_to_matrix_R ℂ γ⁻¹)) e
      simp only [Matrix.map_mul, coefficient_map_commutes, vecMul_vecMul, Matrix.mul_assoc, ← constant_kronecker_product_multiplicative] at this
      rwa [show γ.1.map (Int.castRingHom ℂ) * gl_int_to_matrix_R ℂ γ⁻¹ = 1 from (gl_int_to_matrix_R_inv γ).1, C_ratio_one, Matrix.mul_one] at this)) hR
      (property_C_monotone k _ rk (by rw [hk])) e2
    obtain ⟨one_le_y_x, -, -, def_delta_weighted_term, -⟩ := hg y hy
    obtain ⟨p1, p2, two_pow_le_ack_three, -⟩ := hg _ (ad_scaling_real_extended.2 _ ho)
    have hG : 1 ≤ C * S ^ c * inner_product_of_Z_up D y := def_delta_weighted_term.trans (by gcongr)
    have h_min_spec : 0 ≤ C * S ^ c := mul_nonneg hC (pow_nonneg (zero_le_one.trans hS1) _)
    have h_norm_nonzero := (hΛ S hS1).1
    have hj := norm_nonneg (D.twisted_determinant (g * integer_cast_bound_at_level D γ) y)
    generalize ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) y‖ = j at *
    have choice_q_H_pi_bound : 1 ≤ j ^ 2 * inner_product_of_Z_up D (p *ᵥ D.y₀) * Λ S := by
      rw [g_inverse_lipschitz]
      exact (one_le_mul_of_one_le_of_one_le l1 hG).trans_eq (by simp only [Λ]; ring)
    refine ⟨choice_q_H_pi_bound.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) p2) h_norm_nonzero), fun h_mem_filter_10 i l => ?_⟩
    have m_divisible_by_three : σ ^ 2 ≤ S ^ 2 * (C * S ^ c) :=
      calc σ ^ 2 ≤ σ ^ 2 * (C * S ^ c * inner_product_of_Z_up D y) := le_mul_of_one_le_right (sq_nonneg _) hG
        _ = j ^ 2 * inner_product_of_Z_up D (p *ᵥ D.y₀) * (C * S ^ c) := by rw [g_inverse_lipschitz]; ring
        _ ≤ S ^ 2 * 1 * (C * S ^ c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hj h_mem_filter_10 2) p2 p1.le (sq_nonneg _)) h_min_spec
        _ = _ := by rw [mul_one]
    have choice_cp_log_q_bound : ‖p *ᵥ D.y₀‖ ≤ C * (S ^ 2 * Λ S) :=
      calc _ ≤ ‖p *ᵥ D.y₀‖ * (j ^ 2 * inner_product_of_Z_up D (p *ᵥ D.y₀) * Λ S) := le_mul_of_one_le_right (norm_nonneg _) choice_q_H_pi_bound
        _ = ‖p *ᵥ D.y₀‖ * inner_product_of_Z_up D (p *ᵥ D.y₀) * (j ^ 2 * Λ S) := by ring
        _ ≤ _ := mul_le_mul two_pow_le_ack_three (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj h_mem_filter_10 2) h_norm_nonzero) (mul_nonneg (sq_nonneg _) h_norm_nonzero) hC
    rw [e1, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ]
    exact mul_le_mul (by nlinarith only [sq_nonneg (σ - 1), hσ, m_divisible_by_three]) (property_C_monotone p _ ad_scaling_real_extended choice_cp_log_q_bound i l) (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) h_min_spec))
  have fin : ∀ S, 1 ≤ S → C₁ * S ^ c₁ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧ C₂ * S ^ c₂ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧
      1 ≤ C₁ * S ^ c₁ := fun S hS => by
    have a1 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (n := c₁) hS)
    have a2 := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ (n := c₂) hS)
    rw [pow_add, mul_mul_mul_comm]
    exact ⟨le_mul_of_one_le_right (by linarith) a2, le_mul_of_one_le_left (by linarith) a1, a1⟩
  refine ⟨g, C₁ * C₂, c₁ + c₂, h1, fun y hy => ⟨fun γ hγ => ?_, fun T hT s hs => ?_⟩⟩
  · have hS : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨f1, -, l_fixes_vector_c⟩ := fin _ hS
    have l1 := (main y hy γ hγ _ le_rfl).1.trans (mul_le_mul_of_nonneg_left (hΛ _ hS).2 (sq_nonneg _))
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 (l1.trans ?_)) (mul_le_mul_of_nonneg_right f1 (norm_nonneg _))
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ l_fixes_vector_c two_ne_zero) (sq_nonneg _)
  · choose! γ hγ using hs
    have hS0 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hS : 1 ≤ (1 + ‖y‖) * T := one_le_mul_of_one_le_of_one_le hS0 hT
    refine ((nat_exp_growth_bound s (fun φ => W * t_pow_r_eq (Fin N) (γ φ).1) (fun φ hφ φ' hφ' e => ?_) (le_add_of_nonneg_right (h_z_nonneg _ hS).1)
      fun φ hφ i l => ?_).trans (one_point_weighted_sum_probabilistic_independence_bounds _ hS).2).trans (fin _ hS).2.1
    · exact (hγ φ hφ).2.1.trans ((congrArg (fun (F : vec_2 D.n ℝ → ℂ) (x : D.X) => F x.1) (h2 (γ φ) (γ φ') e)).trans
        (hγ φ' hφ').2.1.symm)
    · exact ((main y hy _ (hγ φ hφ).1 _ (le_mul_of_one_le_right (by linarith) hT)).2
        ((hγ φ hφ).2.2.trans (le_mul_of_one_le_left (by linarith) hS0)) i l).trans (le_add_of_nonneg_left zero_le_one)

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
