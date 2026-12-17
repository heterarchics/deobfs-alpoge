import Proofs.ideal_generator_bound
import Proofs.cubic_bound_height

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial bounded_height_framework.D height_bound_monomial_system bounded_height_framework.D.auxiliary_solution_data

variable {F : Type} [Field F] [NumberField F]

theorem real_height_bound_u1 {μ h X Z M U₂ U₁ : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h) (h_aeval_zero_2 : μ * Real.exp h ≤ 2 * X)
    (h_det_unit : X ≤ 3 * μ * Real.exp h) (morphism_evaluation_at_points : Z ≤ 2 * X) (hM : M ≤ 9 * μ ^ 2) (hU₂ : U₂ ≤ μ * X) (h_z_nonneg : 0 ≤ Z)
    (hU₁ : U₁ * X ≤ M + U₂ * Z) : U₁ ≤ (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h := by
  have h_approx_main : 1 ≤ Real.exp h := Real.one_le_exp hh
  have hX : 0 < X := by nlinarith [Real.exp_pos h]
  have a1 : 9 * μ ^ 2 ≤ 18 * μ * X := by nlinarith
  have a2 : U₂ * Z ≤ μ * X * (2 * X) := mul_le_mul hU₂ morphism_evaluation_at_points h_z_nonneg (by nlinarith)
  have h2 : U₁ * X ≤ (18 * μ + 2 * μ * X) * X := by nlinarith
  have h3 := le_of_mul_le_mul_right h2 hX
  have exponential_size_bound : 2 * μ * X ≤ 2 * μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left h_det_unit (by linarith)
  have product_le_exponential : 18 * μ ≤ 18 * μ ^ 2 * Real.exp h := by nlinarith
  nlinarith

theorem number_field_height_bounds_algebraic_number_theory_minkowski (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) {μ h E : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h)
    (hE : 1 ≤ E) (h3μ : 3 * μ ≤ Real.exp (2 * E)) (x z m₀ u₁ sum_problem_instance_parameters : 𝓞 F) (hz : (z : F) = t * x)
    (hxw : ∀ w : InfinitePlace F, μ * Real.exp h ≤ 2 * w (x : F) ∧ w (x : F) ≤ 3 * μ * Real.exp h)
    (h_mu_bound_2 : ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * μ ^ 2 ∧ w (sum_problem_instance_parameters : F) ≤ μ * w (x : F))
    (hrel : m₀ = u₁ * x + sum_problem_instance_parameters * z) :
    log_house x ≤ h + 2 * E ∧ log_house z ≤ h + 2 * E + 1 ∧ log_house m₀ ≤ 4 * E ∧ log_house u₁ ≤ h + 4 * E + 2 ∧ log_house sum_problem_instance_parameters ≤ h + 4 * E := by
  have h_exp_pos_2 := Real.exp_pos h
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h_approx_bound_6 := exp_two_lower_bound
  have weight_decomp_proximity : (3 * μ) * (3 * μ) ≤ Real.exp (4 * E) := by
    have := mul_le_mul h3μ h3μ (by positivity) (Real.exp_pos _).le
    rwa [← Real.exp_add, show 2 * E + 2 * E = 4 * E by ring] at this
  have hzt : ∀ w : InfinitePlace F, w (z : F) ≤ 2 * w (x : F) := by
    intro w
    rw [hz, map_mul]
    exact mul_le_mul_of_nonneg_right (ht w) (apply_nonneg w _)
  have hxW : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * E) := by
    intro w
    rw [Real.exp_add]
    have h1 := (hxw w).2
    have h2 := mul_le_mul_of_nonneg_right h3μ h_exp_pos_2.le
    linarith
  refine ⟨bounded_height_framework.F.adelic_bound_from_places x _ (by linarith) hxW, bounded_height_framework.F.adelic_bound_from_places z _ (by linarith) fun w => ?_,
    bounded_height_framework.F.adelic_bound_from_places m₀ _ (by linarith) fun w => ?_, bounded_height_framework.F.adelic_bound_from_places u₁ _ (by linarith) fun w => ?_,
    bounded_height_framework.F.adelic_bound_from_places sum_problem_instance_parameters _ (by linarith) fun w => ?_⟩
  · rw [Real.exp_add (h + 2 * E)]
    have h1 := hzt w
    have h2 := hxW w
    have h3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos (h + 2 * E)).le
    linarith
  · have := (h_mu_bound_2 w).1
    nlinarith
  · have e : (u₁ : F) * x = m₀ - sum_problem_instance_parameters * z := by rw [hrel]; push_cast; ring
    have h1 : w (u₁ : F) * w (x : F) ≤ w (m₀ :      F) + w (sum_problem_instance_parameters : F) * w (z : F) := by
      rw [← map_mul, e]
      refine (AbsoluteValue.sub_le_add _ _ _).trans ?_
      rw [map_mul]
      exact le_rfl
    have h4 := real_height_bound_u1 hμ hh (hxw                   w).1 (hxw w).2 (hzt w) (h_mu_bound_2 w).1 (h_mu_bound_2 w).2 (apply_nonneg w _) h1
    have h5 : (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h ≤ Real.exp 2 * Real.exp (4 * E) * Real.exp h := by
      have := mul_le_mul (by linarith : (8 / 3      : ℝ) ≤ Real.exp 2) weight_decomp_proximity (by positivity) (Real.exp_pos 2).le
      exact mul_le_mul_of_nonneg_right this h_exp_pos_2.le
    have e2 : Real.exp (h + 4 * E + 2) = Real.exp   2 * Real.exp (4 * E) * Real.exp h := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [e2]
    linarith
  · rw [Real.exp_add]
    have h1 := (h_mu_bound_2 w).2
    have h2 := (hxw w).2
    have h3 : μ * w (x : F) ≤ μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_right weight_decomp_proximity h_exp_pos_2.le
    nlinarith

theorem coeff_height_bound_x3x0_x4x2 (m₀ : 𝓞 F) (m : Fin 5 →₀ ℕ) :
    log_house ((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) (𝓞 F)).coeff m) ≤ log_house m₀ + 2 := by
  have h_one_mem : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h_idempotent_eq : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
      𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul']
    split_ifs
    · rw [MvPolynomial.coeff_X]
      split_ifs
      · simpa using h_one_mem.le
      · simp [NumberField.house]
    · simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
      house ((m₀ : 𝓞 F) : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact le_rfl
    · simp [NumberField.house]
  have h_house_bound_m := house_le_exp_log m₀
  have h_last_bound : 0 ≤ log_house m₀ := Real.log_nonneg (le_max_left _ _)
  have h_approx_bound_6 := exp_two_lower_bound
  have e0 : 1 ≤ Real.exp (log_house m₀) := Real.one_le_exp h_last_bound
  have bounded_rational_projection_from_linear_map : 6 * Real.exp (log_house m₀) ≤ Real.exp 2 * Real.exp (log_house m₀) :=
    mul_le_mul_of_nonneg_right h_approx_bound_6 (Real.exp_pos _).le
  have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
      MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤ Real.exp (log_house m₀ + 2) := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
    push_cast
    calc _ ≤ house _ + house _ + house _ := by
          refine (house_sub_triangle _ _).trans ?_
          gcongr
          exact house_sub_triangle _ _
      _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, h_idempotent_eq 3 0, h_idempotent_eq 4 2]
      _ ≤ Real.exp 2 * Real.exp (log_house m₀) := by linarith
      _ = Real.exp (log_house m₀ + 2) := by rw [← Real.exp_add, add_comm]
  exact mahler_measure_log_bound _ (by linarith) hb

theorem iterated_coeff_height_bound {a N : ℕ} {Λ : ℝ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_degree_structure a N G) (hΛ : 0 ≤ Λ)
    (hs : ∀ i m, log_house ((G.coeff i).coeff m) ≤ Λ) (m : Fin 5 →₀ ℕ) : log_house ((extend_index_to_fin7 G).coeff m) ≤ N + Λ := by
  have hc : ∀ i m, house (((G.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (house_le_exp_log _).trans (Real.exp_le_exp.2 (hs i m))
  have hb := house_bound_of_transformed_poly_coeff hG (Real.exp_pos Λ).le hc m
  have hb' : house (((extend_index_to_fin7 G).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
    refine hb.trans ?_
    rw [Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (N : ℝ)]
  exact mahler_measure_log_bound _ (by positivity) hb'

theorem house_height_inequality {a N : ℕ} {Λ B : ℝ} (y : 𝓞 F) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hy : house (y : F) ≤ N * ((a * N + 1) * Real.exp Λ * Real.exp B ^ a)) :
    log_house y ≤ N + a * N + Λ + a * B := by
  have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * B) := by
    refine hy.trans ?_
    have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
    have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
    have eval_rename_sum_inr_eq_aeval_map : Real.exp B ^ a = Real.exp (a * B) := (Real.exp_nat_mul _ _).symm
    rw [eval_rename_sum_inr_eq_aeval_map]
    calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * B))
        ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * B)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  exact mahler_measure_log_bound _ (by positivity) hb

end bounded_height_framework.algebraic_number_theory_minkowski
