module

public import Proofs.lattice_approx_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.lattice_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem main_approximation_bound_lattice_approximation_bounds (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, c₁ + 200 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        dist ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
            kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
          ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
            (sc.T ^ (c₁ + 3))⁻¹ ∧
        norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ≤ sc.T ∧
        norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) ∧
        dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y (shifted_pair B' Z)))
          (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
            1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      0 ≤ (Fintype.card σ : ℝ) * Θ ^ 2 ∧ 0 ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ sc.T ∧
      (∀ {Γ : Type} (f : Box N → Γ), norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (Z o)) ≤ sc.T) ∧
      (∀ {Γ : Type} (f : Box Q → Γ), norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (B' o)) ≤ sc.T) ∧
      3 * sc.T ^ 2 * (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ ∧
      2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹))) ≤ sc.G ∧
      (200 : ℝ) ≤ c ∧ (100 : ℝ) ≤ sc.T ∧ 0 < (sc.T ^ (c₁ + 3))⁻¹ ∧ (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := by
  obtain ⟨mv_poly_add_coeff, hca⟩ := main_approximation_existence_multidimensional_sieve hS (c₁ + 3)
  obtain ⟨tuple_x, hcb⟩ := threshold_bound_existence.existence_of_threshold_bound_threshold_bound_existence hS (c₁ + 3)
  refine ⟨mv_poly_add_coeff + tuple_x + c₁ + 200, by omega, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi Θ h_m_le_theta h_qp_pair J σ' hσ1 h_lo_bound_2
    R hR B' Z h_omega_bound_2
  have h_bound_67 : mv_poly_add_coeff ≤ c := by omega
  have h_coeff_bound_10 : tuple_x ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_lo_le_one : (1 : ℝ) ≤ lo := h_sigma_fst.trans h_lo_bound_2
  set ε : ℝ := (sc.T ^ (c₁ + 3))⁻¹ with set_eps
  have hε0 : 0 < ε := by positivity
  have epsilon_minus_one_mem : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hB : uniform_random_variable B' := uniform_random_variable.comp h_omega_bound_2 (matrix_word_data.prod_fst_is_valid (Γ := Box Q) (Φ := Box N))
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.comp h_omega_bound_2 (matrix_word_data.prod_snd_is_valid (Φ := Box Q) (Γ := Box N))
  obtain ⟨hsq, -, -, h_log_eq⟩ := security_energy_estimates.cardinality_and_log_bounds hc1 hC hst h_lo_le_one hhi
  have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T := by
    have h1 := hC.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have log_bound_26 : ∀ α, Real.log (N α) ≤ sc.T / 100 := fun α => by
    have valuation_bound_submodule_2 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h_weight_bound_12 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h1 := hC.q_lower_bound α
    exact (Real.log_le_log valuation_bound_submodule_2 ((le_mul_of_one_le_right valuation_bound_submodule_2.le h_weight_bound_12).trans h1)).trans (hC.log_q_bound_4 α)
  have h_rank_function : ∀ {Γ : Type} (f : Box N → Γ), norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (Z o)) ≤ sc.T := fun f =>
    linear_form_height_bounds.concentration_bound_log_card w one_point_weighted_sum_probabilistic_independence_bounds f valuation_subring_integral.le (box_card_log_bound valuation_subring_integral.le h_le_submodule log_bound_26)
  have affine_theta_formula : ∀ {Γ : Type} (f : Box Q → Γ), norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (B' o)) ≤ sc.T := fun f =>
    linear_form_height_bounds.concentration_bound_log_card w hB f valuation_subring_integral.le (box_card_log_bound valuation_subring_integral.le h_le_submodule hC.log_q_bound_4)
  have hF : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ sc.T := affine_theta_formula (fun x => x)
  have omega1_relation : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_sqrt_nonneg_10 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have h_norm_sq_bound_9 : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt omega1_relation
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_cast_nonneg_4 : 0 ≤ Θ := hm0.trans h_m_le_theta
  have p_j_eq_two_false : Fintype.card σ = 0 ∨ (1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 2 ∧ (1 : ℝ) ≤ Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · exact Or.inl h0
    · right
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have h1 := h_log_eq α
      have h2 := h_qp_pair α
      have h3 := hC.log_q_bound_4 α
      have linear_le_tower := Real.log_two_gt_d9
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      have h5 : (m : ℝ) * 0.6931471803 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left linear_le_tower.le hm0
      refine ⟨by linarith, by linarith, by exact_mod_cast hpos⟩
  have hA : √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 := by
    rcases p_j_eq_two_false with h0 | ⟨h_defect_lower_bound, -, hM1⟩
    · simp [h0]
    · have h_s1_ne_zero : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 hM1
      have hs1 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (le_mul_of_one_le_right h_sqrt_nonneg_10 h_s1_ne_zero).trans (Real.mul_self_sqrt omega1_relation).le
      have mf_height_exponent_bound : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right h_cast_nonneg_4 h_defect_lower_bound).trans (pow_two Θ).symm.le
      exact ⟨mul_le_mul hs1 mf_height_exponent_bound h_cast_nonneg_4 omega1_relation, mul_le_mul_of_nonneg_left mf_height_exponent_bound h_sqrt_nonneg_10⟩
  have hcell : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ≤ sc.T ∧
      norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) := by
    intro u hu
    rcases p_j_eq_two_false with h0 | ⟨h_defect_lower_bound, h_applied_8, hM1⟩
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [linear_form_height_bounds.empty_sigma_yields_zero e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u Z]
      simp [norm_from_origin, h0]
      linarith
    · have h2 := (hca c h_bound_67 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC J u hu).2.1 Z one_point_weighted_sum_probabilistic_independence_bounds
      have h3 := (abs_le.mp h2).2
      have m_le_threshold : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_m_le_theta omega1_relation
      have hn2 : norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ^ 2 ≤
          (Fintype.card σ : ℝ) * m + 1 := by linarith
      refine ⟨(pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) valuation_subring_integral.le two_ne_zero).1 ?_,
        (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 ?_⟩
      · have h_card_bound_13 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 2) := mul_le_mul h_le_submodule h_applied_8 hm0 valuation_subring_integral.le
        have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT valuation_subring_integral.le).trans (pow_two sc.T).symm.le
        linarith
      · have e1 : (2 * (√(Fintype.card σ : ℝ) * Θ)) ^ 2 = 4 * ((Fintype.card σ : ℝ) * Θ ^ 2) := by
          rw [mul_pow, mul_pow, h_norm_sq_bound_9]; ring
        rw [e1]
        have mf_height_exponent_bound : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right h_cast_nonneg_4 h_defect_lower_bound).trans (pow_two Θ).symm.le
        have e2 : (Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 := mul_le_mul_of_nonneg_left mf_height_exponent_bound omega1_relation
        have eval_rename_sum_inr_eq_aeval_map : (1 : ℝ) ≤ Fintype.card σ * Θ ^ 2 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ h_defect_lower_bound)
        linarith
  have h_epsilon_bound : 3 * sc.T ^ 2 * ε ≤ (sc.T ^ c₁)⁻¹ := by
    have h_continuous_3 : 0 < sc.T ^ c₁ := by positivity
    calc 3 * sc.T ^ 2 * ε = (3 / sc.T) * (sc.T ^ c₁)⁻¹ := by
          rw [set_eps]; field_simp; ring
      _ ≤ 1 * (sc.T ^ c₁)⁻¹ := by
          gcongr
          rw [div_le_one valuation_subring_integral]; linarith
      _ = (sc.T ^ c₁)⁻¹ := one_mul _
  have rho_lower_bound : 2 * (20 * sc.T * (1 + Real.log (sc.T / ε))) ≤ sc.G := by
    have e1 : sc.T / ε = sc.T ^ (c₁ + 4) := by rw [set_eps, div_inv_eq_mul]; ring
    have e2 : Real.log (sc.T / ε) ≤ (c₁ + 4) * sc.T := by
      rw [e1, Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos valuation_subring_integral
      have h0 : (0 : ℝ) ≤ c₁ + 4 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have eval_rename_sum_inr_eq_aeval_map : ((c₁ : ℝ) + 5) ≤ sc.T ^ (c₁ + 5) := by
      have h1 : ((c₁ + 5 : ℕ) : ℝ) < 2 ^ (c₁ + 5) := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ (c₁ + 5) ≤ sc.T ^ (c₁ + 5) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      push_cast at h1
      linarith
    have bounded_rational_projection_from_linear_map : sc.T ^ (c₁ + 9) = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have bounded_height_and_index_main_implication : sc.T ^ (c₁ + 9) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have hβ : sc.T ^ c ≤ g.β := quadratic_fourier_bound.2.2.2.1
    have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hβ
    have nonzero_weight_existence_main_implication_chains_2 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta) _
    have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT valuation_subring_integral.le).trans (pow_two sc.T).symm.le
    have h_bound_86 : (40 : ℝ) ≤ sc.T ^ 2 := by linarith
    have iterated_tower_bounds_2 : 0 ≤ sc.T ^ 2 := by positivity
    have h_weight : 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ (c₁ + 9) := by
      have h1 : 40 * ((c₁ : ℝ) + 5) ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) := mul_le_mul h_bound_86 eval_rename_sum_inr_eq_aeval_map (by positivity) iterated_tower_bounds_2
      rw [bounded_rational_projection_from_linear_map]
      calc 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) * sc.T ^ 2 :=
            mul_le_mul_of_nonneg_right h1 iterated_tower_bounds_2
        _ = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have opaque_ten_hypothesis_implication_chain : 40 * sc.T * (1 + Real.log (sc.T / ε)) ≤ 40 * sc.T * (1 + (c₁ + 4) * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by linarith
    have bilinear_vanishing_main_implication : 40 * sc.T * (1 + (c₁ + 4) * sc.T) ≤ 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 := by linarith
    linarith
  refine ⟨fun u hu => ?_, hA.1, hA.2, mul_nonneg omega1_relation (sq_nonneg Θ), mul_nonneg h_sqrt_nonneg_10 (sq_nonneg Θ), hF, h_rank_function, affine_theta_formula,
    h_epsilon_bound, rho_lower_bound, by exact_mod_cast (show 200 ≤ c by omega), hT, hε0, epsilon_minus_one_mem⟩
  have hd := (hca c h_bound_67 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC J u hu).1 B' Z h_omega_bound_2
  refine ⟨hd, (hcell u hu).1, (hcell u hu).2, ?_⟩
  have h_sigma_exists : (0 : ℝ) < σ' := by linarith
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ h_sigma_exists]; linarith
  have hIn := hcb c h_coeff_bound_10 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC J u hu _ hρ
  have h1 := dist_scaled_y_to_round _ hσ1 hIn (shifted_pair B' Z) h_omega_bound_2
  have h2 : dist (σ' • (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y (shifted_pair B' Z))
      (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ σ' * ε := by
    rw [pairwise_distinct_projections.Y_of_combined_boxes_decomposition, ← normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left hd σ'.2
  rw [dist_comm] at h1
  linarith [dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y (shifted_pair B' Z)))
    (σ' • (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y (shifted_pair B' Z))
    (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')]

end spectral_character_approximation.global_zeta_properties.lattice_approximation_bounds
