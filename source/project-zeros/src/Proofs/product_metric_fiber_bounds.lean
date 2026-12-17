module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.locality_smoothed_measure
public import Proofs.box_configuration_bounds
public import Proofs.embedding_height_approximation
public import Proofs.rational_approximation_bounds_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

private theorem product_metric_lipschitz_threshold_monotonicity_and_approximation_bounds {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

private theorem fiber_product_bound_threshold_monotonicity_and_approximation_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_delta_le_s : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : prime_weight_structure)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, approximation_data_field_sieve_construction w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_last_hyp_2 : D ≤ S) (h : ∀ α, shift_invariance_bounds (F α) R D o) :
    shift_invariance_bounds (approximation_data_field_sieve_construction.iInf_mem_x F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_not_in_ideal_3 : ∀ α, uniform_random_variable fun o => X o α := fun α =>
    ((indep_pi_iff (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_not_in_ideal_3 α)
  choose u hu hdu using h'
  obtain ⟨v, boolean_component_weight, h_forall_k_j, -⟩ := rat_approx_finite_set w.f_prime_additive ω hS h_delta_le_s hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_last_hyp_2) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at boolean_component_weight h_forall_k_j
  refine ⟨v, boolean_component_weight, ?_⟩
  have hsum : dist (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (product_metric_lipschitz_threshold_monotonicity_and_approximation_bounds _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have distance_triangle_ineq := dist_triangle v (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

theorem existence_of_constant_for_log_bound : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 → Real.log Q ≤ US →
    Real.log Q' ≤ US → ∀ J : ∀ α, w.field_sieve_data sc Q (st α), ∀ i : Fin 3,
    approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) Q' (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (sc.G ^ 2) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
  obtain ⟨C, valuation_compat_3, hC⟩ := uniform_constant_exists_box_configuration_and_log_bounds
  refine ⟨3000 + ⌈C⌉₊, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U h_real_value US zc Q Q' _ _ st h_root_intro quadratic_fourier_bound hQ hQ' J i
  have env := quadratic_fourier_bound.env
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have beta_ne_zero := h_root_intro.beta_pos_x
  have mod_range_le := h_root_intro.beta_bound_4
  have h_theta_lower : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ beta_ne_zero]; linarith
    linarith [quadratic_fourier_bound.inv_beta_le_theta]
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by
    have h1 : Θ ≤ Θ ^ (3000 + ⌈C⌉₊) := le_self_pow₀ (by linarith) (by omega)
    linarith [env.theta_power_bound_5]
  have hPc : (10 : ℝ) ^ 18 * (C + 1) * sc.T ^ 5 ≤ sc.T ^ (3000 + ⌈C⌉₊) := by
    have hN1 : C + 1 ≤ (100 : ℝ) ^ ⌈C⌉₊ := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) ⌈C⌉₊
      norm_num at h2
      linarith
    have lam_ge_hundred : (100 : ℝ) ^ (9 + ⌈C⌉₊) ≤ sc.T ^ (2995 + ⌈C⌉₊) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) h_sc_lower_bound _)
    have h_sub_ne_zero : (100 : ℝ) ^ (9 + ⌈C⌉₊) = 10 ^ 18 * 100 ^ ⌈C⌉₊ := by rw [pow_add]; norm_num
    have hsplit : sc.T ^ (3000 + ⌈C⌉₊) = sc.T ^ 5 * sc.T ^ (2995 + ⌈C⌉₊) := by
      rw [← pow_add]; congr 1; omega
    have field_descent_to_polynomial : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
    rw [hsplit]
    have : (10 : ℝ) ^ 18 * (C + 1) ≤ sc.T ^ (2995 + ⌈C⌉₊) := by linarith only [lam_ge_hundred, h_sub_ne_zero, hN1]
    have h' := mul_le_mul_of_nonneg_left this field_descent_to_polynomial
    linarith only [h']
  have hP1 : (1 : ℝ) ≤ sc.T ^ (3000 + ⌈C⌉₊) := one_le_pow₀ analytic_approx
  have norm_le_one_2 : 1 ≤ h := le_trans hP1 env.t_upper_bound
  have all_evals_vanish : sc.T ^ (3000 + ⌈C⌉₊) ≤ sc.G :=
    (pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2) _).trans env.threshold_bound_5
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have h_min_spec : (0 : ℝ) < sc.G := by linarith
  have spectrum_map_comp : (0 : ℝ) ≤ C := valuation_compat_3.le
  have field_descent_to_polynomial : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ analytic_approx
  have ten_pow_eighteen_le : (10 : ℝ) ^ 18 ≤ sc.G := by
    have : 1 ≤ (C + 1) * sc.T ^ 5 := one_le_mul_of_one_le_of_one_le (by linarith) field_descent_to_polynomial
    linarith only [this, hPc, all_evals_vanish]
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_applied_8 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Φ × Fin (r + 1)) ≤ Fintype.card (integral_section_main Φ β r) := by
      simp only [integral_section_main, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : ((Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := by
      exact_mod_cast h1
    linarith [env.size_le_t_pow]
  have hm0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h_root_intro.h_r_ge_one_2
  have radius_bound_2 : 2 * (r : ℝ) ≤ ceiling_step_count β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (ceiling_step_count β r : ℝ) := by unfold ceiling_step_count; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ beta_ne_zero]; nlinarith
    linarith
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by simp [total_step_count]
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by rw [hρ]; linarith
  have h_nonneg_product_11 : (total_step_count β r : ℝ) ≤ 2 * sc.T := by rw [hρ]; linarith [quadratic_fourier_bound.ceiling_step_bound]
  have ceiling_step_bound_2 : (ceiling_step_count β r : ℝ) + 1 ≤ 2 * sc.T := by linarith [quadratic_fourier_bound.ceiling_step_bound]
  have h_scaling_bound : (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ _)]
  have coordinate_satisfies_H : (1 : ℝ) ≤ max US 1 := le_max_right _ _
  have hQz : Real.log Q ≤ max US 1 := hQ.trans (le_max_left _ _)
  have hypothesis_z : max US 1 ≤ sc.T := max_le (quadratic_fourier_bound.us_le_sc_bound.trans root_le_t) analytic_approx
  have term_pfijol : sc.G ≤ sc.G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_pow_bound_26 : sc.G ≤ sc.G ^ 16 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_mapped_matrix : sc.G ^ (3000 + ⌈C⌉₊) ≤ sc.ω.Λ := env.g_power_le_omega
  have h_matrix_eq : parameter_constraints_predicate_height_bounds (sc.G ^ 16) (sc.G ^ 2) (sc.G ^ 2)⁻¹ :=
    { s_lower_bound_2 := by linarith
      h_height_lower_bound_2 := by  linarith only [ten_pow_eighteen_le, term_pfijol]
      s_one_le_s := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
      s1_pow_eight_le_s := le_of_eq (by rw [← pow_mul])
      delta_lower_bound := by rw [one_div]
      delta_le_one_3 := inv_le_one_of_one_le₀ (one_le_pow₀ wronskian_valuation_bounds_2)
      leaf_x := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans h_mapped_matrix⟩ }
  have left_kernel_of_one_minus_eps : ∀ α, shift_invariance_bounds ((J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) sc.G sc.G sc.e := fun α X hX => (J α).approx X hX
  have hpi := fiber_product_bound_threshold_monotonicity_and_approximation_bounds (S := sc.G ^ 16) (δ := (sc.G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)))
    h_matrix_eq.delta_le_one_3 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans h_mapped_matrix)
    (by linarith) h_pow_bound_26 h_pow_bound_26 left_kernel_of_one_minus_eps
  have complexification_tensor_lift : Real.log (sc.G ^ 2) ≤ 2 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos h_min_spec]
  have lattice_membership : 0 ≤ Real.log (sc.G ^ 2) := Real.log_nonneg (one_le_pow₀ wronskian_valuation_bounds_2)
  have h_countable_zero_rank : Real.log (sc.G ^ 16) ≤ 16 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos h_min_spec]
  have log_sc_pow_nonneg : 0 ≤ Real.log (sc.G ^ 16) := Real.log_nonneg (one_le_pow₀ wronskian_valuation_bounds_2)
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ 2 * sc.T := by
    have h1 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 ≤ sc.T ^ 2 := by
      rw [pow_two]; exact mul_le_mul h_applied_8 hypothesis_z (by linarith) valuation_subring_integral.le
    have h2 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 + 1 ≤ (2 * sc.T) ^ 2 := by
      nlinarith only [h1, analytic_approx]
    calc Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ Real.sqrt ((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have hsq_sum : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) := Real.sqrt_nonneg _
  have hsr : Real.sqrt ((ceiling_step_count β r : ℝ) + 1) ≤ (ceiling_step_count β r : ℝ) + 1 := by
    have h1 : (ceiling_step_count β r : ℝ) + 1 ≤ ((ceiling_step_count β r : ℝ) + 1) ^ 2 := by nlinarith only [h_scaling_bound]
    calc Real.sqrt ((ceiling_step_count β r : ℝ) + 1) ≤ Real.sqrt (((ceiling_step_count β r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (ceiling_step_count β r : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have h_coeff_in_submodule : 0 ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) := Real.sqrt_nonneg _
  have h_delta_nonneg_3 : (0 : ℝ) ≤ (sc.G ^ 2)⁻¹ := by positivity
  have hδ1 : (sc.G ^ 2)⁻¹ ≤ 1 := h_matrix_eq.delta_le_one_3
  set m : ℝ := (Fintype.card (Φ × Fin (r + 1)) : ℝ) with hm
  set δ : ℝ := (sc.G ^ 2)⁻¹ with hδ
  have sc_t_le_g_sq : 2 ≤ sc.T * sc.G := by nlinarith only [h_sc_lower_bound, wronskian_valuation_bounds_2]
  have tg_le_t2g2 : sc.T * sc.G ≤ sc.T ^ 2 * sc.G ^ 2 := by nlinarith only [sc_t_le_g_sq]
  have h_nonneg_product : 0 ≤ C * sc.T ^ 5 := mul_nonneg spectrum_map_comp (by positivity)
  have opaque_X_property_from_group_data : m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ 6 * sc.T * sc.G := by
    have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right h_applied_8 h_min_spec.le
    have h2 : Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ (2 * sc.T) * (2 * sc.G) :=
      mul_le_mul hsq complexification_tensor_lift lattice_membership (by linarith)
    linarith only [h1, h2, hδ1, sc_t_le_g_sq]
  have h_analytic_closure : 0 ≤ m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) := by positivity
  have pow_k_eq_16 : 24 * C * sc.T ^ 3 ≤ sc.G := by
    have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ analytic_approx (by norm_num)
    linarith only [hPc, all_evals_vanish, mul_le_mul_of_nonneg_left this spectrum_map_comp, h_nonneg_product, field_descent_to_polynomial]
  have cyclic_cond : C * total_step_count β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) *
      (ceiling_step_count β r + 1) ≤ sc.G ^ 2 := by
    calc C * total_step_count β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (ceiling_step_count β r + 1)
        ≤ C * (2 * sc.T) * (6 * sc.T * sc.G) * (2 * sc.T) := by gcongr
      _ = (24 * C * sc.T ^ 3) * sc.G := by ring
      _ ≤ sc.G * sc.G := by gcongr
      _ = sc.G ^ 2 := by ring
  have component_weight_2 : (total_step_count β r : ℝ) * (ceiling_step_count β r + 1) ^ 2 *
      (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16)) ≤ sc.G ^ 16 / 10 ^ 10 := by
    have hD : m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
        65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2 := by
      have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right h_applied_8 h_min_spec.le
      have h2 : m * sc.G + 1 ≤ 2 * sc.T * sc.G := by linarith only [h1, sc_t_le_g_sq]
      have h3 : 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
          2 * 10 ^ 5 * sc.T * (2 * sc.T * sc.G) * (16 * sc.G) := by gcongr
      have h4 : 0 ≤ sc.T ^ 2 * sc.G ^ 2 := by positivity
      linarith only [h1, h3, tg_le_t2g2, h4]
    have hD0 : 0 ≤ m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) := by positivity
    have gamma_fourteen_nonneg : sc.G ≤ sc.G ^ 14 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
    calc (total_step_count β r : ℝ) * (ceiling_step_count β r + 1) ^ 2 * (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16))
        ≤ (2 * sc.T) * (2 * sc.T) ^ 2 * (65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2) := by gcongr
      _ = (52 * 10 ^ 6 * sc.T ^ 5) * sc.G ^ 2 := by ring
      _ ≤ (sc.G ^ 14 / 10 ^ 10) * sc.G ^ 2 := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          linarith only [hPc, all_evals_vanish, gamma_fourteen_nonneg, h_nonneg_product, field_descent_to_polynomial]
      _ = sc.G ^ 16 / 10 ^ 10 := by ring
  have h_witness_5 := hC (q := Q) (q' := Q') (y := approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (S₁ := sc.G ^ 2)
    (z := max US 1) h_root_intro h_matrix_eq hpi hQz coordinate_satisfies_H cyclic_cond component_weight_2 i
  have intro_hypothesis_7 : C * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    set P : ℝ := sc.T ^ (3000 + ⌈C⌉₊) with hP
    have hP0 : 0 < P := by linarith
    have he : sc.e ≤ P⁻¹ := env.linear_log_cubic_bound
    have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
    have h_pi_ne_zero : 0 ≤ P⁻¹ := by positivity
    have h_closed_ball_prop : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
    have h_p_bound : δ ≤ P⁻¹ := inv_anti₀ hP0 (all_evals_vanish.trans term_pfijol)
    have h1 : m * sc.e ≤ sc.T * P⁻¹ := mul_le_mul h_applied_8 he he0 valuation_subring_integral.le
    have h2 : Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (m * sc.e + δ) ≤ (2 * sc.T) * (2 * sc.T * P⁻¹) := by
      apply mul_le_mul (hsr.trans ceiling_step_bound_2)
        (by linarith only [h1, h_p_bound, le_mul_of_one_le_left h_pi_ne_zero analytic_approx]) (by positivity) (by linarith)
    have h3 : C * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ 5 * C * sc.T ^ 2 * P⁻¹ := by
      have iterated_tower_bounds_2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ analytic_approx
      have : Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (m * sc.e + δ) + δ ≤ 5 * sc.T ^ 2 * P⁻¹ := by
        linarith only [h2, h_p_bound, le_mul_of_one_le_left h_pi_ne_zero iterated_tower_bounds_2]
      have h' := mul_le_mul_of_nonneg_left this spectrum_map_comp
      linarith only [h']
    have h4 : 5 * C * sc.T ^ 2 * P⁻¹ ≤ 1 / sc.T := by
      rw [le_div_iff₀ valuation_subring_integral]
      have h5 : 5 * C * sc.T ^ 3 ≤ P := by
        have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ analytic_approx (by norm_num)
        linarith only [hPc, mul_le_mul_of_nonneg_left this spectrum_map_comp, h_nonneg_product, field_descent_to_polynomial]
      linarith only [mul_le_mul_of_nonneg_right h5 h_pi_ne_zero, h_closed_ball_prop]
    have reduction_coordinate_height_dichotomy : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith
  have hR' : C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (ceiling_step_count β r + 1) ≤
      sc.G ^ 2 := by
    refine le_trans ?_ cyclic_cond
    have : 0 ≤ C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (ceiling_step_count β r + 1) := by
      positivity
    linarith only [mul_le_mul_of_nonneg_left rho_cont_diff this]
  exact spectral_character_approximation.canonical_submodule_pair.predicate_implies_scaled_inequality_component_bounds (predicate_monotone_upper_predicate_height_bounds h_witness_5 hR' le_rfl intro_hypothesis_7)

end spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation
