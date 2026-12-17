module

public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.torsion_free_injectivity
public import Proofs.cone_weight_approximation
public import Proofs.sieve_approximation_error_2
public import Proofs.sieve_parameters_existence
public import Proofs.scalar_mult_equivariance
public import Proofs.sieve_approximation_bounds_10
public import Proofs.approximation_construction_bounds
public import Proofs.sieve_approximation_bounds_5
public import Proofs.free_lattice_independence
public import Proofs.predicate_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence.approximation_error_basic_properties
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem approximate_triangle_inequality_approximation_error_basic_properties {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {P : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {x y y' : (product_finite_type → σ → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ d : ℝ} (hxy : approx_pair_shift_probabilistic_independence_bounds_2 δ x y)
    (hd : ∀ E, uniform_random_variable E → dist (y E) (y' E) ≤ d) : approx_pair_shift_probabilistic_independence_bounds_2 (δ + 2 * d) x y' := by
  intro E E' hE
  have hy := hd E' hE.snd
  have h1 := hxy E E' hE
  have a1 : dist (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E') ≤ d := by
    have := op_lipschitz (x (fun ω => E ω + E' ω)) (y' E') (x (fun ω => E ω + E' ω)) (y E')
    rw [dist_self, zero_add] at this
    exact this.trans (by rw [dist_comm]; exact hy)
  have a3 : dist (x E ⊞₂ y E') (x E ⊞₂ y' E') ≤ d := by
    have := op_lipschitz (x E) (y E') (x E) (y' E')
    rw [dist_self, zero_add] at this
    exact this.trans hy
  linarith [dist_triangle4 (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E')
    (x E ⊞₂ y E') (x E ⊞₂ y' E')]

theorem mono_in_e {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : normalization_structure.approximation_condition_sieve_approximation sc τ' y yp e) (he : e ≤ e') : normalization_structure.approximation_condition_sieve_approximation sc τ' y yp e' :=
  fun X hX => additive_combinatorics_sieve.prime_weight_structure.weight_exception_sum_bound.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem le_action_smul_weakening {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ (approximation_data_field_sieve_construction.smul 1 y) δ) : Le act ξ y δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have e : (approximation_data_field_sieve_construction.smul 1 y).Y X = y.Y X := one_smul _ _
  have := h.2 A X h_mul_le_16
  rwa [e] at this

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence.approximation_error_basic_properties

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.sieve_equidistribution.approximation_bounds

theorem main_lebesgue_measure_bound : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q Q₂ : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero Q₂],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 → parameter_structure_modular_frame_parameters β r sc h_real_value US integral_fixed_point_structure Q →
    h * sc.T ^ 2 * Q₂ ≤ Q → zc ≤ Real.log Q₂ → h_real_value ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    ∀ (h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure (matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q₂ ((compute_scaled_config (β := β) h η k₀ x).iterative_join h η)) (α : Φ × Fin (r + 1)),
      Le zmod_shift_add (block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α) (approximation_data_field_sieve_construction.iInf_mem_x fun b : Unit × Fin (ceiling_step_count β r + 1) => (J₂ (α, b.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
        (C * zmod_equidistribution_main.sieve_decay_power sc 6 + C * η * Real.sqrt (r * Θ * (ceiling_step_count β r + 1))) := by
  obtain ⟨cS, hS⟩ := spectral_character_approximation.main_sieve_estimate.sieve_parameter_existence.ite_equiv
  obtain ⟨cF, hF⟩ := main_existence_with_approximation_main_approximation_existence
  obtain ⟨scalar_multiple_of_set_sequence, h_degree_le_n⟩ := approximation_vector_distance_bound.approximation_error_bound_approximation_vector_distance_bound
  obtain ⟨tower_height_base, hB⟩ := main_construction_error_bound
  refine ⟨max 1000 (max cS (max cF (max scalar_multiple_of_set_sequence tower_height_base))), 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q Q₂ _ _ _ hN hR hSd hQ₂ h_coord_prop h_fixed_pt h_log_upper_bound hY h_approx_field J₂ α
  have hRS := hR.mono ((le_max_left cS _).trans (le_max_right 1000 _))
  have h_intro_55 := hR.mono (((le_max_left cF _).trans (le_max_right cS _)).trans (le_max_right 1000 _))
  have hRT := hR.mono ((((le_max_left scalar_multiple_of_set_sequence tower_height_base).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  have h_subalgebra_le := hR.mono ((((le_max_right scalar_multiple_of_set_sequence tower_height_base).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  obtain ⟨h_xi_in_s, h_xi_in_r⟩ := hB hN h_subalgebra_le hSd h_approx_field α
  obtain ⟨-, -, -, -, h_case, h_tail_sum_le_3, -, h_e_sq_le_iterate⟩ := hS hN hRS.env hRS.ceiling_step_bound hRS.inv_beta_le_theta
  obtain ⟨bounded_section_degree, -, -, log_two_half, -⟩ := hSd
  have eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  obtain ⟨intertwining_data_trivial, h_b_eq_2, h_approx_bound, -, -, -⟩ := chain_of_inequalities_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting
  have w_pos_seven : zmod_equidistribution_main.sieve_decay_power sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have h_approx_bound_15 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg valuation_subring_integral.le _
  have root_le_t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have rpow_sum_eq : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / 200 := le_trans (le_mul_of_one_le_left h_e_sq_le_iterate root_le_t) intertwining_data_trivial
  have h_inv_sc_le_tail_sum : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_q2_pos : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (NeZero.pos Q₂)
  have hr1 : (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ceiling_step_count β r)]
  have h_q_le_fixed : (Q : ℝ) ≤ integral_fixed_point_structure := by
    refine le_trans ?_ bounded_section_degree
    have h4 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r := one_le_pow₀ (by norm_num)
    have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have h1 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this t_plus_s1_ne zero_le_one (by linarith)
      linarith
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h1 h_log_height_nonneg_2.le
  have log_integral_nonneg : 0 ≤ Real.log integral_fixed_point_structure := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne integral_fixed_point_structure))
  have h_log_eq : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log h_log_height_nonneg_2 h_q_le_fixed
    linarith
  have h_log_split : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_upper_bound.trans hR.us_le_sc_bound
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left analytic_approx valuation_subring_integral.le
      _ = sc.T ^ 2 := (sq _).symm
  have h_scaled_ineq_2 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left h_indep_family_2 (mul_nonneg (by norm_num) hy)) hY
    · have h0 : 10 * sc.Y ^ sc.n * sc.T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) valuation_subring_integral.le
      exact h0.trans (mul_pos sc.tau_positive_2 h_q2_pos).le
  have hnm : (Fintype.card (Unit × Fin (ceiling_step_count β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
    have := h_case
    have hi : (0 : ℝ) ≤ (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have radius_bound_2 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [radius_bound_2] at this
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨hyS, hyR⟩ := main_construction_bounds_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting Q₂ 1 (by rw [NNReal.coe_one]; exact root_le_t)
    (a' := fun b : Unit × Fin (ceiling_step_count β r + 1) => (compute_scaled_config (β := β) h η k₀ (α, b.2)).iterative_join h η)
    (fun b => (J₂ (α, b.2)).iterative_join) (fun b => (J₂ (α, b.2)).le_one) (fun b => J₂ (α, b.2)) hnm h_scaled_ineq_2
    (fun _ => h_log_split)
  have hε : 11 * zmod_equidistribution_main.sieve_decay_power sc 6 ≤ 1 / 10 := by linarith
  have h_o_nonneg : 0 ≤ 4 * zmod_equidistribution_main.sieve_decay_power sc 5 := by linarith
  have h_eq_image : 4 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 := by linarith
  have h_valuation_base_change := matrix_word_data.predicate_monotone_upper_predicate_height_bounds hyR le_rfl le_rfl (show 1 / sc.T ≤ 4 * zmod_equidistribution_main.sieve_decay_power sc 5 by linarith)
  have symplectic_well_defined := approximation_error_basic_properties.mono_in_e hyS (show zmod_equidistribution_main.sieve_decay_power sc 6 ≤ 11 * zmod_equidistribution_main.sieve_decay_power sc 6 by linarith)
  have hτ : 0 < sc.τ / sc.T := div_pos sc.tau_positive_2 valuation_subring_integral
  have h_tendsto_5 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.tau_positive_2.le analytic_approx
  have hq : ∀ _ : Unit × Fin (ceiling_step_count β r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q₂ := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ valuation_subring_integral]
    exact h_scaled_ineq_2
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) hR.env.t_upper_bound
  have hQ' : ∀ _ : Unit × Fin (ceiling_step_count β r + 1), (Q₂ : ℝ) ≤ sc.τ / sc.T * Q := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ valuation_subring_integral]
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
    have h_tau_2 : h⁻¹ * Q ≤ sc.τ * Q := mul_le_mul_of_nonneg_right hR.env.h_inv_le_tau h_log_height_nonneg_2.le
    have h2 : sc.T ^ 2 * Q₂ ≤ h⁻¹ * Q := by
      rw [le_inv_mul_iff₀ height_bound_with_discriminant_height_and_lattice_definitions]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h_indep_family_2 h_q2_pos.le
    linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (le_max_left 1000 _)) hR.env.g_power_le_omega
  have h_in_subalgebra : ∀ P : Nat.Primes, Eqv fun E : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n) =>
      scaled_vandermonde_construction h η β r k₀ w sc.n (α.2 : ℕ) P E := fun P =>
    scalar_mult_equiv_constructions.equiv_image_product_bound_instance (w := w) P sc.n three_point_finset (fun v => some (three_point_finset v)) (scaled_product_as_nonneg_real h β r)
      (fun _ => (total_step_count β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ b => matrix_to_function_main_approximation_existence h η β r k₀ (α.2 : ℕ) (b.2 : ℕ))
      (fun _ b => (h_approx_field (α, b.2)).iterative_join) _ (0, 1)
  have h_y_witness := fun P : Nat.Primes => scalar_mult_equiv_constructions.equiv_scaled_construction_instance (w := w) P sc.n
    (fun b : Unit × Fin (ceiling_step_count β r + 1) => (compute_scaled_config (β := β) h η k₀ (α, b.2)).iterative_join h η)
    (fun b => (J₂ (α, b.2)).iterative_join) 1 (some 0)
  have hD : sc.ω.weight_exception_sum_bound (1 / 4) fun P => approx_pair_shift_probabilistic_independence_bounds_2 (zmod_equidistribution_main.sieve_decay_power sc 1 + 2 * (10 * η * Real.sqrt (r * Θ * (ceiling_step_count β r + 1))))
      (fun E : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n) => scaled_vandermonde_construction h η β r k₀ w sc.n (α.2 : ℕ) P E)
      (fun E => (1 : ℝ≥0) • sieve_equidistribution.conditional_main_term (w := w) P sc.n
        (fun φ l => (compute_scaled_config (β := β) h η k₀ (α, l)).iterative_join h η) E (some 0)) := by
    refine additive_combinatorics_sieve.prime_weight_structure.weight_exception_sum_bound.mono _ (additive_combinatorics_sieve.prime_weight_structure.zero_of_all _ fun P hP => ?_) (by norm_num) fun _ _ hQ => hQ
    refine approximation_error_basic_properties.approximate_triangle_inequality_approximation_error_basic_properties (hF hN h_intro_55 P hP (α.2 : ℕ)).1 fun E hE => ?_
    rw [one_smul]
    exact h_degree_le_n hN hRT P hP (α.2 : ℕ) E hE
  have h_measure_bound_4 := normalization_structure.large_sieve_le_bound eval2_homogeneous_scaling_compatible_embedding_lifting hτ h_tendsto_5 hnm hq (fun _ => h_log_split) hQ' (fun _ => h_log_eq) hΛ hε h_o_nonneg h_eq_image
    h_xi_in_r h_valuation_base_change h_in_subalgebra h_y_witness h_xi_in_s symplectic_well_defined hD
  refine matrix_word_data.le_monotone_in_delta (approximation_error_basic_properties.le_action_smul_weakening h_measure_bound_4) ?_
  have hS0 : 0 ≤ η * Real.sqrt (r * Θ * (ceiling_step_count β r + 1)) := mul_nonneg hN.h_eta_pos_4.le (Real.sqrt_nonneg _)
  linarith

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence
