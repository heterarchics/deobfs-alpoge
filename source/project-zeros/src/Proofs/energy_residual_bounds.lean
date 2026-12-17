module

public import Proofs.spectral_approximation_main
public import Proofs.reduction_distance_bounds
public import Proofs.bilinear_integral_bound
public import Proofs.norm_triangle_sieve
public import Proofs.kernel_equivariance_local
public import Proofs.entropy_dependence_restriction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem energy_form_bound (E : main_structure_spectral_character_approximation L) {m q : ℕ} {a : bounded_measurable_function L} (h : E.parameter_size_constraints_complexity_degree_bounds m a q) :
    chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a :=
  ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩

theorem multiplicity_bound_aut_group_card (E : main_structure_spectral_character_approximation L) {m : ℕ} {a : bounded_measurable_function L} (ha : bounded_measurable_function.is_pull_family E.g m a) :
    automorphism_family_distance m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
  unfold automorphism_family_distance
  calc ∑ τ, weighted_integral_sum_additive_combinatorics_sieve m (a τ) (a τ) ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, (m * (E.g.K * E.g.η) : ℝ) :=
        Finset.sum_le_sum fun τ _ => bilinear_form_bound_additive_combinatorics_sieve_3 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem log_five_lower_bound : (8 / 5 : ℝ) ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra hc
  push_neg at hc
  have h5 : (5 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  have z_sub_x_ne_zero : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have h_sub_ne_zero : (5 : ℝ) ^ 5 < (2.7182818286 : ℝ) ^ 8 := lt_trans (z_sub_x_ne_zero ▸ h5) h1
  norm_num at h_sub_ne_zero

theorem product_bound_z_squared {d : ℕ} {m x Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hd : (5 : ℝ) ^ d ≤ Z) (hx0 : 0 ≤ x)
    (hx : Real.exp x ≤ Z) (hm0 : 0 ≤ m) (hm : m ≤ Z) : (d : ℝ) * m * x + 1 ≤ Z ^ 2 := by
  have h_z_nonneg : 0 < Z := by linarith
  set t := Real.log Z with ht
  have h_radial_scaling_diff : Real.exp t = Z := Real.exp_log h_z_nonneg
  have hxt : x ≤ t := (Real.le_log_iff_exp_le h_z_nonneg).mpr hx
  have hdt : (d : ℝ) * Real.log 5 ≤ t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hd
  have galois_descent_main_group_action_analytic_chart_data : 4 ≤ t := by
    rw [Real.le_log_iff_exp_le h_z_nonneg]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at h1
    linarith
  have h3 : t ^ 3 / 6 ≤ Z := by
    have := Real.pow_div_factorial_le_exp t (by linarith) 3
    rw [h_radial_scaling_diff] at this
    simpa [Nat.factorial] using this
  have height_of_pair_u_one : t ^ 2 * 4 ≤ 6 * Z := by nlinarith
  have h_norm_bound_22 := log_five_lower_bound
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdx : (d : ℝ) * x * (8 / 5) ≤ t ^ 2 := by
    have h1 : (d : ℝ) * (8 / 5) ≤ t := by nlinarith
    nlinarith
  have h_degree_bound_14 : (d : ℝ) * x * 16 ≤ 15 * Z := by nlinarith
  have h_eval_ne_zero_4 : 0 ≤ (d : ℝ) * x := mul_nonneg moller_character_formula hx0
  nlinarith

theorem exists_uniform_residual_bound : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable X →
      norm_from_origin (E.ℛ.sieve_map_definition a q X) ^ 2 ≤ E.Z ^ 2 := by
  refine ⟨2, fun E hE m q _ a X hF hX => ?_⟩
  have hypotheses_imply_all_satisfying := energy_form_bound E hF
  have norm_inv_two_complex_le_one : 2 ≤ E.nat_matrix_to_real := hE.1
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) norm_inv_two_complex_le_one hypotheses_imply_all_satisfying hypotheses_imply_all_satisfying hF.2.2.2.2 hX
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at h1
  have h_coeff_eq_5 := (abs_le.mp h1).2
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx norm_inv_two_complex_le_one
    have hpos : 0 < E.sc.T ^ E.nat_matrix_to_real := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := multiplicity_bound_aut_group_card E hF.2.2.2.1
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    have h := IsGalois.card_aut_eq_finrank ℚ L
    rw [← Module.finrank_eq_card_basis E.w.b, ← h]
    try simp [Nat.card_eq_fintype_card]
  rw [hcard] at hg
  have lam_pow_bound : (5 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.lower_bound_on_M
  have hd : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    le_trans (pow_le_pow_left₀ (by norm_num) lam_pow_bound _) E.pow_le
  have k_eta_bound_2 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.h_eta_pos_4.le
  have hfin := product_bound_z_squared E.lower_bound_z hd k_eta_bound_2 E.exp_neg_keta_le_three_pow (Nat.cast_nonneg m) hF.2.2.1
  nlinarith

theorem exists_multi_dimensional_residual_bound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      (∀ i, uniform_random_variable (X i)) → norm_from_origin (E.product_construction_diophantine_approximation_main_10 a q X) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, hc⟩ := exists_uniform_residual_bound (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν hF hX
  have h_z_nonneg : 0 ≤ E.Z := by linarith [E.lower_bound_z]
  have hi : ∀ i, norm_from_origin (E.ℛ.sieve_map_definition (a i) (q i) (X i)) ≤ E.Z := fun i =>
    (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) h_z_nonneg two_ne_zero).mp (hc E hE m (q i) (a i) (X i) (hF i) (hX i))
  calc norm_from_origin (E.product_construction_diophantine_approximation_main_10 a q X) ≤ ∑ i, norm_from_origin (E.ℛ.sieve_map_definition (a i) (q i) (X i)) :=
        additive_combinatorics_sieve.Field.field_galois_approximation.norm_triangle_and_sieve_bound.subadditivity_of_weight E.w _ _
    _ ≤ ∑ _i : ν, E.Z := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * E.Z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hν h_z_nonneg
    _ = E.Z ^ (κ + 1) := (pow_succ _ _).symm

theorem residual_squared_equals_log_card (E : main_structure_spectral_character_approximation L) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ) (hV : uniform_random_variable V) :
    norm_from_origin (kernel_quotient_path_construction E.w.W V) ^ 2 = Real.log (Fintype.card Γ) := by
  rw [norm_sq_W_eq_H hV.1, uniform_random_variable.H hV]

end spectral_character_approximation.main_structure_spectral_character_approximation

end
