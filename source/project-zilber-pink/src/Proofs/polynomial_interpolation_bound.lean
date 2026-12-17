import Proofs.subharmonic_predicate_algebra
import Proofs.galois_valuation_bounds_2
import Proofs.rank_factorization_dichotomy
import Proofs.level_bound_cardinality
set_option autoImplicit false
noncomputable section
section
namespace theta_series_lie_algebra.compatible_complex_real_algebra_structure
open Matrix Complex Filter Topology matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.number_theoretic_transfer
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}
open good_triples_height.H (sqrt_trace_subharmonic)
theorem polynomial_identity_decomposition (h4 : 4 ∣ M) (h : 0 < M) (a b c d : separating_model_data g M) (e : ∀ i, 2 ∣ (vec_to_int a + vec_to_int b + vec_to_int d) i + vec_to_int c i) :
    ∃ (n : (fin_g_coproduct g → Fin 2) → ℕ) (p : (fin_g_coproduct g → Fin 2) → Fin 4 → separating_model_data g M), (∀ η, n η ≤ 8 * M ^ 2) ∧ ∀ τ ∈ symm_implies g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (diagonal_torus_element_root_group_frobenius M τ (p η 0) z / A * (diagonal_torus_element_root_group_frobenius M τ (p η 1) z / A)) *
        (diagonal_torus_element_root_group_frobenius M τ (p η 2) w / B * (diagonal_torus_element_root_group_frobenius M τ (p η 3) w / B)) =
      2 ^ g * (diagonal_torus_element_root_group_frobenius M τ a (z + w) * diagonal_torus_element_root_group_frobenius M τ b (z - w) * rational_theta_series M τ c * rational_theta_series M τ d) / (A ^ 2 * B ^ 2) := by
  obtain ⟨n, p, H⟩ := sum_k_n_le_F_R h4 h a b c d e
  have bounded_by_rho : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have z : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [exp_pow_eq_exp_mul_theta_galois_valuation_bounds]; exact (congrArg ex (by push_cast; field_simp)).trans (exp_int_one 1)
  exact ⟨fun η => n η % (8 * M ^ 2), p, fun η => (Nat.mod_lt _ (by positivity)).le, by
    simpa only [← pow_eq_pow_mod _ z] using H⟩
theorem monomial_degree_bound_theta_galois_valuation_bounds {σ : Type} {n N : ℕ} (h : n ≤ N) (a b c : σ) : sqrt_trace_subharmonic (N + 2) (X a ^ n * (X b * X c) : MvPolynomial σ ℚ) :=
  (((sqrt_trace_subharmonic.projection_2 a).pow n).mul ((sqrt_trace_subharmonic.projection_2 b).mul (sqrt_trace_subharmonic.projection_2 c))).mono (by omega)
theorem linear_combination_gaussian_moment {σ H κ : Type} [Fintype H] [DecidableEq κ] {a : ℕ} {w : H → MvPolynomial σ ℚ} (hw : ∀ η, sqrt_trace_subharmonic a (w η))
    (i j : H → κ) (y : κ → σ) (c : κ) : sqrt_trace_subharmonic (a + 2 + Fintype.card H) (linear_combination_of_evaluations w i j (fun e => X (y e)) c) :=
  have t : ∀ (p : Prop) [Decidable p] e, sqrt_trace_subharmonic 1 (if p then X (y e) else 0 : MvPolynomial σ ℚ) := fun p _ e => by
    split_ifs; exacts [sqrt_trace_subharmonic.projection_2 _, sqrt_trace_subharmonic.integrable_zero_2]
  sqrt_trace_subharmonic.height_sum_le_bounded_arithmetic_instances_3 fun η _ => (hw η).mul ((t _ _).add (t _ _))
theorem multivariate_polynomial_interpolation_bound_theta_galois_valuation_bounds (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (separating_model_data g M) ≤ N)
    (hH : Fintype.card (fin_g_coproduct g → Fin 2) ≤ N) (Z : Set (separating_model_data g M)) (c₀ c₁ : separating_model_data g M) :
    ∃ 𝒟 : separating_model_data g M → separating_model_data g M → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ, (∀ a b, sqrt_trace_subharmonic (4 * N) (𝒟 a b)) ∧ ∀ τ ∈ symm_implies g, {c | rational_theta_series M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, diagonal_torus_element_root_group_frobenius M τ c₁ z ≠ 0 → ∀ c, directional_log_derivative M τ c₁ z v c =
        ∑ b, aeval (evaluation_tuple_selector M τ c₀ y fun e => diagonal_torus_element_root_group_frobenius M τ e z / diagonal_torus_element_root_group_frobenius M τ c₁ z) (𝒟 c b) * directional_log_derivative M τ c₀ 0 v b := by
  by_cases! one_point_weighted_sum_probabilistic_independence_bounds : ∀ τ ∈ symm_implies g, {c | rational_theta_series M τ c = 0} ≠ Z
  · exact ⟨0, fun _ _ => sqrt_trace_subharmonic.integrable_zero_2, fun τ a b => (one_point_weighted_sum_probabilistic_independence_bounds τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  choose q q_bracket_bound pm_identity using fun c => zmod_char_group_homomorphism h4 h h₀ (vec_to_int c + vec_to_int c₁ + vec_to_int c₀)
  choose n p ball_norm_equivalence H using fun c => polynomial_identity_decomposition h4 h c c₁ (q c) c₀ (pm_identity c)
  obtain ⟨n', p', h_decomp_17, H'⟩ := polynomial_identity_decomposition h4 h c₁ c₁ c₀ c₀ (theta_proportionality _ _)
  let L : _ → _ → separating_model_data g M → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ := fun (n : (fin_g_coproduct g → Fin 2) → ℕ) (p : _ → Fin 4 → separating_model_data g M) =>
    linear_combination_of_evaluations (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun c b => ((sqrt_trace_subharmonic.unit_factor_two g).mul (((sqrt_trace_subharmonic.projection_2 _).mul (linear_combination_gaussian_moment (fun η => monomial_degree_bound_theta_galois_valuation_bounds ((ball_norm_equivalence c η).trans hM) _ _ _) _ _ _ b)).sub_2
      ((sqrt_trace_subharmonic.projection_2 _).mul (linear_combination_gaussian_moment (fun η => monomial_degree_bound_theta_galois_valuation_bounds ((h_decomp_17 η).trans hM) _ _ _) _ _ _ b)))).mono (by omega),
    fun τ hτ e z0 z v y integer_matrix_one c => ?_⟩
  rw [← e] at z0
  replace z0 : rational_theta_series M τ c₀ ≠ 0 := z0
  have total_scale : rational_theta_series M τ (q c) ≠ 0 := fun x => q_bracket_bound c (e.le x)
  have power_p_minus_one_in_closure := (scaled_theta_zero_z_eq τ c₀).trans_ne z0
  have := row_update_pair (κ := growth_factor_growth_sequence_moments M c₀ τ (q c)) (κ' := 1) (theta_quotient_has_deriv_at_zero hτ v integer_matrix_one c) (deriv_of_product_sum _ (p c · 2) (p c · 3) (theta_quotient_has_deriv_at_zero hτ v power_p_minus_one_in_closure))
    (deriv_of_product_sum _ (p' · 2) (p' · 3) (theta_quotient_has_deriv_at_zero hτ v power_p_minus_one_in_closure)) (by
      filter_upwards [unit_eigenvalue_nonzero hτ v integer_matrix_one, unit_eigenvalue_nonzero hτ v power_p_minus_one_in_closure] with s a b
      rw [H c τ hτ z _ (diagonal_torus_element_root_group_frobenius M τ c₁ z), H' τ hτ z _ (diagonal_torus_element_root_group_frobenius M τ c₁ z), zero_add, growth_factor_growth_sequence_moments]
      rw [zero_add] at b
      field_simp)
  rw [H' τ hτ] at this
  simp only [zero_smul, add_zero, sub_zero, scaled_theta_zero_z_eq] at this
  simp only [L, map_mul, map_sub, ring_hom_commutes_with_bilinear_sum, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_assoc, sub_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, map_inv₀, map_ofNat]
  refine Eq.trans ?_ (congrArg (fun t => ((2 : ℂ) ^ g)⁻¹ * ((growth_factor_growth_sequence_moments M c₀ τ (q c))⁻¹ * t - _)) (this.trans (one_mul _)))
  rw [inv_mul_cancel_left₀ (show growth_factor_growth_sequence_moments M c₀ τ (q c) ≠ 0 from div_ne_zero total_scale z0)]
  erw [add_sub_cancel_right]
  field_simp
theorem logarithmic_derivative_polynomial_approximation (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (separating_model_data g M) ≤ N)
    (hH : Fintype.card (fin_g_coproduct g → Fin 2) ≤ N) (Z : Set (separating_model_data g M)) (c₀ c₁ : separating_model_data g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ, sqrt_trace_subharmonic (80 * N) W ∧ ∀ τ ∈ symm_implies g, {c | rational_theta_series M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, diagonal_torus_element_root_group_frobenius M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => diagonal_torus_element_root_group_frobenius M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => diagonal_torus_element_root_group_frobenius M τ c₀ (0 + s • v)) 0 =
        aeval (evaluation_tuple_selector M τ c₀ (directional_log_derivative M τ c₀ 0 v) fun e => diagonal_torus_element_root_group_frobenius M τ e z / diagonal_torus_element_root_group_frobenius M τ c₁ z) W := by
  obtain ⟨𝒟, weighted_j_derivative, hD⟩ := multivariate_polynomial_interpolation_bound_theta_galois_valuation_bounds h4 h hN hg hM hI hH Z c₀ c₀
  obtain ⟨n, p, ball_norm_equivalence, H⟩ := polynomial_identity_decomposition h4 h c₁ c₁ c₀ c₀ (theta_proportionality _ _)
  let D : Option (Fin 4 × separating_model_data g M) → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × separating_model_data g M) → Option (Fin 4 × separating_model_data g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  have c1 : Fintype.card (Option (Fin 4 × separating_model_data g M)) ≤ 5 * N := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have s1 : ∀ o, sqrt_trace_subharmonic (6 * N) (D o) := by
    rintro (_ | ⟨i, c⟩)
    · exact sqrt_trace_subharmonic.integrable_zero_2
    fin_cases i
    iterate 3 exact sqrt_trace_subharmonic.integrable_zero_2
    exact (sqrt_trace_subharmonic.height_sum_le_bounded_arithmetic_instances_3 fun b _ => (weighted_j_derivative c b).mul (sqrt_trace_subharmonic.projection_2 _)).mono (by rw [Finset.card_univ]; omega)
  have s2 : ∀ η, sqrt_trace_subharmonic (12 * N) (δ (F η)) := fun η => (((sqrt_trace_subharmonic.projection_2 _).mul (sqrt_trace_subharmonic.projection_2 _)).shift_deriv s1).mono (by omega)
  have cancellation_mod_three : ∀ G, (∀ η, sqrt_trace_subharmonic (35 * N) (G η)) → sqrt_trace_subharmonic (38 * N) (S G) := fun G x =>
    (sqrt_trace_subharmonic.height_sum_le_bounded_arithmetic_instances_3 fun η _ => (monomial_degree_bound_theta_galois_valuation_bounds ((ball_norm_equivalence η).trans hM) _ _ _).mul ((x η).project_all ρ)).mono (by rw [Finset.card_univ]; omega)
  have existence_bound_nat_param := cancellation_mod_three _ fun η => (s2 η).mono (by omega)
  have iterated_ack_right_bound : sqrt_trace_subharmonic 2 (2 : MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ) := by simpa using sqrt_trace_subharmonic.int (n := 2) le_rfl
  have e6_weight_finset := sqrt_trace_subharmonic.unit_factor_two (σ := Option (Fin 4 × separating_model_data g M)) (g * 2 + 1)
  rw [pow_succ', pow_mul] at e6_weight_finset
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    (e6_weight_finset.mul ((((cancellation_mod_three _ fun η => ((s2 η).shift_deriv s1).mono (by omega)).mul (iterated_ack_right_bound.pow g)).mono (by omega)).sub_2 (existence_bound_nat_param.mul existence_bound_nat_param))).mono
      (by omega),
    fun τ hτ e z0 z v integer_matrix_one => ?_⟩
  have total_scale : rational_theta_series M τ c₀ ≠ 0 := fun x => z0 (e.le x)
  have power_p_minus_one_in_closure := (scaled_theta_zero_z_eq τ c₀).trans_ne total_scale
  let ξ : ℂ → _ := fun s => evaluation_tuple_selector M τ c₀ (directional_log_derivative M τ c₀ 0 v) fun e => diagonal_torus_element_root_group_frobenius M τ e (0 + s • v) / diagonal_torus_element_root_group_frobenius M τ c₀ (0 + s • v)
  let Q : (_ → MvPolynomial _ ℚ) → ℂ → ℂ := fun G s => ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
    (diagonal_torus_element_root_group_frobenius M τ (p η 0) z / diagonal_torus_element_root_group_frobenius M τ c₁ z * (diagonal_torus_element_root_group_frobenius M τ (p η 1) z / diagonal_torus_element_root_group_frobenius M τ c₁ z)) * aeval (ξ s) (G η)
  have d : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ G, HasDerivAt (Q G) (Q (fun η => δ (G η)) s) s := (unit_eigenvalue_nonzero hτ v power_p_minus_one_in_closure).mono fun s a G =>
    HasDerivAt.fun_sum fun η _ => (chain_rule_mv_polynomial_aeval D (by
      rintro (_ | ⟨i, c⟩)
      · exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      fin_cases i
      iterate 3 exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      refine (theta_quotient_has_deriv_at_point hτ v a c).congr_deriv ((hD τ hτ e z0 _ v (directional_log_derivative M τ c₀ 0 v) a c).trans (Eq.trans ?_ (map_sum _ _ _).symm))
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, MvPolynomial.aeval_X]; rfl) _).const_mul _
  have q : Q F = fun s => 2 ^ g * rational_theta_series M τ c₀ ^ 2 / diagonal_torus_element_root_group_frobenius M τ c₁ z ^ 2 * (diagonal_torus_element_root_group_frobenius M τ c₁ (z + s • v) * diagonal_torus_element_root_group_frobenius M τ c₁ (z + -s • v)) /
      diagonal_torus_element_root_group_frobenius M τ c₀ (0 + s • v) ^ 2 := funext fun s => by
    simp only [Q, F, map_mul, MvPolynomial.aeval_X]
    refine (H τ hτ z (0 + s • v) _ (diagonal_torus_element_root_group_frobenius M τ c₀ (0 + s • v))).trans ?_
    rw [zero_add, neg_smul, sub_eq_add_neg]; ring
  have := log_deriv_ratio_identity (theta_differentiable_in_z hτ _ z v) (theta_differentiable_in_z hτ _ 0 v) (unit_eigenvalue_nonzero hτ v integer_matrix_one).self_of_nhds (unit_eigenvalue_nonzero hτ v power_p_minus_one_in_closure).self_of_nhds
    (by simp [integer_matrix_one, total_scale]) q (d.mono fun s a => a F) (d.self_of_nhds _)
  have q0 : Q F 0 = 2 ^ g := by simp only [q, neg_zero, zero_smul, add_zero, scaled_theta_zero_z_eq]; field_simp
  have r : ∀ G, aeval (evaluation_tuple_selector M τ c₀ (directional_log_derivative M τ c₀ 0 v) fun e => diagonal_torus_element_root_group_frobenius M τ e z / diagonal_torus_element_root_group_frobenius M τ c₁ z) (S G) = Q G 0 := fun G => by
    simp only [S, Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    refine Finset.sum_congr rfl fun η _ => congrArg (fun x => _ * aeval x (G η)) (funext ?_)
    simp only [ξ, zero_smul, add_zero, scaled_theta_zero_z_eq]
    rintro (_ | ⟨i, c⟩)
    · rfl
    fin_cases i <;> rfl
  rw [q0] at this
  simp only [map_mul, map_sub, map_pow, r, MvPolynomial.aeval_C, map_inv₀, map_ofNat]
  refine mul_left_cancel₀ two_ne_zero (this.trans ?_)
  field_simp
end theta_series_lie_algebra.compatible_complex_real_algebra_structure
end
section
namespace theta_series_lie_algebra.compatible_complex_real_algebra_structure
open Matrix Complex Filter Topology matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.number_theoretic_transfer
open Real (posLog)
variable {g M : ℕ}
theorem matrix_bound_result_wrapper (h4 : 4 ∣ M) (h : 0 < M) : ∀ τ ∈ symm_implies g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : separating_model_data g M) z
    (u x : separating_model_data g M → k) (v : AbsoluteValue k ℝ) (E : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → rational_theta_series M τ c₀ ≠ 0 → diagonal_torus_element_root_group_frobenius M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = growth_factor_growth_sequence_moments M c₀ τ c ∧ φ (x c) = diagonal_torus_element_root_group_frobenius M τ c z / diagonal_torus_element_root_group_frobenius M τ c₁ z ∧ v (x c) ≤ 1 ∧ v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) →
    1 ≤ E → (∀ p q, v (p + q) ≤ E * max (v p) (v q)) → v 2⁻¹ ≤ E → ∃ A : Matrix (separating_model_data g M) (separating_model_data g M) k,
      (∀ b c, v (A b c) ≤ E ^ (g + g + 7 + 2 * Fintype.card (fin_g_coproduct g → Fin 2))) ∧
      ∀ w b, directional_log_derivative M τ c₀ 0 w b = ∑ c, φ (A b c) * directional_log_derivative M τ c₁ z w c := by
  intro τ hτ k _ φ c₀ c₁ z u x v E ζ hζ z0 integer_matrix_one hx h1 hA k_leq_R_bound
  choose hu hx pair_set_bounded_dependence_structure bu bi using hx
  replace k_leq_R_bound : abs_val_le_pow v E 1 2⁻¹ := k_leq_R_bound.trans (pow_one E).ge
  replace bu : ∀ e, abs_val_le_pow v E 1 (u e) := fun e => (bu e).trans (pow_one E).ge
  replace bi : ∀ e, abs_val_le_pow v E 1 (u e)⁻¹ := fun e => (bi e).trans (pow_one E).ge
  replace pair_set_bounded_dependence_structure : ∀ c, abs_val_le_pow v E 0 (x c) := fun c => (pair_set_bounded_dependence_structure c).trans (pow_zero E).ge
  have bounded_by_rho : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have fin2_to_int_embedding : ∀ n : ℕ, abs_val_le_pow v E 0 (ζ ^ n) := fun n => by
    rw [abs_val_le_pow, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, exp_pow_eq_exp_mul_theta_galois_valuation_bounds, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (exp_int_one 1)), map_one]),
      one_pow, pow_zero]
  choose q q_bracket_bound pm_identity using fun a b => zmod_char_group_homomorphism h4 h hτ (vec_to_int a + vec_to_int b + vec_to_int c₀)
  choose n p H using fun a b => sum_k_n_le_F_R h4 h a b (q a b) c₀ (pm_identity a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (diagonal_torus_element_root_group_frobenius M τ c₁ t) (diagonal_torus_element_root_group_frobenius M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : separating_model_data g M → k, ∀ a, φ (y a) = 2 ^ g * diagonal_torus_element_root_group_frobenius M τ a (z + z) * rational_theta_series M τ c₀ ^ 3 / diagonal_torus_element_root_group_frobenius M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := q_bracket_bound a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, scaled_theta_zero_z_eq, growth_factor_growth_sequence_moments]
        field_simp⟩
  obtain ⟨n', p', D⟩ := union_fourth_power (.trans ⟨2, rfl⟩ h4) h (a := vec_to_int c₁) (b := vec_to_int c₁) (c := vec_to_int c₁) (d := -vec_to_int c₁) (s := vec_to_int c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [scaled_theta_neg_symmetry, add_neg_cancel, neg_zero, scaled_theta_zero_z_eq, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero integer_matrix_one integer_matrix_one) integer_matrix_one) integer_matrix_one)),
      map_sum, eq_comm, div_eq_iff (by simpa using integer_matrix_one), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, growth_factor_growth_sequence_moments, inv_pow, pow_add]
    field_simp)
  have : Nonempty (separating_model_data g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have y0_in_domain_X : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : abs_val_le_pow v E (1 * (g + g) + 3 + Fintype.card (fin_g_coproduct g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact abs_val_le_pow.height_sum_le_bounded_arithmetic_instances_3 h1 hA (fun η => (((((k_leq_R_bound.pow _).mul (fin2_to_int_embedding _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : separating_model_data g M → separating_model_data g M → k := fun b =>
    linear_combination_of_evaluations (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, abs_val_le_pow v E (1 + Fintype.card (fin_g_coproduct g → Fin 2)) (L b c) := fun b => abs_val_le_pow.linear_combination_of_evaluations h1 hA (fun η => (fin2_to_int_embedding _).mul ((pair_set_bounded_dependence_structure _).mul (pair_set_bounded_dependence_structure _))) pair_set_bounded_dependence_structure _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    abs_val_le_pow.mono h1 (bi'.mul (abs_val_le_pow.add h1 hA (abs_val_le_pow.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).neg_2))
      (by omega), fun w b => ?_⟩
  have power_p_minus_one_in_closure := (scaled_theta_zero_z_eq τ c₀).trans_ne z0
  have := row_update_pair (κ := growth_factor_growth_sequence_moments M c₀ τ (q a b)) (κ' := growth_factor_growth_sequence_moments M c₀ τ (q a c₀)) (theta_quotient_has_deriv_at_zero hτ w power_p_minus_one_in_closure b)
    (deriv_of_product_sum _ (p a b · 0) (p a b · 1) (theta_quotient_has_deriv_at_zero hτ w integer_matrix_one)) (deriv_of_product_sum _ (p a c₀ · 0) (p a c₀ · 1) (theta_quotient_has_deriv_at_zero hτ w integer_matrix_one)) (by
      filter_upwards [unit_eigenvalue_nonzero hτ w integer_matrix_one, unit_eigenvalue_nonzero hτ w power_p_minus_one_in_closure] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, growth_factor_growth_sequence_moments, growth_factor_growth_sequence_moments]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, scaled_theta_zero_z_eq, growth_factor_growth_sequence_moments] at this
  have one_le_y_x := (map_ne_zero φ).2 y0_in_domain_X
  have e : 2 ^ g * (diagonal_torus_element_root_group_frobenius M τ a (z + z) * rational_theta_series M τ c₀ * rational_theta_series M τ (q a c₀) * rational_theta_series M τ c₀) / (diagonal_torus_element_root_group_frobenius M τ c₁ z ^ 2 * diagonal_torus_element_root_group_frobenius M τ c₁ z ^ 2) =
      φ (y a) * (rational_theta_series M τ (q a c₀) / rational_theta_series M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, ring_hom_commutes_with_bilinear_sum, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, growth_factor_growth_sequence_moments]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (q_bracket_bound a c₀) z0)).2 this]
  have := q_bracket_bound a b
  have := q_bracket_bound a c₀
  field_simp
  ring
end theta_series_lie_algebra.compatible_complex_real_algebra_structure
end
section
namespace theta_series_lie_algebra.matrix_rank_factorization
open Matrix Module Submodule
theorem main_theorem_direct : good_triples_height.H.p_henselian_polynomial_root_lifting := by
  intro F _ k₀ ρ a α β _ _ Ω l sym_implies cubic_diophantine_bound_for_helper_fn hρ log_height_rational_bound
  classical
  have h_omega_le_u : finrank F (span F (Set.range Ω)) = a := by
    have h := rank_eq_finrank_span_row (Matrix.of Ω)
    rw [sym_implies] at h
    exact h.symm
  have finrank_span_eq : finrank F (span F (Set.range (Sum.elim Ω l))) = ρ := by
    have h := rank_eq_finrank_span_row (Matrix.of (Sum.elim Ω l))
    rw [cubic_diophantine_bound_for_helper_fn] at h
    exact h.symm
  have h_a_eq_rho_a_prime : a ≤ ρ := by
    rw [← sym_implies]
    exact (Matrix.rank_le_card_width (Matrix.of Ω)).trans_eq (Fintype.card_fin ρ)
  obtain ⟨I₁, hI₁, -, h_factorization_10⟩ := linear_independent_extension_matrix_rank_factorization (Sum.elim Ω l) (Set.range Sum.inl) 0
    (Fin.elim0 : Fin 0 → α ⊕ β) linearIndependent_empty_type a (by
      have h : Set.range (Sum.elim Ω l ∘ (Fin.elim0 : Fin 0 → α ⊕ β)) ∪ Sum.elim Ω l '' Set.range Sum.inl
          = Set.range Ω := by
        rw [Set.range_eq_empty, Set.empty_union, ← Set.range_comp, Sum.elim_comp_inl]
      rw [h, h_omega_le_u]
      omega)
  have in_span_ball : span F (Set.range (Sum.elim Ω l ∘ I₁)) = span F (Set.range Ω) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, hb⟩ := h_factorization_10 j (Nat.zero_le _)
      exact subset_span ⟨b, by simp [← hb]⟩
    · rw [finrank_span_eq_card hI₁, Fintype.card_fin, h_omega_le_u]
      omega
  obtain ⟨I₂, hI₂, h_rank_factorization, h_extension_prop⟩ := linear_independent_extension_matrix_rank_factorization (Sum.elim Ω l) (Set.range Sum.inr) (0 + a) I₁ hI₁ (ρ - a) (by
      have hle : span F (Set.range (Sum.elim Ω l)) ≤
          span F (Set.range (Sum.elim Ω l ∘ I₁) ∪ Sum.elim Ω l '' Set.range Sum.inr) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        cases x with
        | inl b =>
          have hb : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
            rw [in_span_ball]
            exact subset_span ⟨b, rfl⟩
          exact span_mono Set.subset_union_left hb
        | inr b => exact subset_span (Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
      have h := Submodule.finrank_mono hle
      rw [finrank_span_eq] at h
      omega)
  have hc : ρ = 0 + a + (ρ - a) := by omega
  obtain ⟨I, hI⟩ : ∃ I : Fin ρ → α ⊕ β, ∀ j, I j = I₂ (Fin.cast hc j) := ⟨fun j => I₂ (Fin.cast hc j), fun _ => rfl⟩
  have hcc : ∀ x : Fin (0 + a + (ρ - a)), Fin.cast hc (Fin.cast hc.symm x) = x := fun x => Fin.ext rfl
  have hpat : ∀ j : Fin ρ, ((I j).isLeft = true ↔ (j : ℕ) < a) := by
    intro j
    by_cases hj : (j : ℕ) < a
    · have h : Fin.cast hc j = Fin.castAdd (ρ - a) (⟨j, by omega⟩ : Fin (0 + a)) := Fin.ext rfl
      obtain ⟨b, hb⟩ := h_factorization_10 ⟨j, by omega⟩ (Nat.zero_le _)
      rw [hI, h, h_rank_factorization, ← hb]
      simp [hj]
    · obtain ⟨b, hb⟩ := h_extension_prop (Fin.cast hc j) (by simp; omega)
      rw [hI, ← hb]
      simp [hj]
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : Matrix (Fin ρ) (Fin ρ) F, M = Matrix.of fun j => Sum.elim Ω l (I j) := ⟨_, rfl⟩
  have height_bound_bilinear : ∀ j, M j = Sum.elim Ω l (I j) := by
    intro j
    rw [matrix_def_proof]
    rfl
  have differentiability_of_matrix_determinant : M.det ≠ 0 := by
    have hind : LinearIndependent F (fun j => M j) := by
      have h : (fun j => M j) = (Sum.elim Ω l ∘ I₂) ∘ Fin.cast hc := by
        funext j
        simp [height_bound_bilinear, hI]
      rw [h]
      exact hI₂.comp _ (fun x y hxy => by simpa using hxy)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hind)).ne_zero
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr differentiability_of_matrix_determinant
  rcases Nat.lt_or_ge a ρ with hlt | independent_on_Z
  · left
    let a₀ : Fin ρ := ⟨a, hlt⟩
    have h_eval_eq_zero : M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = Pi.single a₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨M⁻¹ *ᵥ Pi.single a₀ 1, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at h_eval_eq_zero
      have h := congrFun h_eval_eq_zero a₀
      simp at h
    · intro b
      have hmem : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
        rw [in_span_ball]
        exact subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hj : (Sum.elim Ω l ∘ I₁) j = M (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) := by
          rw [height_bound_bilinear, hI, hcc, h_rank_factorization]
          rfl
        rw [hj]
        show (M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1)) (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) = 0
        rw [h_eval_eq_zero]
        apply Pi.single_eq_of_ne
        intro h
        have h' := congrArg Fin.val h
        simp [a₀] at h'
        have := j.2
        omega
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    · intro b
      rw [dotProduct_mulVec, dotProduct_single, mul_one, inverse_matrix_row_formula M differentiability_of_matrix_determinant]
      have bound_monotone_exponent : M.updateRow a₀ (l b) = Matrix.of fun j => Sum.elim Ω l (Function.update I a₀ (Sum.inr b) j) := by
        ext j c
        by_cases h : j = a₀
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, height_bound_bilinear]
      rw [bound_monotone_exponent, matrix_def_proof]
      apply log_height_rational_bound
      intro j
      refine ⟨?_, hpat j⟩
      by_cases h : j = a₀
      · subst h
        simp [a₀]
      · rw [Function.update_of_ne h]
        exact hpat j
  · right
    have hL : ∀ j, ∃ b, I j = Sum.inl b := by
      intro j
      have h := (hpat j).mpr (by omega)
      rcases h_card_bound_12 : I j with b | b
      · exact ⟨b, rfl⟩
      · rw [h_card_bound_12] at h
        simp at h
    choose I' hI' using hL
    have hM' : Matrix.of (fun j => Ω (I' j)) = M := by
      ext j c
      rw [height_bound_bilinear, hI']
      rfl
    refine ⟨M⁻¹, I', ?_, ?_⟩
    · rw [hM']
      exact mul_nonsing_inv _ hu
    · intro b j
      show (Ω b ᵥ* M⁻¹) j ∈ k₀
      rw [inverse_matrix_row_formula M differentiability_of_matrix_determinant]
      have bound_monotone_exponent : M.updateRow j (Ω b) = Matrix.of fun j' => Sum.elim Ω l (Function.update I j (Sum.inl b) j') := by
        ext j' c
        by_cases h : j' = j
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, height_bound_bilinear]
      rw [bound_monotone_exponent, matrix_def_proof]
      apply log_height_rational_bound
      intro j'
      refine ⟨?_, hpat j'⟩
      have : (j' : ℕ) < a := by have := j'.2; omega
      simp only [this, iff_true]
      by_cases h : j' = j
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact (hpat j').mpr this
end theta_series_lie_algebra.matrix_rank_factorization
end
namespace good_triples_height.H
open matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.height_bounds_and_theta_series_approximation theta_series_lie_algebra.compatible_complex_real_algebra_structure
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness Le)
theorem sequence_selector_def {g M R : ℕ} (hR : growth_param_conditions R) (hg : g ≤ R) (hM : M ≤ R) : 80 ≤ iterated_power_tower_bounded_height_finiteness 3 R ∧ g ≤ iterated_power_tower_bounded_height_finiteness 3 R ∧ 8 * M ^ 2 ≤ iterated_power_tower_bounded_height_finiteness 3 R ∧
    Fintype.card (separating_model_data g M) ≤ iterated_power_tower_bounded_height_finiteness 3 R ∧ Fintype.card (fin_g_coproduct g → Fin 2) ≤ iterated_power_tower_bounded_height_finiteness 3 R ∧ 80 * iterated_power_tower_bounded_height_finiteness 3 R ≤ iterated_power_tower_bounded_height_finiteness 5 R :=
  have a : 80 ≤ iterated_power_tower_bounded_height_finiteness 3 R := le_trans (by norm_num) (hR.iterated_power_tower_bounded_height_finiteness 3)
  have i : Le 1 R (Fintype.card (fin_g_coproduct g)) := (Le.le_of_le_R hg).le_fin_card.le_sum_card_x (Le.le_of_le_R hg).le_fin_card
  ⟨a, hg.trans (approximation_growth_bounds.iterate_extensive 3 R), (Le.mul Le.rational_num_bound ((Le.le_of_le_R hM).pow Le.rational_num_bound) : Le 3 R _) hR, i.le_fun_card (Le.le_of_le_R hM).le_fin_card hR,
    i.le_fun_card (Le.le_fin_card Le.rational_num_bound) hR, (Nat.mul_le_mul_right _ a).trans ((approximation_growth_bounds.sq_le_pow_three (hR.iterated_power_tower_bounded_height_finiteness 3)).trans (approximation_growth_bounds.iterated_op_monotone (a := 4) (by norm_num) R))⟩
theorem main_result_wrapper_height_growth_bounds_2 : derivative_ideal_existence := fun g M R h4 h hR hg hM Z c₀ => by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := sequence_selector_def hR hg hM
  choose D s a using multivariate_polynomial_interpolation_bound_theta_galois_valuation_bounds h4 h (le_trans (by norm_num) a1) a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A Z c₀
  choose W t b using logarithmic_derivative_polynomial_approximation h4 h (le_trans (by norm_num) a1) a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A Z c₀
  refine ⟨D, W, fun c => ⟨(t c).mono iterate_ack_four_le_ack_six, fun x y => (s c x y).mono (by omega)⟩, fun τ p q u => ?_⟩
  unfold ultrametric_germ_davenport.valuation_order_structure coercion_difference two_pow_d_le_D
  rw [scaled_eval_eq_normalized]
  exact fun c z v w => ⟨a c τ p q u z v 0 w, b c τ p q u z v w⟩
theorem matrix_bound_result_wrapper : coefficient_matrix_bound := fun g M R h4 h hR hg hM τ hτ k c₀ c₁ z u x v E hζ => by
  obtain ⟨a1, a2, -, -, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := sequence_selector_def hR hg hM
  unfold coercion_difference
  rw [scaled_eval_eq_normalized]
  exact fun p q U h2 y => (compatible_complex_real_algebra_structure.matrix_bound_result_wrapper h4 h τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v E ⟨_, hζ⟩ rfl p q y U.1 U.2 h2).imp fun A w =>
    ⟨fun b c => (w.1 b c).trans (pow_le_pow_right₀ U.1 (by omega)), w.2⟩
end good_triples_height.H
