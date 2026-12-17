import Proofs.gaussian_integral_theta_shift
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.compatible_complex_real_algebra_structure
open Matrix Complex Filter Topology matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.number_theoretic_transfer
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}

section
variable {R S H κ : Type} [CommRing R] [CommRing S] [Fintype H] [DecidableEq κ]
def linear_combination_of_evaluations (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) : R :=
  ∑ η, w η * ((if i η = b then y (j η) else 0) + if j η = b then y (i η) else 0)
theorem ring_hom_commutes_with_bilinear_sum {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) :
    f (linear_combination_of_evaluations w i j y b) = linear_combination_of_evaluations (fun η => f (w η)) i j (fun e => f (y e)) b := by simp [linear_combination_of_evaluations, apply_ite f]
theorem deriv_of_product_sum [Fintype κ] (w : H → ℂ) (i j : H → κ) {Y : ℂ → κ → ℂ} {ω : κ → ℂ} {s : ℂ} (h : ∀ e, HasDerivAt (Y · e) (ω e) s) :
    HasDerivAt (fun t => ∑ η, w η * (Y t (i η) * Y t (j η))) (∑ b, linear_combination_of_evaluations w i j (Y s) b * ω b) s := by
  refine (HasDerivAt.fun_sum fun η _ => ((h (i η)).fun_mul (h (j η))).const_mul (w η)).congr_deriv (Eq.symm ?_)
  simp only [linear_combination_of_evaluations, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_comm (ω (i η))]
end
theorem row_update_pair {R P Q : ℂ → ℂ} {κ κ' R' P' Q' : ℂ} (hR : HasDerivAt R R' 0) (hP : HasDerivAt P P' 0) (hQ : HasDerivAt Q Q' 0)
    (e : ∀ᶠ s in 𝓝 0, κ' * P s = κ * (R s * Q s)) : κ * (R' * Q 0 + R 0 * Q') = κ' * P' :=
  (((hR.fun_mul hQ).const_mul κ).congr_of_eventuallyEq e).unique (hP.const_mul κ')
theorem chain_rule_mv_polynomial_aeval {σ : Type} (D : σ → MvPolynomial σ ℚ) {x : ℂ → σ → ℂ} {s : ℂ} (h : ∀ j, HasDerivAt (x · j) (aeval (x s) (D j)) s)
    (F : MvPolynomial σ ℚ) : HasDerivAt (fun t => aeval (x t) F) (aeval (x s) (MvPolynomial.mkDerivation ℚ D F)) s := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s _
  | add p q a b => simpa using a.fun_add b
  | mul_X p j a => simpa [MvPolynomial.mkDerivation_X, add_comm, mul_comm] using a.fun_mul (h j)
theorem log_deriv_ratio_identity {f b Q bad_prime_condition : ℂ → ℂ} {κ matrix_auxiliary_linear_relation_existence : ℂ} (hf : Differentiable ℂ f) (hb : Differentiable ℂ b) (f_i_nonzero : f 0 ≠ 0) (index_three : b 0 ≠ 0)
    (kappa_witness : κ ≠ 0) (e : Q = fun s => κ * (f s * f (-s)) / b s ^ 2) (h1 : ∀ᶠ s in 𝓝 0, HasDerivAt Q (bad_prime_condition s) s) (h2 : HasDerivAt bad_prime_condition matrix_auxiliary_linear_relation_existence 0) :
    2 * (deriv (logDeriv f) 0 - deriv (logDeriv b) 0) = (matrix_auxiliary_linear_relation_existence * Q 0 - bad_prime_condition 0 * bad_prime_condition 0) / Q 0 ^ 2 := by
  have L : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f 0 ≠ 0 → HasDerivAt (logDeriv f) (deriv (logDeriv f) 0) 0 := fun h h0 =>
    ((h.analyticAt 0).deriv.differentiableAt.div (h 0) h0).hasDerivAt
  have a := ((L hf f_i_nonzero).fun_sub ((L hf f_i_nonzero).comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm)).fun_sub ((L hb index_three).const_mul 2)
  refine Eq.trans (by ring) ((a.congr_of_eventuallyEq ?_).unique (h2.fun_div h1.self_of_nhds (by simp [e, f_i_nonzero, index_three, kappa_witness])))
  filter_upwards [h1, hf.continuous.continuousAt.eventually_ne f_i_nonzero, hb.continuous.continuousAt.eventually_ne index_three,
    (hf.continuous.comp continuous_neg).continuousAt.eventually_ne (show (f ∘ Neg.neg) 0 ≠ 0 by simpa using f_i_nonzero)] with s hs u v w
  subst e
  rw [hs.unique ((((hf s).hasDerivAt.fun_mul ((hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s))).const_mul κ).fun_div
    ((hb s).hasDerivAt.fun_pow 2) (pow_ne_zero 2 v))]
  simp only [logDeriv_apply, Function.comp] at w ⊢
  field_simp
  ring

abbrev diagonal_torus_element_root_group_frobenius (M : ℕ) (τ : triplet_structure g) (c : separating_model_data g M) : (Fin g → ℂ) → ℂ := index_map_for_local_system M τ (vec_to_int c)
def directional_log_derivative (M : ℕ) (τ : triplet_structure g) (c₁ : separating_model_data g M) (z v : Fin g → ℂ) (c : separating_model_data g M) : ℂ :=
  deriv (fun s : ℂ => diagonal_torus_element_root_group_frobenius M τ c (z + s • v) / diagonal_torus_element_root_group_frobenius M τ c₁ (z + s • v)) 0
def evaluation_tuple_selector (M : ℕ) (τ : triplet_structure g) (c₀ : separating_model_data g M) (p q : separating_model_data g M → ℂ) : Option (Fin 4 × separating_model_data g M) → ℂ :=
  fun o => o.elim (ex (1 / (8 * M ^ 2))) fun i => ![growth_factor_growth_sequence_moments M c₀ τ, fun c => (growth_factor_growth_sequence_moments M c₀ τ c)⁻¹, p, q] i.1 i.2
section
variable {τ : triplet_structure g} (h : τ ∈ symm_implies g) {c₁ : separating_model_data g M} {z : Fin g → ℂ} (v : Fin g → ℂ)
include h
theorem theta_quotient_has_deriv_at_point {s : ℂ} (h0 : diagonal_torus_element_root_group_frobenius M τ c₁ (z + s • v) ≠ 0) (e : separating_model_data g M) :
    HasDerivAt (fun s : ℂ => diagonal_torus_element_root_group_frobenius M τ e (z + s • v) / diagonal_torus_element_root_group_frobenius M τ c₁ (z + s • v)) (directional_log_derivative M τ c₁ (z + s • v) v e) s := by
  refine ((theta_differentiable_in_z h _ z v s).fun_div (theta_differentiable_in_z h _ z v s) h0).hasDerivAt.congr_deriv (Eq.symm ?_)
  simp only [directional_log_derivative, add_assoc, ← add_smul]
  exact (deriv_comp_const_add (fun s : ℂ => diagonal_torus_element_root_group_frobenius M τ e (z + s • v) / diagonal_torus_element_root_group_frobenius M τ c₁ (z + s • v)) s 0).trans (by rw [add_zero]; rfl)
theorem theta_quotient_has_deriv_at_zero (h0 : diagonal_torus_element_root_group_frobenius M τ c₁ z ≠ 0) (e : separating_model_data g M) :
    HasDerivAt (fun s : ℂ => diagonal_torus_element_root_group_frobenius M τ e (z + s • v) / diagonal_torus_element_root_group_frobenius M τ c₁ (z + s • v)) (directional_log_derivative M τ c₁ z v e) 0 := by
  simpa only [zero_smul, add_zero] using theta_quotient_has_deriv_at_point h v (s := 0) (z := z) (by rwa [zero_smul, add_zero]) e
theorem unit_eigenvalue_nonzero (h0 : diagonal_torus_element_root_group_frobenius M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), diagonal_torus_element_root_group_frobenius M τ c₁ (z + s • v) ≠ 0 :=
  (theta_differentiable_in_z h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
end

theorem theta_product_decomposition_even (h2 : 2 ∣ M) (h : 0 < M) (a b c d : separating_model_data g M) (e : ∀ i, 2 ∣ (vec_to_int a + vec_to_int b + vec_to_int d) i + vec_to_int c i) :
    ∃ (n : (fin_g_coproduct g → Fin 2) → ℕ) (p : (fin_g_coproduct g → Fin 2) → Fin 4 → separating_model_data g M), ∀ τ ∈ symm_implies g, ∀ z w,
      2 ^ g * (diagonal_torus_element_root_group_frobenius M τ a (z + w) * diagonal_torus_element_root_group_frobenius M τ b (z - w) * rational_theta_series M τ c * rational_theta_series M τ d) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (diagonal_torus_element_root_group_frobenius M τ (p η 0) z * diagonal_torus_element_root_group_frobenius M τ (p η 1) z * diagonal_torus_element_root_group_frobenius M τ (p η 2) w * diagonal_torus_element_root_group_frobenius M τ (p η 3) w) := by
  choose s hs using e
  obtain ⟨n, p, H⟩ := union_fourth_power h2 h (a := vec_to_int a) (b := vec_to_int b) (c := vec_to_int c) (d := vec_to_int d) (s := s) (funext fun i => by
    have := hs i; simp only [Pi.add_apply] at this ⊢; omega)
  refine ⟨n, p, fun τ hτ z w => ?_⟩
  have := H τ hτ (z + w) (z - w) 0 0 (-z) (by ring)
  rwa [scaled_theta_zero_z_eq, scaled_theta_zero_z_eq, zero_add, neg_neg, add_neg_cancel_comm, show -(z - w + -z) = w by ring] at this
theorem sum_k_n_le_F_R (h4 : 4 ∣ M) (h : 0 < M) (a b c d : separating_model_data g M) (e : ∀ i, 2 ∣ (vec_to_int a + vec_to_int b + vec_to_int d) i + vec_to_int c i) :
    ∃ (n : (fin_g_coproduct g → Fin 2) → ℕ) (p : (fin_g_coproduct g → Fin 2) → Fin 4 → separating_model_data g M), ∀ τ ∈ symm_implies g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (diagonal_torus_element_root_group_frobenius M τ (p η 0) z / A * (diagonal_torus_element_root_group_frobenius M τ (p η 1) z / A)) *
        (diagonal_torus_element_root_group_frobenius M τ (p η 2) w / B * (diagonal_torus_element_root_group_frobenius M τ (p η 3) w / B)) =
      2 ^ g * (diagonal_torus_element_root_group_frobenius M τ a (z + w) * diagonal_torus_element_root_group_frobenius M τ b (z - w) * rational_theta_series M τ c * rational_theta_series M τ d) / (A ^ 2 * B ^ 2) :=
  (theta_product_decomposition_even (.trans ⟨2, rfl⟩ h4) h a b c d e).imp fun n => .imp fun p H τ hτ z w A B => by
    rw [H τ hτ, Finset.sum_div]; exact Finset.sum_congr rfl fun η _ => by ring
theorem theta_proportionality (a b : separating_model_data g M) (i : fin_g_coproduct g) : 2 ∣ (vec_to_int a + vec_to_int a + vec_to_int b) i + vec_to_int b i := by simp only [Pi.add_apply]; omega

theorem directional_log_deriv_expansion (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (separating_model_data g M)) (c₀ c₁ : separating_model_data g M) :
    ∃ 𝒟 : separating_model_data g M → separating_model_data g M → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ, ∀ τ ∈ symm_implies g, {c | rational_theta_series M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, diagonal_torus_element_root_group_frobenius M τ c₁ z ≠ 0 → ∀ c, directional_log_derivative M τ c₁ z v c =
        ∑ b, aeval (evaluation_tuple_selector M τ c₀ y fun e => diagonal_torus_element_root_group_frobenius M τ e z / diagonal_torus_element_root_group_frobenius M τ c₁ z) (𝒟 c b) * directional_log_derivative M τ c₀ 0 v b := by
  by_cases! one_point_weighted_sum_probabilistic_independence_bounds : ∀ τ ∈ symm_implies g, {c | rational_theta_series M τ c = 0} ≠ Z
  · exact ⟨0, fun τ a b => (one_point_weighted_sum_probabilistic_independence_bounds τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  choose q q_bracket_bound pm_identity using fun c => zmod_char_group_homomorphism h4 h h₀ (vec_to_int c + vec_to_int c₁ + vec_to_int c₀)
  choose n p H using fun c => sum_k_n_le_F_R h4 h c c₁ (q c) c₀ (pm_identity c)
  obtain ⟨n', p', H'⟩ := sum_k_n_le_F_R h4 h c₁ c₁ c₀ c₀ (theta_proportionality _ _)
  let L : _ → _ → separating_model_data g M → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ := fun (n : (fin_g_coproduct g → Fin 2) → ℕ) (p : _ → Fin 4 → separating_model_data g M) =>
    linear_combination_of_evaluations (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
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

theorem kernel_subfield_transcendence_bound (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (separating_model_data g M)) (c₀ c₁ : separating_model_data g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ, ∀ τ ∈ symm_implies g, {c | rational_theta_series M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, diagonal_torus_element_root_group_frobenius M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => diagonal_torus_element_root_group_frobenius M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => diagonal_torus_element_root_group_frobenius M τ c₀ (0 + s • v)) 0 =
        aeval (evaluation_tuple_selector M τ c₀ (directional_log_derivative M τ c₀ 0 v) fun e => diagonal_torus_element_root_group_frobenius M τ e z / diagonal_torus_element_root_group_frobenius M τ c₁ z) W := by
  obtain ⟨𝒟, hD⟩ := directional_log_deriv_expansion h4 h Z c₀ c₀
  obtain ⟨n, p, H⟩ := sum_k_n_le_F_R h4 h c₁ c₁ c₀ c₀ (theta_proportionality _ _)
  let D : Option (Fin 4 × separating_model_data g M) → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × separating_model_data g M) → Option (Fin 4 × separating_model_data g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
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
