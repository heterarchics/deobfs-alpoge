import Proofs.polynomial_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds MvPolynomial
variable {g M : ℕ}

theorem descent_with_bound.mono {b b' : ℕ} (h : descent_with_bound g M b) (hb : b ≤ b') : descent_with_bound g M b' := fun τ k 𝔫 X h1 h2 h3 h4 h5 =>
  let ⟨τ₁, k₁, a, b, c, d⟩ := h τ k 𝔫 X h1 h2 h3 h4 h5
  ⟨τ₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)), c, fun N₁ e =>
    let ⟨N, matrix_right_inverse, matrix_left_inverse⟩ := d N₁ e; ⟨N, matrix_right_inverse, matrix_left_inverse.trans (Nat.pow_le_pow_right (by omega) hb)⟩⟩
theorem lie_lattice_approximation_property.mono {c C C' : ℝ} (h : lie_lattice_approximation_property g c C) (hC : C ≤ C') : lie_lattice_approximation_property g c C' := fun 𝔩 τ N h1 h2 h3 =>
  let ⟨v, matrix_right_inverse, matrix_left_inverse⟩ := h 𝔩 τ N h1 h2 h3; ⟨v, fun a b => (matrix_right_inverse a b).trans (by gcongr), matrix_left_inverse⟩

theorem height_bounded_by.mono {C C' : ℕ → ℕ → ℕ} {κ κ' : ℕ} (h : height_bounded_by g M C κ) (hC : ∀ δ e, C δ e ≤ C' δ e) (h1 : ∀ δ, 1 ≤ C' δ 1)
    (hκ : κ ≤ κ') : height_bounded_by g M C' κ' := fun Γ hΓ V hV => ⟨(h Γ hΓ V hV).1, fun δ D e K he hK hc => by
  obtain ⟨a, b, c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, _, k, -⟩ := hK
    exact le_trans Module.finrank_pos k
  have matrix_right_inverse : (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) ≤ C' δ e * (D : ℝ) ^ (1 / (e : ℝ)) := by gcongr; exact hC δ e
  have matrix_left_inverse : ((C δ 1 * D : ℝ)) ^ κ ≤ (C' δ 1 * D : ℝ) ^ κ' :=
    (by gcongr; exact hC δ 1 : _ ≤ (C' δ 1 * D : ℝ) ^ κ).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (h1 δ) hD) hκ)
  refine ⟨a, b.trans matrix_right_inverse, fun W hW => ?_⟩
  obtain ⟨d, S, s1, γ, 𝔥, s2, cancellation_mod_three⟩ := c W hW
  refine ⟨fun x => ?_, S, s1, γ, 𝔥, s2, fun A hA => Submodule.span_mono ?_ (cancellation_mod_three A hA)⟩
  · obtain ⟨e', P, p1, p2⟩ := d x
    exact ⟨e', P, p1.trans matrix_right_inverse, p2⟩
  · rintro B ⟨bound_iterated, Z, k_leq_R_bound, card_le_two_pow_T⟩
    exact ⟨bound_iterated, Z, k_leq_R_bound, fun i j => (card_le_two_pow_T i j).trans matrix_left_inverse⟩⟩

theorem ackermann_upper_bound (k x : ℕ) : iterated_power_tower_bounded_height_finiteness k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, tower_succ_recurrence, pow_add]
    have h1 : 2 ^ iterated_power_tower_bounded_height_finiteness k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ iterated_power_tower_bounded_height_finiteness k x = z at h1 ⊢
    omega
theorem E_ackermann5_bound {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, E_succ_eq]
    refine (ackermann_upper_bound _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem product_bound_approximation_growth_bounds (n : ℕ) {x b₁ b₂ δ e : ℕ} (pair_set_bounded_dependence_structure : growth_param_conditions x) (x1 : b₁ ≤ x) (c0_prime_bound : b₂ ≤ x) (n0_times_c0_cubed_bound : δ ≤ x) (delta_le_v0_times_two_pow_T : e ≤ x) :
    (iterated_power_tower_bounded_height_finiteness 3 b₁ * (iterated_power_tower_bounded_height_finiteness (n + 27) (δ + 1 + 16 * b₁ * e + b₂) + 1)) ^ 8 ≤ iterated_power_tower_bounded_height_finiteness (n + 40) x := by
  have one_le_y_x : iterated_power_tower_bounded_height_finiteness 3 b₁ ≤ iterated_power_tower_bounded_height_finiteness (n + 31) x := (mono_right_2 3 x1).trans (iterated_op_monotone (by omega) x)
  have y2 : iterated_power_tower_bounded_height_finiteness (n + 27) (δ + 1 + 16 * b₁ * e + b₂) ≤ iterated_power_tower_bounded_height_finiteness (n + 31) x := by
    have : Le 4 x (δ + 1 + 16 * b₁ * e + b₂) :=
      Le.add (Le.add (Le.add (Le.le_of_le_R n0_times_c0_cubed_bound) Le.rational_num_bound) (Le.mul (Le.mul Le.rational_num_bound (Le.le_of_le_R x1)) (Le.le_of_le_R delta_le_v0_times_two_pow_T))) (Le.le_of_le_R c0_prime_bound)
    rw [show n + 31 = n + 27 + 4 from rfl, ← polynomial_ring_hom_composition (n + 27) 4]
    exact mono_right_2 _ (this pair_set_bounded_dependence_structure)
  have h_b_le_y := pair_set_bounded_dependence_structure.iterated_power_tower_bounded_height_finiteness (n + 31)
  rw [show n + 40 = 9 + (n + 31) by ring, ← polynomial_ring_hom_composition 9]
  generalize iterated_power_tower_bounded_height_finiteness (n + 31) x = y at *
  generalize iterated_power_tower_bounded_height_finiteness 3 b₁ = z at *
  generalize iterated_power_tower_bounded_height_finiteness (n + 27) _ = w at *
  have : Le 9 y ((z * (w + 1)) ^ 8) := Le.pow (Le.mul (Le.le_of_le_R one_le_y_x) (Le.add (Le.le_of_le_R y2) Le.rational_num_bound)) Le.rational_num_bound
  exact this h_b_le_y

theorem top (hq : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T) : goal_g := by
  intro good frame existence_of_bounded_coefficients_bounded_approximation_properties_3 property_theta_series_analytic_framework complex_analytic_bound finsupp_of_tuple modular_form_norm_estimates eqn ht cast_to_complex g M hM hd
  have h_mu_property := good g M hM hd
  generalize hb : E 20 M = b at h_mu_property
  have f_preserves_bound := h_mu_property.tower_one_lower_bound
  obtain ⟨e1, e2⟩ := modular_form_norm_estimates g M b h_mu_property
  have lv : number_theoretic_transfer.OpSubgroupStructure g M := ⟨dvd_trans ⟨4, rfl⟩ h_mu_property.dvd, ⟨_, h_mu_property.compatible_structure_canonical_family, hq g M hM⟩, h_mu_property.p_adic_main_theorem, _, e1⟩
  have h := ht g M _ lv ⟨h_mu_property.mono (E_geq_R_monotone_lower_bound 30 b), e1, (eqn g M b h_mu_property lv).mono (up le_rfl)⟩
  rw [E_add_cancel] at h
  have c := cast_to_complex g M _ (f_preserves_bound.E _) (le_R_implies_le_E _ h_mu_property.g_le_b) hM (le_R_implies_le_E _ h_mu_property.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_add_cancel] at c
  have lo := h_mu_property.low.trans h_mu_property.le.1
  have t := complex_analytic_bound g M _ (le_R_implies_le_E _ lo) (property_theta_series_analytic_framework g M b h_mu_property)
  rw [E_add_cancel] at t
  have ad_scaling_real_extended : (0 : ℝ) < N.truncated_composition_in_kernel g := by exact_mod_cast N.positivity_siegel_theta_bound_2 g
  have f := frame g M _ N.reduced_triangular_form_membership _ _ _ h_mu_property.compatible_structure_canonical_family h_mu_property.p_adic_main_theorem h_mu_property.as (le_trans (by norm_num) (f_preserves_bound.E _)) (le_R_implies_le_E _ h_mu_property.le.1) (le_R_implies_le_E _ h_mu_property.le.2)
    (one_div_pos.2 ad_scaling_real_extended) h_mu_property.red.1 h_mu_property.red.2.1 ((existence_of_bounded_coefficients_bounded_approximation_properties_3 g _ b f_preserves_bound h_mu_property.g_le_b (one_div_pos.2 ad_scaling_real_extended)
      (by rw [one_div, inv_inv]; exact_mod_cast h_mu_property.red.2.2)).mono (le_E_up_real le_rfl)) c (finsupp_of_tuple g M _ hM (le_R_implies_le_E _ lo) t)
  have k : E 74 b ≤ entropy_bound_function M := by
    rw [← hb, E_add_cancel]
    exact (E_ackermann5_bound (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine f.mono (fun δ e => ?_) (fun δ => Nat.two_pow_pos _)
    (le_trans (approximate_function f_preserves_bound (Le.mul Le.rational_num_bound (Le.le_of_le_R le_rfl))) k)
  unfold saturation_set
  generalize entropy_bound_function M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + e + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have c0_prime_bound : E (1 + 2) b ≤ δ + e + κ := (up le_rfl).trans x1
  have n0_times_c0_cubed_bound : δ ≤ δ + e + κ := by omega
  have delta_le_v0_times_two_pow_T : e ≤ δ + e + κ := by omega
  have pair_set_bounded_dependence_structure : growth_param_conditions (δ + e + κ) := (f_preserves_bound.E _).mono x1
  exact product_bound_approximation_growth_bounds _ pair_set_bounded_dependence_structure x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T

end approximation_growth_bounds
