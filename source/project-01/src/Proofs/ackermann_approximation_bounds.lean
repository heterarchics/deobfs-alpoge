import Proofs.polynomial_growth_bounds_3

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds MvPolynomial
variable {g M : ℕ}

theorem descent_with_bound.mono {b b' : ℕ} (h : descent_with_bound g M b) (hb : b ≤ b') : descent_with_bound g M b' := fun τ k 𝔫 X h1 h2 h3 h4 h5 =>
  let ⟨τ₁, k₁, a, b, c, d⟩ := h τ k 𝔫 X h1 h2 h3 h4 h5
  ⟨τ₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)), c, fun N₁ e =>
    let ⟨N, nat_index_eq, pair_two_eq_add⟩ := d N₁ e; ⟨N, nat_index_eq, pair_two_eq_add.trans (Nat.pow_le_pow_right (by omega) hb)⟩⟩
theorem lie_lattice_approximation_property.mono {c C C' : ℝ} (h : lie_lattice_approximation_property g c C) (hC : C ≤ C') : lie_lattice_approximation_property g c C' := fun 𝔩 τ N h1 h2 h3 =>
  let ⟨v, nat_index_eq, pair_two_eq_add⟩ := h 𝔩 τ N h1 h2 h3; ⟨v, fun a b => (nat_index_eq a b).trans (by gcongr), pair_two_eq_add⟩

theorem height_bounded_by.mono {C C' : ℕ → ℕ → ℕ} {κ κ' : ℕ} (h : height_bounded_by g M C κ) (hC : ∀ δ e, C δ e ≤ C' δ e) (h1 : ∀ δ, 1 ≤ C' δ 1)
    (hκ : κ ≤ κ') : height_bounded_by g M C' κ' := fun Γ hΓ V hV => ⟨(h Γ hΓ V hV).1, fun δ D e K he hK hc => by
  obtain ⟨a, b, c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, _, k, -⟩ := hK
    exact le_trans Module.finrank_pos k
  have nat_index_eq : (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) ≤ C' δ e * (D : ℝ) ^ (1 / (e : ℝ)) := by gcongr; exact hC δ e
  have pair_two_eq_add : ((C δ 1 * D : ℝ)) ^ κ ≤ (C' δ 1 * D : ℝ) ^ κ' :=
    (by gcongr; exact hC δ 1 : _ ≤ (C' δ 1 * D : ℝ) ^ κ).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (h1 δ) hD) hκ)
  refine ⟨a, b.trans nat_index_eq, fun W hW => ?_⟩
  obtain ⟨d, S, s1, γ, 𝔥, s2, main_theorem_chain_2_main_implication_chains⟩ := c W hW
  refine ⟨fun x => ?_, S, s1, γ, 𝔥, s2, fun A hA => Submodule.span_mono ?_ (main_theorem_chain_2_main_implication_chains A hA)⟩
  · obtain ⟨e', P, p1, p2⟩ := d x
    exact ⟨e', P, p1.trans nat_index_eq, p2⟩
  · rintro B ⟨box_power, Z, box_scalar_multiple, card_le_two_pow_threshold⟩
    exact ⟨box_power, Z, box_scalar_multiple, fun i j => (card_le_two_pow_threshold i j).trans pair_two_eq_add⟩⟩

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

theorem product_bound_approximation_growth_bounds (n : ℕ) {x b₁ b₂ δ e : ℕ} (bounded_function_finset : growth_param_conditions x) (x1 : b₁ ≤ x) (C0prime_lower_bound : b₂ ≤ x) (n0_cubed_le_n : δ ≤ x) (delta_le_v0_times_2T : e ≤ x) :
    (iterated_power_tower_bounded_height_finiteness 3 b₁ * (iterated_power_tower_bounded_height_finiteness (n + 27) (δ + 1 + 16 * b₁ * e + b₂) + 1)) ^ 8 ≤ iterated_power_tower_bounded_height_finiteness (n + 40) x := by
  have parameter_y_at_least_one : iterated_power_tower_bounded_height_finiteness 3 b₁ ≤ iterated_power_tower_bounded_height_finiteness (n + 31) x := (mono_right_2 3 x1).trans (iterate_monotone_approximation_growth_bounds (by omega) x)
  have y2 : iterated_power_tower_bounded_height_finiteness (n + 27) (δ + 1 + 16 * b₁ * e + b₂) ≤ iterated_power_tower_bounded_height_finiteness (n + 31) x := by
    have : Le 4 x (δ + 1 + 16 * b₁ * e + b₂) :=
      Le.add (Le.add (Le.add (Le.le_of_le_R n0_cubed_le_n) Le.le_of_le_default) (Le.mul (Le.mul Le.le_of_le_default (Le.le_of_le_R x1)) (Le.le_of_le_R delta_le_v0_times_2T))) (Le.le_of_le_R C0prime_lower_bound)
    rw [show n + 31 = n + 27 + 4 from rfl, ← iterate_add_approximation_growth_bounds (n + 27) 4]
    exact mono_right_2 _ (this bounded_function_finset)
  have h_b_le_y := bounded_function_finset.iterated_power_tower_bounded_height_finiteness (n + 31)
  rw [show n + 40 = 9 + (n + 31) by ring, ← iterate_add_approximation_growth_bounds 9]
  generalize iterated_power_tower_bounded_height_finiteness (n + 31) x = y at *
  generalize iterated_power_tower_bounded_height_finiteness 3 b₁ = z at *
  generalize iterated_power_tower_bounded_height_finiteness (n + 27) _ = w at *
  have : Le 9 y ((z * (w + 1)) ^ 8) := Le.pow (Le.mul (Le.le_of_le_R parameter_y_at_least_one) (Le.add (Le.le_of_le_R y2) Le.le_of_le_default)) Le.le_of_le_default
  exact this h_b_le_y

theorem top (hq : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T) : final_contradiction := by
  intro good frame existence_of_bounded_coefficients_bounded_approximation_properti property_theta_series_analytic_framework matrix_product_identity_with_ratios homogeneous_independent_count_bound monoid_inequality_bound eqn ht cast_to_complex g M hM hd
  have gt_implies_trivial_gt := good g M hM hd
  generalize hb : E 20 M = b at gt_implies_trivial_gt
  have sc_iterate_predicate := gt_implies_trivial_gt.sigma_tendsto_at_top
  obtain ⟨e1, e2⟩ := monoid_inequality_bound g M b gt_implies_trivial_gt
  have lv : number_theoretic_transfer.growth_parameters g M := ⟨dvd_trans ⟨4, rfl⟩ gt_implies_trivial_gt.dvd, ⟨_, gt_implies_trivial_gt.fin_prod_embedding, hq g M hM⟩, gt_implies_trivial_gt.implies_4, _, e1⟩
  have h := ht g M _ lv ⟨gt_implies_trivial_gt.mono (E_geq_R_monotone_lower_bound 30 b), e1, (eqn g M b gt_implies_trivial_gt lv).mono (up le_rfl)⟩
  rw [E_add_cancel] at h
  have c := cast_to_complex g M _ (sc_iterate_predicate.E _) (T_lower_bound_via_x _ gt_implies_trivial_gt.g_le_b) hM (T_lower_bound_via_x _ gt_implies_trivial_gt.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_add_cancel] at c
  have lo := gt_implies_trivial_gt.low.trans gt_implies_trivial_gt.le.1
  have t := matrix_product_identity_with_ratios g M _ (T_lower_bound_via_x _ lo) (property_theta_series_analytic_framework g M b gt_implies_trivial_gt)
  rw [E_add_cancel] at t
  have germ_rep : (0 : ℝ) < N.subgroup_map g := by exact_mod_cast N.positivity_siegel_theta_bound_2 g
  have f := frame g M _ N.reduced_triangular_form_membership _ _ _ gt_implies_trivial_gt.fin_prod_embedding gt_implies_trivial_gt.implies_4 gt_implies_trivial_gt.as (le_trans (by norm_num) (sc_iterate_predicate.E _)) (T_lower_bound_via_x _ gt_implies_trivial_gt.le.1) (T_lower_bound_via_x _ gt_implies_trivial_gt.le.2)
    (one_div_pos.2 germ_rep) gt_implies_trivial_gt.red.1 gt_implies_trivial_gt.red.2.1 ((existence_of_bounded_coefficients_bounded_approximation_properti g _ b sc_iterate_predicate gt_implies_trivial_gt.g_le_b (one_div_pos.2 germ_rep)
      (by rw [one_div, inv_inv]; exact_mod_cast gt_implies_trivial_gt.red.2.2)).mono (le_E_up_real le_rfl)) c (homogeneous_independent_count_bound g M _ hM (T_lower_bound_via_x _ lo) t)
  have k : E 74 b ≤ sum_lo_sq_times M := by
    rw [← hb, E_add_cancel]
    exact (E_ackermann5_bound (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine f.mono (fun δ e => ?_) (fun δ => Nat.two_pow_pos _)
    (le_trans (hensel_derivative_val_one_factorization sc_iterate_predicate (Le.mul Le.le_of_le_default (Le.le_of_le_R le_rfl))) k)
  unfold product_finite_type
  generalize sum_lo_sq_times M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + e + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have C0prime_lower_bound : E (1 + 2) b ≤ δ + e + κ := (up le_rfl).trans x1
  have n0_cubed_le_n : δ ≤ δ + e + κ := by omega
  have delta_le_v0_times_2T : e ≤ δ + e + κ := by omega
  have bounded_function_finset : growth_param_conditions (δ + e + κ) := (sc_iterate_predicate.E _).mono x1
  exact product_bound_approximation_growth_bounds _ bounded_function_finset x1 C0prime_lower_bound n0_cubed_le_n delta_le_v0_times_2T

end approximation_growth_bounds
