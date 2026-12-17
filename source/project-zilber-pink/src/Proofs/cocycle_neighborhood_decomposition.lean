import Proofs.cocycle_weight_approximation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.growth_bounds_and_global_properties
open Metric Set almost_complex_lattice_automorphic.local_approximation_and_group_action
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : multiplicative_submultiplicative G X e d)

structure neighborhood_structure (η N : ℝ) : Prop where
  main_result_step_three : 4 ≤ S.c
  e_map_i_idempotent : e ≤ S.c
  hη : 1 ≤ S.c * η
  triangular_action_conditions : 0 ≤ N
  one : 1 ∈ S.N 0
  mul : ∀ r s, 0 ≤ r → r ≤ 1 → 0 ≤ s → ∀ u ∈ S.N r, ∀ v ∈ S.N s, u * v ∈ S.N (r + 2 * s)
  sec : ∀ s x, 0 ≤ s → s ≤ 1 → S.q S.y x ≤ s ^ 2 → ∃ g ∈ S.N (S.c * s), g • S.y = x
  matrix_conjugate : ∀ r, ∀ u ∈ S.N r, ∀ κ : G, κ • S.y = S.y → κ⁻¹ * u * κ ∈ S.N r
  is_evaluation_lift_propagation : ∀ (v : G → ℂ) ε, (∀ κ p : G, κ • S.y = S.y → p • S.y = S.y → κ⁻¹ * p ∈ S.N (S.c ^ 9)⁻¹ → ‖v p - v κ‖ ≤ ε) →
    ∀ p : G, p • S.y = S.y → ‖v p - v 1‖ ≤ N * ε
  surjectivity_alpha : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, S.B 0 (b 0) + S.B 1 (b 1) = a ∧ ∀ i, ‖b i‖ ≤ S.c * ‖a‖
  exponential_growth_bounds_4 : ∀ i b, ‖S.B i b‖ ≤ S.c * ‖b‖

theorem nat_poly_bound_growth_bound_predicates {c x : ℝ} (main_result_step_three : 4 ≤ c) (x0 : 0 ≤ x) {i j : ℕ} (h : i < j) : 4 * (c ^ i * x) ≤ c ^ j * x := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right main_result_step_three (by positivity)).trans ((pow_succ' c i).ge.trans
    (pow_le_pow_right₀ (by linarith) h))) x0
theorem co_exp_ad_eq_xi {ρ ε r : ℝ} (h0 : 0 < ρ) (hρ : S.c * S.c * (4 * ρ) ≤ 1) (height_zero_real : 0 ≤ r) (r1 : S.c * r ≤ ρ) (r2 : S.c * (S.c * r) ≤ ε * ρ)
    {u : G} (hu : u ∈ S.N r) (i : Fin 2) : ∀ a ∈ ball 0 ρ, S.c * S.q S.y (u • S.ψ i a) < 1 ∧
    ∀ b ∈ ball 0 ρ, ‖S.A (u • S.ψ i a) - S.A (u • S.ψ i b) - S.B i (a - b)‖ ≤ ε * ‖a - b‖ := by
  have c0 := S.c_i_nonzero
  have c1 := S.c1
  have h4 : S.c * (4 * ρ) ≤ 1 := by nlinarith [mul_pos c0 h0]
  have h5 : 4 * ρ ≤ 1 := by nlinarith
  have sub : ball (0 : Fin (d i) → ℂ) (3 * ρ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have H : ∀ a ∈ ball 0 (3 * ρ), S.c * S.q S.y (u • S.ψ i a) < 1 ∧ ‖S.A (u • S.ψ i a) - S.B i a‖ ≤ ε * ρ := fun a ha => by
    obtain ⟨-, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := S.h_ball_approximation i a (sub ha)
    have ackermann_bound_by_A := a_le_t_minus_invR_times_J_with_Q.trans_lt (mem_ball_zero_iff.1 ha)
    have iterate_ack_four_le_ack_six := S.evaluation_norm_bound r height_zero_real u hu _ (show S.q S.y (S.ψ i a) ≤ 1 by linarith)
    have a7 : S.c * S.q S.y (u • S.ψ i a) < 1 := by
      have := S.finite_tiling_existence S.y (S.ψ i a) (u • S.ψ i a) (by linarith)
      refine lt_of_lt_of_le ?_ hρ
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (this.trans_lt (mul_lt_mul_of_pos_left (by linarith) c0)) c0
    refine ⟨a7, a2 ▸ (S.minimizer_stability a7 ((mul_lt_mul_of_pos_left (by linarith) c0).trans_le h4)).trans ?_⟩
    rw [S.qs]; exact (mul_le_mul_of_nonneg_left iterate_ack_four_le_ack_six c0.le).trans r2
  refine fun a ha => ⟨(H a (ball_subset_ball (by linarith) ha)).1, fun b hb => ?_⟩
  have s2 : ball b (2 * ρ) ⊆ ball 0 (3 * ρ) := ball_subset_ball' (by linarith [mem_ball.1 hb])
  have := swap_flag (f := fun a => S.A (u • S.ψ i a) - S.B i a) (((S.hA u i).sub (S.B i).differentiableOn).mono (s2.trans sub))
    (fun x hx => (H x (s2 hx)).2) (z := a) (by
      rw [mem_ball] at *; linarith [dist_triangle_right a b 0])
  rw [show 2 * (ε * ρ) / (2 * ρ) = ε by field_simp] at this
  rw [map_sub]; convert this using 2; abel

variable {S} {η N : ℝ} (Q : neighborhood_structure S η N)
include Q
theorem neighborhood_structure.t_pow_r_eq : ∃ ρ > 0, ρ ≤ 1 ∧ S.c * S.c * (4 * ρ) ≤ 1 ∧ S.c ^ 3 * ρ = 1 := by
  have c0 := S.c_i_nonzero
  obtain ⟨ρ, h0, h⟩ : ∃ ρ > 0, S.c ^ 3 * ρ = 1 := ⟨(S.c ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  exact ⟨ρ, h0, by linarith [nat_poly_bound_growth_bound_predicates Q.main_result_step_three h0.le (show 0 < 3 by omega)], by linarith [nat_poly_bound_growth_bound_predicates Q.main_result_step_three h0.le (show 2 < 3 by omega)], h⟩
theorem neighborhood_structure.exists_g_properties {r : ℝ} (height_zero_real : 0 ≤ r) (z_sub_x_ne_zero : S.c ^ 8 * r ≤ 1) : ∀ u ∈ S.N r, ∀ v ∈ S.N r, ∃ x ∈ S.Λ 0, ∃ z ∈ S.Λ 1, u • x = v • z ∧
    S.q S.y (u • x) ≤ S.c ^ 4 * (S.q S.y (u • S.y) + S.q S.y (v • S.y)) := fun u mu v mv => by
  have c0 := S.c_i_nonzero
  have main_result_step_three := Q.main_result_step_three
  obtain ⟨ρ, h0, h1, h2, h3⟩ := Q.t_pow_r_eq
  have hr : S.c ^ 5 * r ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have p1 := nat_poly_bound_growth_bound_predicates main_result_step_three height_zero_real (show 1 < 3 by omega)
  have two_pow_le_ack_three := nat_poly_bound_growth_bound_predicates main_result_step_three height_zero_real (show 3 < 4 by omega)
  have pow_four_le_two_pow := nat_poly_bound_growth_bound_predicates main_result_step_three height_zero_real (show 4 < 5 by omega)
  have p0 := mul_nonneg c0.le height_zero_real
  have h := fun u (m : u ∈ S.N r) => co_exp_ad_eq_xi S (ε := S.c⁻¹ / 4) h0 h2 height_zero_real (by linarith) (by
    rw [div_mul_eq_mul_div, le_div_iff₀ four_pos, le_inv_mul_iff₀ c0]; linarith) m
  choose b hb hb' using Q.surjectivity_alpha
  obtain ⟨R, hR⟩ : ∃ R : ((S.B 0).coprod (-S.B 1)).NonlinearRightInverse, (R.nnnorm : ℝ) = S.c :=
    ⟨⟨fun a => (b a 0, -b a 1), ⟨S.c, c0.le⟩, fun a => norm_prod_le_iff.2 ⟨hb' a 0, (norm_neg _).trans_le (hb' a 1)⟩,
      fun a => by simpa using hb a⟩, rfl⟩
  have hu := h u mu
  have boolean_component_weight := h v mv
  have hu' := S.neighborhood_quasi_metric_bound height_zero_real mu
  have hv' := S.neighborhood_quasi_metric_bound height_zero_real mv
  have m : ∀ p : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ), p ∈ ball 0 ρ → p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ := fun p hp => by
    simp only [mem_ball_zero_iff] at *
    exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩
  have ap : ApproximatesLinearOn (fun p => S.A (u • S.ψ 0 p.1) - S.A (v • S.ψ 1 p.2)) ((S.B 0).coprod (-S.B 1)) (ball 0 ρ)
      (R.nnnorm⁻¹ / 2) := fun p hp p' hp' => by
    have a := ((hu 0 _ (m p hp).1).2 _ (m p' hp').1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p - p')) (by positivity))
    have b := ((boolean_component_weight 1 _ (m p hp).2).2 _ (m p' hp').2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - p')) (by positivity))
    refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le a b).trans (le_of_eq ?_))
    · congr 1; simp; abel
    · push_cast; rw [hR]; ring
  have q_bracket_bound := S.q0 S.y (u • S.y)
  have pm_identity := S.q0 S.y (v • S.y)
  obtain ⟨s, hs⟩ : ∃ s, s = S.q S.y (u • S.y) + S.q S.y (v • S.y) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith
  have sub : closedBall (0 : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ)) (2 * S.c * S.c * s) ⊆ ball 0 ρ := closedBall_subset_ball (by
    linarith [mul_le_mul_of_nonneg_left (show s ≤ 2 * (S.c * r) by linarith) (show 0 ≤ 2 * S.c * S.c by positivity)])
  obtain ⟨p, hp, e⟩ := ap.surjOn_closedBall_of_nonlinearRightInverse R (by positivity) sub (show (0 : Fin e → ℂ) ∈ _ by
    have a := (hu 0 0 (mem_ball_self h0)).1
    have b := (boolean_component_weight 1 0 (mem_ball_self h0)).1
    rw [mem_closedBall, dist_zero_left]
    refine (norm_sub_le_of_le (S.coordinate_norm_bound_cocycle_weight_and_analytic_approximation a) (S.coordinate_norm_bound_cocycle_weight_and_analytic_approximation b)).trans (le_of_eq ?_)
    rw [S.combined_map_first_component, S.combined_map_first_component, hs]; push_cast; rw [hR]; field_simp; ring)
  obtain ⟨p1', p2⟩ := m p (sub hp)
  obtain ⟨a1, -, -, a_le_t_minus_invR_times_J_with_Q⟩ := S.h_ball_approximation 0 _ (ball_subset_ball h1 p1')
  refine ⟨_, a1, _, (S.h_ball_approximation 1 _ (ball_subset_ball h1 p2)).1, ?_, ?_⟩
  · rw [← (S.action_preserves_membership (hu 0 _ p1').1).2, ← (S.action_preserves_membership (boolean_component_weight 1 _ p2).1).2, sub_eq_zero.1 e]
  · refine (S.finite_tiling_existence _ (u • S.y) _ (by linarith)).trans ?_
    rw [S.adjusted_quadratic_form, ← hs, pow_succ', mul_assoc]
    have := a_le_t_minus_invR_times_J_with_Q.trans ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp))
    exact mul_le_mul_of_nonneg_left (by linarith [nat_poly_bound_growth_bound_predicates main_result_step_three s0 (show 0 < 2 by omega), nat_poly_bound_growth_bound_predicates main_result_step_three s0 (show 2 < 3 by omega)]) c0.le

variable {Ω : Set X} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {period_domain_seminorm_axiom_bundle : ι → G → Prop} {f : ι → X → ℂ}
theorem neighborhood_structure.prod_pow_units {r ρ ε : ℝ} (h0 : 0 ≤ r) (h1 : S.c * r ≤ ρ) (h2 : S.c ^ 20 * ρ ≤ 1) (W : S.analytic_continuation_data Ω η r s L period_domain_seminorm_axiom_bundle f) (hy : S.y ∈ Ω) (e0 : 0 ≤ ε)
    (ho : ∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ S.c ^ 6 * ρ → S.q S.y z ≤ S.c ^ 6 * ρ → ‖f a z - f a x‖ ≤ ε) :
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * ε := by
  have c0 := S.c_i_nonzero
  have main_result_step_three := Q.main_result_step_three
  have hN := Q.is_evaluation_lift_propagation
  obtain ⟨r₁, height_zero_real, r1⟩ : ∃ r₁ > 0, S.c ^ 9 * r₁ = 1 := ⟨(S.c ^ 9)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  rw [inv_eq_of_mul_eq_one_right r1] at hN
  have reduction_coordinate_height_dichotomy : r ≤ ρ := by nlinarith
  have product_triple_homomorphism := h0.trans reduction_coordinate_height_dichotomy
  have kappa_injective := nat_poly_bound_growth_bound_predicates main_result_step_three height_zero_real.le (show 0 < 1 by omega)
  have matrix_right_inverse := nat_poly_bound_growth_bound_predicates main_result_step_three height_zero_real.le (show 1 < 8 by omega)
  have matrix_left_inverse := nat_poly_bound_growth_bound_predicates main_result_step_three height_zero_real.le (show 8 < 9 by omega)
  have p_adic_prime_nonzero := nat_poly_bound_growth_bound_predicates main_result_step_three product_triple_homomorphism (show 0 < 4 by omega)
  have l1 := nat_poly_bound_growth_bound_predicates main_result_step_three product_triple_homomorphism (show 4 < 5 by omega)
  have choice_q_H_pi_bound := nat_poly_bound_growth_bound_predicates main_result_step_three product_triple_homomorphism (show 5 < 6 by omega)
  have m_divisible_by_three := nat_poly_bound_growth_bound_predicates main_result_step_three product_triple_homomorphism (show 6 < 9 by omega)
  have choice_cp_log_q_bound := nat_poly_bound_growth_bound_predicates main_result_step_three product_triple_homomorphism (show 9 < 20 by omega)
  have hT := Q.exists_g_properties (r := r₁ + 2 * r₁) (by positivity) (by linarith)
  have hη : r₁ + 2 * r₁ ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h5 : 2 * (S.c ^ 4 * ρ) ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h3 : ρ ≤ r₁ := le_of_mul_le_mul_left (show S.c ^ 9 * _ ≤ S.c ^ 9 * _ by linarith) (by positivity)
  have eval_subst_valuation : ∀ κ : G, κ⁻¹ * κ ∈ S.N r₁ := fun κ => (inv_mul_cancel κ).symm ▸ S.nm height_zero_real.le Q.one
  have hV := Q.mul r₁ r₁ height_zero_real.le (by linarith) height_zero_real.le
  have h7 : ρ ≤ S.c ^ 6 * ρ := by linarith
  have h_quadratic_form_invariance : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.adjusted_quadratic_form κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ S.N (r₁ + 2 * r₁) ∧ period_domain_seminorm_axiom_bundle a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨a1, a3, a_le_t_minus_invR_times_J_with_Q⟩ ⟨bound_iterated, card_le_two_pow_T, block_matrix_assembly⟩ property_B_monotone_in_R block_extract_lower_right => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ bound_iterated
    simp only [mul_smul, smul_left_cancel_iff, h_quadratic_form_invariance κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' := hq.trans (mul_le_mul_of_nonneg_left (add_le_add a_le_t_minus_invR_times_J_with_Q block_matrix_assembly) (by positivity))
    obtain ⟨w, ⟨w_of_EE_identity, w_of_WEx_identity⟩, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := W.fixed_point_approximation_with_spectral_bound κ (hκ.symm ▸ hy) a b property_B_monotone_in_R block_extract_lower_right _ (S.nm hη a1) _ (S.nm hη bound_iterated) (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (property_B_monotone_in_R ▸ hx), e ▸ (W.fr b g' card_le_two_pow_T z).2 (block_extract_lower_right ▸ hz)⟩
      (by rw [hκ]; linarith)
    have h_val_eq_max : S.q S.y w ≤ S.c ^ 6 * ρ := (S.finite_tiling_existence _ (g • x) _ (by linarith)).trans (by
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w w_of_EE_identity _ (W.scaled_y0 a3) h_val_eq_max (a_le_t_minus_invR_times_J_with_Q.trans h7)
    have double_submodule_via_product := ho b _ (W.scaled_y0 card_le_two_pow_T) w w_of_WEx_identity (block_matrix_assembly.trans h7) h_val_eq_max
    rw [← W_Ex_zero_if_EE_eigen] at double_submodule_via_product
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ S.N r₁ → P κ a g := fun p hp i => by
    obtain ⟨a, property_B_monotone_in_R, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, property_B_monotone_in_R, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (S.nm (reduction_coordinate_height_dichotomy.trans h3) hu), fa, by
      rw [mul_smul, h_quadratic_form_invariance p hp]; exact (S.neighborhood_quasi_metric_bound h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with property_B_monotone_in_R | property_B_monotone_in_R <;> rcases two (s b) with block_extract_lower_right | block_extract_lower_right
    · obtain ⟨o, u, group_span_via_action, h⟩ := H0 κ hκ 1
      have h := h κ (eval_subst_valuation κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h property_B_monotone_in_R group_span_via_action,
        H1 κ hκ _ _ _ _ hb h block_extract_lower_right group_span_via_action, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb property_B_monotone_in_R block_extract_lower_right]
    · linarith [H1 κ hκ _ _ _ _ hb ha block_extract_lower_right property_B_monotone_in_R, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, group_span_via_action, h⟩ := H0 κ hκ 0
      have h := h κ (eval_subst_valuation κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha group_span_via_action property_B_monotone_in_R,
        H1 κ hκ _ _ _ _ h hb group_span_via_action block_extract_lower_right, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  have : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have ideal_generation_bounds : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨g', m, e⟩ := Q.sec (r₁ / S.c) _ (by positivity) ((div_le_one c0).2 (by linarith)) (hq.trans (by
      rw [div_pow, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left (a := (S.c ^ 9) ^ 2) ?_ (by positivity)
      rw [← mul_pow, r1]; linarith))
    have hκ : (g'⁻¹ * g) • S.y = S.y := by rw [mul_smul, ← e, inv_smul_smul]
    have h := Q.matrix_conjugate _ _ m _ hκ
    rw [mul_div_cancel₀ _ c0.ne', mul_assoc, mul_inv_cancel_left] at h
    generalize g'⁻¹ * g = κ at h hκ
    have u1 := H2 κ hκ a g _ _ ⟨S.nm (by linarith) h, hg, hq⟩ (hu κ hκ κ (eval_subst_valuation κ))
    have double_submodule_via_product := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (fun κ p hκ hp m =>
      H2 κ hκ _ _ _ _ (hu p hp κ m) (hu κ hκ κ (eval_subst_valuation κ))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz q_bracket_bound pm_identity
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), ideal_generation_bounds a x hx q_bracket_bound, ideal_generation_bounds b z hz pm_identity,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem neighborhood_structure.lipschitz_approximation_2 {δ τ : ℝ} (t0 : 0 < τ) (s1 : S.c ^ 9 * δ < 1) (t1 : S.c * τ ≤ δ) (t2 : S.c ^ 20 * τ ≤ 1)
    (W : S.analytic_continuation_data Ω η (τ ^ 2) s L period_domain_seminorm_axiom_bundle f) : ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) :=
    fun p hp hb a b x hx z hz q_bracket_bound pm_identity => by
  have c0 := S.c_i_nonzero
  have main_result_step_three := Q.main_result_step_three
  have d0 := (mul_pos c0 t0).trans_le t1
  have sum_bounded_by_next_growth := nat_poly_bound_growth_bound_predicates main_result_step_three t0.le (show 0 < 20 by omega)
  have d1 := nat_poly_bound_growth_bound_predicates main_result_step_three d0.le (show 0 < 6 by omega)
  have d2 := nat_poly_bound_growth_bound_predicates main_result_step_three d0.le (show 6 < 9 by omega)
  have d3 := nat_poly_bound_growth_bound_predicates main_result_step_three (mul_pos d0 t0).le (show 8 < 9 by omega)
  have D4_vec_mul_injective : 0 ≤ S.c ^ 8 * (δ * τ) := by positivity
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : S.c ^ 6 * (δ * τ) ≤ τ := by rw [← mul_assoc]; exact mul_le_of_le_one_left t0.le (by linarith)
  have := Q.prod_pow_units (ρ := δ * τ) (ε := 2 * (S.c ^ 9 * δ)) (sq_nonneg τ) (by nlinarith) ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    t0.le (by linarith)) (by positivity)).trans t2) (W.map_submodule_by_linear g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz q_bracket_bound pm_identity => by
      simp only [Pi.one_apply, mul_one]
      refine W.orbit_set_def hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.finite_tiling_existence _ (g • x) _ (by rw [S.adjusted_quadratic_form]; linarith)).trans ?_)) ?_
      · rw [S.adjusted_quadratic_form]; nlinarith
      · have := S.finite_tiling_existence x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        rw [S.adjusted_quadratic_form]
        linarith [mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (add_le_add q_bracket_bound pm_identity) c0.le)) c0.le])
    a b x hx z hz (S.adjusted_quadratic_form g _ _ ▸ q_bracket_bound) (S.adjusted_quadratic_form g _ _ ▸ pm_identity)
  simpa using this

theorem neighborhood_structure.linear_combination_of_evaluations : ∃ (m : ℕ) (i : Fin m → Fin 2) (b : ∀ j, Fin (d (i j)) → ℂ) (T : (Fin m → ℂ) →L[ℂ] (Fin e → ℂ))
    (T' : (Fin e → ℂ) →L[ℂ] (Fin m → ℂ)), e * 2 = m ∧ (∀ a, T (T' a) = a ∧ ‖T' a‖ ≤ ‖a‖) ∧ (∀ w, ‖T w‖ ≤ S.c ^ 4 * ‖w‖) ∧
    ∀ j, ‖b j‖ ≤ S.c ^ 4 ∧ T (Pi.single j 1) = S.B (i j) (b j) := by
  have c0 := S.c_i_nonzero
  choose b hb hb' using Q.surjectivity_alpha
  let E := (finProdFinEquiv : Fin e × Fin 2 ≃ _)
  let b' := fun j => b (Pi.single (E.symm j).1 1) (E.symm j).2
  let T : (Fin (e * 2) → ℂ) →L[ℂ] (Fin e → ℂ) := ∑ j, (ContinuousLinearMap.proj j).smulRight (S.B (E.symm j).2 (b' j))
  have hT : ∀ w, T w = ∑ j, w j • S.B (E.symm j).2 (b' j) := fun w => by simp [T]
  have n : ∀ j, ‖b' j‖ ≤ S.c := fun j => (hb' _ _).trans_eq (by rw [Pi.norm_single, norm_one, mul_one])
  refine ⟨_, fun j => (E.symm j).2, b', T, ContinuousLinearMap.pi fun j => .proj (E.symm j).1, rfl, fun a => ⟨?_, ?_⟩, fun w => ?_,
    fun j => ⟨(n j).trans (le_self_pow₀ S.c1 four_ne_zero), ?_⟩⟩
  · rw [hT]
    refine (E.symm.sum_comp fun p => a p.1 • S.B p.2 (b (Pi.single p.1 1) p.2)).trans ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← smul_add, hb]
    exact (pi_eq_sum_univ' a).symm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm a _
  · rw [hT]
    refine (norm_sum_le_of_le _ fun j _ => (norm_smul _ _).trans_le (mul_le_mul (norm_le_pi_norm w j) ((Q.exponential_growth_bounds_4 _ _).trans
      (mul_le_mul_of_nonneg_left (n j) c0.le)) (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
    linarith [mul_le_mul_of_nonneg_right Q.e_map_i_idempotent (show 0 ≤ S.c ^ 2 * ‖w‖ by positivity), nat_poly_bound_growth_bound_predicates Q.main_result_step_three (norm_nonneg w) (show 3 < 4 by omega),
      show 0 ≤ S.c ^ 3 * ‖w‖ by positivity]
  · rw [hT, Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

omit Q in
def low_rank_approximability : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
variable (ap : low_rank_approximability) {R B σ δ τ : ℝ} (bad_reduction_condition : 1 ≤ R) (hB : B = S.c * R * (S.c ^ 4 * 2)) (s0 : 0 < σ) (hδ : δ = S.c ^ 8 * σ * B)
  (s1 : S.c ^ 9 * δ < 1) (t0 : 0 < τ) (t1 : B * τ ≤ σ ^ 2) (W : S.analytic_continuation_data Ω η (τ ^ 2) s L period_domain_seminorm_axiom_bundle f)
include bad_reduction_condition hB s0 hδ s1 t0 t1
theorem neighborhood_structure.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension : S.c * R ≤ B ∧ 1 ≤ B ∧ R ≤ B ∧ S.c ^ 8 * σ ≤ δ ∧ S.c ^ 17 * σ < 1 ∧ B * τ ≤ σ ∧ τ ≤ B * τ := by
  have c0 := S.c_i_nonzero
  have a : R ≤ S.c * R := le_mul_of_one_le_left (by linarith) S.c1
  have b : S.c * R ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) (by linarith [one_le_pow₀ S.c1 (n := 4)])
  have c : S.c ^ 8 * σ ≤ δ := hδ ▸ le_mul_of_one_le_right (by positivity) (by linarith)
  have d : S.c ^ 17 * σ < 1 := by linarith [mul_le_mul_of_nonneg_left c (show 0 ≤ S.c ^ 9 by positivity)]
  exact ⟨b, by linarith, a.trans b, c, d, t1.trans (pow_le_of_le_one s0.le (by linarith [nat_poly_bound_growth_bound_predicates Q.main_result_step_three s0.le (show 0 < 17 by omega)])
    two_ne_zero), le_mul_of_one_le_left t0.le (by linarith)⟩
theorem neighborhood_structure.composite_natural_number_bound_bounded_type_annihilators {ρ : ℝ} (product_triple_le : ρ ≤ 1) (h_rho_properties : S.c ^ 3 * ρ = 1) : (0 < δ ∧ δ ≤ 2 * S.c ∧ B * τ < ρ ∧ σ ≤ 1 ∧ S.c * σ ≤ 1) ∧
    (S.c * σ + 2 * τ ^ 2 ≤ 2 * (S.c * σ) ∧ S.c * (B * τ) < 1 ∧ S.c * R * τ < 1 ∧ S.c ^ 2 * τ ≤ δ / 2) ∧ S.c * τ ≤ δ ∧
    S.c ^ 20 * τ ≤ 1 ∧ S.c * (2 * (S.c * σ)) ≤ ρ ∧ S.c * (S.c * (2 * (S.c * σ))) ≤ S.c ^ 8 * σ / 2 * ρ := by
  have c0 := S.c_i_nonzero
  have main_result_step_three := Q.main_result_step_three
  obtain ⟨a1, a2, -, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := Q.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension bad_reduction_condition hB s0 hδ s1 t0 t1
  have kappa_injective := nat_poly_bound_growth_bound_predicates main_result_step_three s0.le (show 0 < 1 by omega)
  have matrix_right_inverse := nat_poly_bound_growth_bound_predicates main_result_step_three s0.le (show 1 < 2 by omega)
  have matrix_left_inverse := nat_poly_bound_growth_bound_predicates main_result_step_three s0.le (show 2 < 3 by omega)
  have unit_shift_lemma := nat_poly_bound_growth_bound_predicates main_result_step_three s0.le (show 3 < 5 by omega)
  have K_difference_in_span := nat_poly_bound_growth_bound_predicates main_result_step_three s0.le (show 5 < 6 by omega)
  have bounded_isotropic_set_cardinality := nat_poly_bound_growth_bound_predicates main_result_step_three s0.le (show 6 < 8 by omega)
  have ackermann_8_realization := nat_poly_bound_growth_bound_predicates main_result_step_three s0.le (show 8 < 17 by omega)
  have ackermann_7_realization : S.c ^ 3 * σ ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have d0 : 0 < δ := by linarith
  have d1 := nat_poly_bound_growth_bound_predicates main_result_step_three d0.le (show 0 < 9 by omega)
  have t2 : B * τ < ρ := by linarith
  have sum_bounded_by_next_growth : τ ^ 2 ≤ τ := pow_le_of_le_one t0.le (by linarith) two_ne_zero
  have implies_four_properties := mul_le_mul_of_nonneg_left (iterate_ack_four_le_ack_six.trans ackermann_bound_by_A) (show 0 ≤ S.c ^ 2 by positivity)
  have implies_conjunction_of_properties := mul_le_mul_of_nonneg_left ackermann_bound_by_A c0.le
  have roundtrip : S.c * R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a1 t0.le]
  have t8 := mul_le_mul_of_nonneg_left (iterate_ack_four_le_ack_six.trans t1) (show 0 ≤ S.c ^ 20 by positivity)
  have t9 := mul_le_one₀ a_le_t_minus_invR_times_J_with_Q.le (show 0 ≤ S.c ^ 3 * σ by positivity) (ackermann_7_realization.trans product_triple_le)
  exact ⟨⟨d0, by linarith, t2, by linarith, by linarith⟩, ⟨by linarith, by linarith, roundtrip, by linarith⟩,
    by linarith [mul_le_mul_of_nonneg_left iterate_ack_four_le_ack_six c0.le], by linarith, by linarith,
    by linarith [congrArg (S.c ^ 5 * σ * ·) h_rho_properties]⟩
include ap W
theorem neighborhood_structure.unit_avoidance_subset (sym_implies : ∀ x, S.q S.y x ≤ 1 → x ∈ Ω) (hf : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ S.c * (B + 2 * S.c) * τ → ‖f a x‖ ≤ 1) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ z, S.q S.y z < R * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ →
      ‖f a x - φ (S.A z)‖ ≤ (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) := by
  have c0 := S.c_i_nonzero
  have main_result_step_three := Q.main_result_step_three
  have triangular_action_conditions := Q.triangular_action_conditions
  obtain ⟨m, i, b, T, T', hm, hT, z_j_not_in_T, hb⟩ := Q.linear_combination_of_evaluations
  obtain ⟨ρ, product_triple_homomorphism, product_triple_le, rho_eq_s_on_G2, h_rho_properties⟩ := Q.t_pow_r_eq
  obtain ⟨⟨d0, d1, t2, a1, a2⟩, ⟨a3, implies_conjunction_of_properties, roundtrip, implies_four_properties⟩, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := Q.composite_natural_number_bound_bounded_type_annihilators bad_reduction_condition hB s0 hδ s1 t0 t1 product_triple_le h_rho_properties
  have ho := Q.lipschitz_approximation_2 t0 s1 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A W
  rw [hm]
  have omega_ne_zero_x : 0 < (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) := by positivity
  generalize (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) = ω at ho omega_ne_zero_x
  have hV := fun u (m : u ∈ S.N (2 * (S.c * σ))) => co_exp_ad_eq_xi S product_triple_homomorphism rho_eq_s_on_G2 (by positivity) iterate_ack_four_le_ack_six a7 m
  have h_beta_3 : 0 ≤ S.c ^ 4 := by positivity
  clear a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 rho_eq_s_on_G2 h_rho_properties s1
  generalize S.c ^ 4 = β at hB z_j_not_in_T hb h_beta_3
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ‖κ‖ = S.c * R * τ := ⟨(S.c * R * τ : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have n_drop_first_var : 0 < ‖κ‖ := by rw [hκ]; positivity
  have finite_intersection_property : ∀ x : ℝ, x ≤ β * 2 → ‖κ‖ * x ≤ B * τ := fun x h => (mul_le_mul_of_nonneg_left h n_drop_first_var.le).trans (le_of_eq (by
    rw [hκ, hB]; ring))
  have hp : ∀ w ∈ ball 0 2, κ • T w ∈ ball 0 1 ∧ S.q S.y (S.χ (κ • T w)) ≤ B * τ := fun w hw => by
    have n : ‖κ • T w‖ ≤ B * τ := norm_smul κ (T w) ▸ finite_intersection_property _ ((z_j_not_in_T w).trans (by gcongr; exact (mem_ball_zero_iff.1 hw).le))
    have h := mem_ball_zero_iff.2 (show ‖κ • T w‖ < 1 by linarith)
    exact ⟨h, (S.chart_distance_bound h).trans n⟩
  have boolean_component_weight : ∀ z, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ (S.q S.y z ≤ B * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ → ‖f a x - v‖ ≤ ω) := fun z => by
    by_cases h : S.q S.y z ≤ B * τ ∧ ∃ a, ∃ x ∈ L a, S.q z x ≤ δ * τ
    · obtain ⟨h, a, x, hx, hq⟩ := h
      have fin2_to_int_embedding : ∀ a, ∀ x ∈ L a, S.q z x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1 := fun a x hx hq => hf a x hx
        ((S.finite_tiling_existence _ z _ (by linarith)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le))
      exact ⟨f a x, fin2_to_int_embedding a x hx (hq.trans (mul_le_mul_of_nonneg_right d1 t0.le)), fun _ a' x' hx' hq' =>
        ho z (sym_implies z (by linarith)) fin2_to_int_embedding a' a x' hx' x hx hq' hq⟩
    · exact ⟨0, by simp, fun h1 a x hx hq => (h ⟨h1, a, x, hx, hq⟩).elim⟩
  choose val v1 v2 using boolean_component_weight
  obtain ⟨Φ, hΦ, diagonalize_cover_result⟩ := ap _ ω (fun w => val (S.χ (κ • T w))) (fun w => v1 _) (fun w hw j => by
    obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := hp _ (product_update_split hw j (mem_ball_self two_pos))
    obtain ⟨g, hg, e⟩ := Q.sec σ _ s0.le a1 (w_of_WEx_identity.trans t1)
    obtain ⟨a, property_B_monotone_in_R, u, hu, fa⟩ := W.den g (sym_implies _ (by rw [e]; linarith)) (i j)
    have mv := hV _ (S.nm a3 (Q.mul _ _ (by positivity) a2 (sq_nonneg τ) g hg u hu)) (i j)
    have nb : ∀ t ∈ ball (0 : ℂ) 2, ‖t • κ • b j‖ ≤ B * τ := fun t ht => by
      rw [smul_comm, norm_smul, norm_smul, mul_comm ‖t‖]
      exact finite_intersection_property _ (mul_le_mul (hb j).1 (mem_ball_zero_iff.1 ht).le (norm_nonneg _) h_beta_3)
    have graded_alg_hom_iterated : ∀ t ∈ ball (0 : ℂ) 2, t • κ • b j ∈ ball 0 ρ := fun t ht => mem_ball_zero_iff.2 ((nb t ht).trans_lt t2)
    refine ⟨_, (W.jet_implies a (g * u) (i j)).comp (f := fun t : ℂ => t • κ • b j) (by fun_prop)
      fun t ht => ball_subset_ball product_triple_le (graded_alg_hom_iterated t ht), fun t ht => ?_⟩
    obtain ⟨m1, double_poly_map⟩ := mv _ (graded_alg_hom_iterated t ht)
    obtain ⟨p1, p2⟩ := hp _ (product_update_split hw j ht)
    rw [norm_sub_rev]
    refine v2 _ p2 a _ ((W.fr a _ fa _).2 (by rw [property_B_monotone_in_R]; exact (S.h_ball_approximation _ _ (ball_subset_ball product_triple_le (graded_alg_hom_iterated t ht))).1)) ?_
    have ad_J_is_idempotent_cubed := double_poly_map 0 (mem_ball_self product_triple_homomorphism)
    have galois_division_valuation := S.minimizer_stability (mv 0 (mem_ball_self product_triple_homomorphism)).1 (z := g • S.y) (by rw [e]; linarith [mul_le_mul_of_nonneg_left w_of_WEx_identity c0.le])
    have transfer_integral_closure := S.neighborhood_quasi_metric_bound (sq_nonneg τ) hu
    rw [S.combined_map_first_component] at ad_J_is_idempotent_cubed galois_division_valuation
    rw [sub_zero] at ad_J_is_idempotent_cubed
    rw [show S.q ((g * u) • S.y) (g • S.y) = S.q S.y (u • S.y) by rw [mul_smul, S.adjusted_quadratic_form, S.qs], e, (S.h_mult_submult _ w_of_EE_identity).1] at galois_division_valuation
    have galois_analytic_div : S.c ^ 8 * σ / 2 * ‖t • κ • b j‖ ≤ δ / 2 * τ :=
      (mul_le_mul_of_nonneg_left (nb t ht) (by positivity)).trans (le_of_eq (by rw [hδ]; ring))
    have e2 : Function.update w j t = Function.update w j 0 + t • Pi.single j 1 := by
      ext k
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    rw [← (S.action_preserves_membership m1).2]
    refine ((S.h_mult_submult _ p1).2 _ (S.action_preserves_membership m1).1).2.trans ?_
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) ((norm_add_le_of_le ad_J_is_idempotent_cubed galois_division_valuation).trans (by
      linarith [mul_le_mul_of_nonneg_left transfer_integral_closure c0.le, mul_le_mul_of_nonneg_right implies_four_properties t0.le]))
    rw [e2, map_add, map_smul, map_smul, map_smul, (hb j).2, smul_add, smul_comm κ t]
    congr 1; abel) omega_ne_zero_x
  have hw : ∀ z, S.q S.y z < R * τ → κ⁻¹ • T' (S.A z) ∈ ball 0 1 ∧ S.χ (κ • T (κ⁻¹ • T' (S.A z))) = z := fun z hz => by
    have h : S.c * S.q S.y z < S.c * R * τ := by linarith [mul_lt_mul_of_pos_left hz c0]
    refine ⟨?_, by rw [map_smul, smul_inv_smul₀ (norm_pos_iff.1 n_drop_first_var), (hT _).1, (S.action_preserves_membership (h.trans roundtrip)).2]⟩
    rw [mem_ball_zero_iff, norm_smul, norm_inv, inv_mul_lt_one₀ n_drop_first_var, hκ]
    exact ((hT _).2.trans (S.coordinate_norm_bound_cocycle_weight_and_analytic_approximation (h.trans roundtrip))).trans_lt h
  refine ⟨fun ξ => Φ (κ⁻¹ • T' ξ), hΦ.comp (f := fun ξ => κ⁻¹ • T' ξ) (by fun_prop) (by
    rintro _ ⟨z, hz, rfl⟩; exact (hw z hz).1), fun z hz a x hx hq => ?_⟩
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := hw z hz
  have u1 := diagonalize_cover_result _ w_of_EE_identity
  have double_submodule_via_product := (hp _ (ball_subset_ball one_le_two w_of_EE_identity)).2
  rw [w_of_WEx_identity] at u1 double_submodule_via_product
  linarith [v2 z double_submodule_via_product a x hx hq, norm_sub_le_norm_sub_add_norm_sub (f a x) (val z) (Φ (κ⁻¹ • T' (S.A z)))]

theorem neighborhood_structure.fin {j : G → X → ℂ} {w : X → ℝ} (J : S.derivation_basis_structure j w) {V ε : ℝ} (hV : Real.exp (S.c * (S.c * (B + 2 * S.c)) ^ 2) ≤ V)
    (hε : Real.exp S.c * (2 * V * S.c * δ) + (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) * V ≤ ε) {k : ℕ}
    (hk : k * τ ^ 2 = 1) (hf : ∀ a, ∀ x ∈ L a, ‖f a x‖ ^ 2 * w x ^ k ≤ 1) (p : G) (sym_implies : ∀ x, S.q (p • S.y) x ≤ 1 → x ∈ Ω) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ g : G, S.q S.y (g • S.y) < R * τ →
      (∃ a x, (p * g) • x ∈ L a ∧ S.q S.y x < δ * τ) ∧ ∀ a x, (p * g) • x ∈ L a → S.q S.y x < δ * τ →
        ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c ∧
        ‖f a ((p * g) • x) / j (p * g) x ^ k * j g S.y ^ k - φ (S.A (g • S.y))‖ ≤ ε := by
  have c0 := S.c_i_nonzero
  have c1 := S.c1
  obtain ⟨-, -, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := Q.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension bad_reduction_condition hB s0 hδ s1 t0 t1
  have kappa_injective := nat_poly_bound_growth_bound_predicates Q.main_result_step_three s0.le (show 0 < 1 by omega)
  have matrix_right_inverse := nat_poly_bound_growth_bound_predicates Q.main_result_step_three s0.le (show 1 < 8 by omega)
  have ackermann_8_realization := nat_poly_bound_growth_bound_predicates Q.main_result_step_three s0.le (show 8 < 17 by omega)
  have D4_vec_mul_injective : 0 < δ := by linarith
  have d2 : S.c * δ < 1 := by linarith [nat_poly_bound_growth_bound_predicates Q.main_result_step_three D4_vec_mul_injective.le (show 1 < 9 by omega), mul_pos c0 D4_vec_mul_injective]
  have nz_witness : S.c * τ < δ := by linarith [mul_le_mul_of_nonneg_left (iterate_ack_four_le_ack_six.trans ackermann_bound_by_A) c0.le]
  have t2 : R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a2 t0.le]
  have sum_bounded_by_next_growth : τ < 1 := by linarith
  have kernel_vanishes_on_range_complement := (Real.exp_pos _).trans_le hV
  obtain ⟨M, hM⟩ : ∃ M : ℂ, ‖M‖ = V := ⟨V, Complex.norm_of_nonneg kernel_vanishes_on_range_complement.le⟩
  have good_point_struct := norm_pos_iff.1 (hM ▸ kernel_vanishes_on_range_complement)
  obtain ⟨φ, hφ, h⟩ := Q.unit_avoidance_subset ap bad_reduction_condition hB s0 hδ s1 t0 t1 (W.map_submodule_by_linear p (m := fun x => (j p x ^ k * M)⁻¹) fun g i =>
    (((J.h1 p g i).pow k).mul_const M).inv fun a _ => mul_ne_zero (pow_ne_zero _ (J.spectrum_ncard _ _)) good_point_struct)
    (fun x hx => sym_implies _ (by rwa [S.adjusted_quadratic_form])) fun a x hx hq => by
      rw [← div_eq_mul_inv, ← div_div, norm_div, hM, div_le_one kernel_vanishes_on_range_complement]
      exact (J.extract_witness_from_existential_bounded_field_degree_framework hk hq (hf a _ hx)).trans hV
  refine ⟨fun ξ => φ ξ * M, hφ.mul_const M, fun g hg => ⟨?_, fun a x hx hq => ?_⟩⟩
  · obtain ⟨a, -, u, hu, fa⟩ := W.den (p * g) (sym_implies _ (by rw [mul_smul, S.adjusted_quadratic_form]; linarith)) 0
    exact ⟨a, u • S.y, mul_smul (p * g) u S.y ▸ W.scaled_y0 fa, (S.neighborhood_quasi_metric_bound (sq_nonneg τ) hu).trans_lt (by
      linarith [mul_lt_mul_of_pos_right nz_witness t0])⟩
  have p_adic_prime_nonzero : S.c * S.q S.y x ≤ S.c * δ * τ := by linarith [mul_lt_mul_of_pos_left hq c0]
  have l1 : S.c * δ * τ < τ := mul_lt_of_lt_one_left t0 d2
  have choice_q_H_pi_bound : S.c * S.q S.y x < 1 := by linarith
  have bound_iterated : ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c := by
    simpa using J.extract_witness_from_existential_bounded_field_degree_framework (R := 1) hk (by linarith [le_mul_of_one_le_left (S.q0 S.y x) c1]) (hf a _ hx)
  refine ⟨bound_iterated, ?_⟩
  have k_leq_R_bound := swap_flag (f := fun a => j g (S.χ a) ^ k) (ρ := τ) (M := V) (((J.h2 g).pow k).mono (ball_subset_ball (by linarith)))
    (fun a ha => (J.e_is_idempotent (x := g • S.χ a) (R := S.c * (B + 2 * S.c)) hk ((S.finite_tiling_existence _ (g • S.y) _ (by linarith)).trans (by
      have := (S.chart_distance_bound (ball_subset_ball (by linarith) ha)).trans (mem_ball_zero_iff.1 ha).le
      rw [S.adjusted_quadratic_form, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right a2 t0.le, le_mul_of_one_le_left t0.le c1]) c0.le)) (by
      rw [norm_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_pow, mul_comm, J.fiber_norm_scaling]
      exact pow_le_one₀ (J.w_is_grade_zero _).1.le (J.w_is_grade_zero _).2.1)).trans hV) (z := S.A x) (mem_ball_zero_iff.2 (by linarith [S.coordinate_norm_bound_cocycle_weight_and_analytic_approximation choice_q_H_pi_bound]))
  rw [(S.action_preserves_membership choice_q_H_pi_bound).2, S.chi_zero_eq_y, sub_zero, norm_sub_rev] at k_leq_R_bound
  have card_le_two_pow_T : 2 * V / τ * ‖S.A x‖ ≤ 2 * V * S.c * δ :=
    (mul_le_mul_of_nonneg_left ((S.coordinate_norm_bound_cocycle_weight_and_analytic_approximation choice_q_H_pi_bound).trans p_adic_prime_nonzero) (by positivity)).trans (le_of_eq (by field_simp))
  have block_matrix_assembly := mul_le_mul_of_nonneg_right (h (g • S.y) hg a (g • x) (by rwa [mul_smul] at hx) (by rw [S.adjusted_quadratic_form]; exact hq.le)) (norm_nonneg M)
  rw [← norm_mul, hM] at block_matrix_assembly
  have le_two_pow_T := mul_le_mul bound_iterated (k_leq_R_bound.trans card_le_two_pow_T) (norm_nonneg _) (Real.exp_pos _).le
  rw [← norm_mul] at le_two_pow_T
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le le_two_pow_T block_matrix_assembly).trans hε)
  have n1 := J.spectrum_ncard p (g • x)
  have shift_two := J.spectrum_ncard g x
  rw [J.mul, mul_smul, mul_pow]
  congr 1
  field_simp
  ring
end fast_growing_bounds_algebraic.growth_bounds_and_global_properties
