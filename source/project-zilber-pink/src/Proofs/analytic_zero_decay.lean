import Proofs.projection_split_bounds
import Proofs.bounded_family_coincidence
import Proofs.exp_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Metric
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup upper_triangle_function)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length exponential_dominates_linear_number_theoretic_transfer bounded_family_coincidence)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real entrywise_bound_int_cast_iff exists_nat_ceil_dominates_power)
variable {g : main_structure_unitary_approximation_setup}

theorem trace_vanishing_condition (complex_analytic_bound : matrix_quadratic_form_bounds.number_theoretic_transfer.carlson_prop) {k n : ℕ} {a b : bounded_by_iterated g} {f : upper_triangle_function g → ℂ} {M : ℝ} {Z : Finset ℂ} (ha : a.integral_at_top)
    (hf : DifferentiableOn ℂ f g.X) (s : relation_path_of_length weight_split_data k a b) (hM : ∀ w ∈ g.X, ‖f w‖ ≤ M)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) (hn : n * 2 ^ k ≤ Z.card) :
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n := by
  obtain ⟨x, rfl, rfl, hx⟩ := s
  have h2 := fun (e : bounded_by_iterated g) (o : e.integral_at_top) => complex_analytic_bound (fun t => f (e.β t)) e.c e.R M o.1 (hf.comp o.2.1.differentiableOn o.2.2)
    fun t ht => hM _ (o.2.2 (closedBall_subset_ball (half_lt_self o.1) ht))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (ha.2.2 (mem_ball_self ha.1)))
  have h3 : ∀ i j, i + j = k → ∀ t ∈ closedBall (x i).c ((x i).R / 18), ‖f ((x i).β t)‖ ≤ M * (1 / 4) ^ (n * 2 ^ j) := by
    intro i
    induction i with
    | zero =>
      intro j hj t ht
      obtain rfl : j = k := by omega
      exact ((h2 _ ha).2 Z one_point_weighted_sum_probabilistic_independence_bounds t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) M0)
    | succ i ih =>
      intro j hj t ht
      obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := hx i (by omega)
      have bound_iterated := a1.1
      have k_leq_R_bound := a2.1
      have card_le_two_pow_T := a3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have block_matrix_assembly := (abs_le.1 a_le_t_minus_invR_times_J_with_Q).1
      have le_two_pow_T : t ∈ closedBall (x i).c ((x i).R / 6) := by
        have := dist_triangle_right t (x i).c (x (i + 1)).c
        rw [mem_closedBall] at ht ⊢
        rw [dist_eq_norm (x i).c] at this
        linarith
      have poly_struct_invariance := (h2 _ a1).1 _ (ih (j + 1) (by omega)) t le_two_pow_T
      rw [← ackermann_bound_by_A ⟨closedBall_subset_ball (by linarith) le_two_pow_T, closedBall_subset_ball (by linarith) ht⟩]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (poly_struct_invariance.trans_eq ?_)
      rw [pow_succ 2 j, ← mul_assoc, pow_mul]
      ring
  exact fun t ht => by simpa using h3 k 0 rfl t ht

theorem rational_num_bound (c₀ n K : ℕ) : ∃ p c : ℕ, K ≤ p ∧ ∀ Y R : ℝ, 2 ≤ Y → Real.exp (-Y) ≤ R → ∃ J Q : ℕ, 0 < Q ∧ J ≤ Q ∧
    (J : ℝ) / Q ≤ R / 18 ∧ (3 * Real.exp Y ^ p) ^ n * (Real.exp Y ^ p) ^ 4 ≤ J ∧ (Y + Real.log Q) ^ c₀ ≤ Y ^ c ∧
      (Y + Real.log Q) ^ c₀ * Real.exp Y ^ K ≤ Real.exp Y ^ p := by
  obtain ⟨m, hm⟩ := exponential_dominates_linear_number_theoretic_transfer (c₀ * (n + 4)) ((K + c₀) * (n + 4) + n + 6)
  obtain ⟨p, hp⟩ : ∃ p, p = (m + 1) * c₀ + K := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (p + 1) * n + p * 4 := ⟨_, rfl⟩
  have good_dim : (d + 6 : ℝ) ≤ 2 ^ m := by
    have : d + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hd, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c, hc⟩ := exists_nat_ceil_dominates_power ((d + 6) ^ c₀) c₀
  refine ⟨p, c, by omega, fun Y R hY hR => ?_⟩
  have e0 := Real.add_one_le_exp Y
  have e1 : 1 ≤ R * Real.exp Y := (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] : Real.exp (-Y) * Real.exp Y = 1).ge.trans
    (mul_le_mul_of_nonneg_right hR (Real.exp_pos Y).le)
  have pair_relation_def := (Real.exp_pos _).trans_le hR
  have e2 : ∀ x : ℝ, 0 < x → x ≤ Real.exp Y ^ (4 + (d + 1)) → Y + Real.log x ≤ (d + 6) * Y := fun x x0 h => by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp x0] at h
    push_cast at h
    linarith
  generalize Real.exp Y = E at *
  have mu_prime_at_base : 0 < E := by linarith
  have q_bracket_bound := Nat.le_ceil (18 * E)
  have q0 : 0 < ⌈18 * E⌉₊ := Nat.ceil_pos.2 (by positivity)
  have eisenstein_lambert_series : 0 < ⌈E ^ d⌉₊ := Nat.ceil_pos.2 (by positivity)
  have a := pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _))
    (e2 (⌈18 * E⌉₊ * ⌈E ^ d⌉₊ : ℕ) (Nat.cast_pos.2 (mul_pos q0 eisenstein_lambert_series)) (by
      have a1 := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have a2 := (Nat.ceil_lt_add_one (show 0 ≤ E ^ d by positivity)).le
      have a3 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have a_le_t_minus_invR_times_J_with_Q : 1 ≤ E ^ d := one_le_pow₀ (by linarith)
      rw [pow_add, Nat.cast_mul, pow_succ E 3, pow_succ E d]
      exact mul_le_mul (by nlinarith) (by nlinarith) (Nat.cast_nonneg _) (by positivity))) c₀
  refine ⟨⌈E ^ d⌉₊, _, mul_pos q0 eisenstein_lambert_series, Nat.le_mul_of_pos_left _ q0, ?_, le_trans ?_ (Nat.le_ceil _),
    a.trans ((mul_pow _ _ _).trans_le (hc Y hY)), ?_⟩
  · rw [div_le_iff₀ (Nat.cast_pos.2 (mul_pos q0 eisenstein_lambert_series)), Nat.cast_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by nlinarith)
  · rw [hd, pow_add E, pow_mul E, pow_mul E, pow_succ' E p]
    gcongr
    linarith
  · rw [hp, pow_add E, pow_mul E, pow_succ E m]
    exact mul_le_mul_of_nonneg_right (a.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul
      (good_dim.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith) (by positivity)) _)) (by positivity)

theorem combined_gauge_map : lie_implies_decomposition := fun le_H_plus_one_times_pi complex_analytic_bound eq ch existence_of_commuting_projection paired_weight_bracket_h_e_op_o main_hypothesis_set_four_conjunction D c₀ => by
  obtain ⟨c_i_in_E, hE⟩ := eq D
  obtain ⟨cH, hH⟩ := ch D
  obtain ⟨countable_polynomial, hP⟩ := existence_of_commuting_projection D
  obtain ⟨cF, hF⟩ := paired_weight_bracket_h_e_op_o D
  obtain ⟨c₂, h₂⟩ := main_hypothesis_set_four_conjunction D
  obtain ⟨K, hK⟩ : ∃ K, K = (cH + 1) * (2 * c₂ + 2) := ⟨_, rfl⟩
  obtain ⟨p, c, hp, hn⟩ := rational_num_bound c₀ (Fintype.card (Fin D.n) * Fintype.card (Fin D.n)) (K * (c_i_in_E + 1) * (countable_polynomial + 1) + (2 * cF + 1 + c₂))
  refine ⟨c, fun g R Γ 𝒯 A a Y ⟨hY, F, gen, ⟨ok, c0, hR, mem⟩, ⟨k, hk, hch⟩, modular_form_norm_estimates⟩ hb => ?_⟩
  obtain ⟨J, Q, Q_nonneg_diagonal, h_decomp_11, n1, shift_two, degree_triple, square_cubic_bound⟩ := hn Y a.R hY hR
  have iterated_power_tower_bounded_height_finiteness : ∀ j : ℕ, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → (2 : ℝ) ^ ((cH + 1) * (j + 1)) ≤ Real.exp Y ^ K := fun j h => by
    refine (matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order.two_pow_n_le_exp_n_algebraic_number_theory_minkowski _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hK]
    push_cast
    rw [mul_assoc]
    gcongr
  have e0 := Real.add_one_le_exp Y
  generalize Real.exp Y = E at *
  have up : ∀ {i j : ℕ}, i ≤ j → E ^ i ≤ E ^ j := pow_le_pow_right₀ (by linarith)
  have K1 : 1 ≤ K := hK ▸ Nat.mul_pos (by omega) (by omega)
  have A_succ2_E1 : ∀ {j : ℕ}, 1 ≤ j → E ≤ E ^ j := fun h => (pow_one E).ge.trans (up h)
  have p1 : K * (c_i_in_E + 1) ≤ p := by nlinarith [Nat.zero_le (K * (c_i_in_E + 1) * countable_polynomial)]
  have p2 : K ≤ K * (c_i_in_E + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have E2 : 2 ≤ E := by linarith
  have etale_lifting : 2 ≤ E ^ p := E2.trans (A_succ2_E1 (by omega))
  have pair_relation_def := ok.1
  have schwarz_form_and_metric_smoothness : ∀ {b : bounded_by_iterated g}, b.integral_at_top → ∀ t ∈ closedBall b.c (b.R / 18), b.β t ∈ g.X := fun o t h =>
    o.2.2 (closedBall_subset_ball (by linarith [o.1]) h)
  have cc : a.c ∈ closedBall a.c (a.R / 18) := mem_closedBall_self (by linarith)
  have left_kernel_of_one_minus_eps : ∀ (j : ℕ) b, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → relation_path_of_length weight_split_data j a b → ∀ t ∈ closedBall b.c (b.R / 18),
      ‖R.pt false (b.β t)‖ ≤ E ^ (K * (c_i_in_E + 1)) ∧ ∀ γ ∈ D.tag_of 3, R.pt false (b.β t) = multiplicative_action_instance γ (R.pt false (a.β a.c)) →
        shift_le_out (E ^ p) γ.1 ∧ shift_le_out (E ^ p) γ⁻¹.1 := fun j b h s t ht => by
    obtain ⟨o, q⟩ := (hH g R j a ok).1 b s
    have := (((hE _ (R.mem false _ (schwarz_form_and_metric_smoothness ok _ cc)).1).2 _ (R.mem false _ (schwarz_form_and_metric_smoothness o t ht)).1).2 _
      (q t (closedBall_subset_closedBall (by linarith [o.1]) ht) false)).2 (E ^ K) (E2.trans (A_succ2_E1 K1))
      ((pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ cH.le_succ)).trans (iterated_power_tower_bounded_height_finiteness j h)) (c0 ▸ hb.trans (A_succ2_E1 K1))
    have l := Nat.mul_le_mul_left K c_i_in_E.le_succ
    rw [← pow_mul] at this
    exact ⟨this.1.trans (up l), fun γ m e => (this.2 γ m e).imp (bound_mono_real · (up (l.trans p1))) (bound_mono_real · (up (l.trans p1)))⟩
  have c2 : (0 : ℝ) ≤ c₂ := c₂.cast_nonneg
  have h0 := left_kernel_of_one_minus_eps 0 a (by push_cast; nlinarith) ⟨fun _ => a, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have le : ∀ j < J, (j : ℝ) / Q ≤ a.R / 18 := fun j h =>
    (div_le_div_of_nonneg_right (Nat.cast_le.2 h.le) Q.cast_nonneg).trans n1
  have nb : ∀ j < J, (j : ℂ) / Q ∈ closedBall a.c (a.R / 18) := fun j h => by
    rw [c0, mem_closedBall_zero_iff, norm_div, norm_natCast, norm_natCast]
    exact le j h
  have key : ∀ j < J, ∃ v, shift_le_out (E ^ p) v ∧ ∃ U N, unimodular_closure_property D U (R.pt false (a.β (j / Q))) ∧ D.projection_structure_step_filtration_projection U N v ∧ (N : ℝ) ≤ Y ^ c :=
    fun j h => by
    obtain ⟨N, ⟨U, a1, a2, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := modular_form_norm_estimates j Q Q_nonneg_diagonal (h.le.trans h_decomp_11) (by linarith [le j h])
    obtain ⟨v, boolean_component_weight⟩ := ((le_H_plus_one_times_pi D U _ (strong_implies_weak_condition a1)).2.1 N).1 a3
    refine ⟨v, bound_mono_real ((hP U _ N v (strong_implies_weak_condition a1) boolean_component_weight).1 _ (E2.trans (A_succ2_E1 (K1.trans p2))) (h0 _ (nb j h)).1) (le_trans ?_ square_cubic_bound),
      U, N, ⟨a1, a2⟩, boolean_component_weight, a_le_t_minus_invR_times_J_with_Q.trans degree_triple⟩
    rw [← pow_mul]
    exact mul_le_mul a_le_t_minus_invR_times_J_with_Q (up ((Nat.mul_le_mul_left _ countable_polynomial.le_succ).trans (Nat.le_add_right _ _))) (by positivity)
      (N.cast_nonneg.trans a_le_t_minus_invR_times_J_with_Q)
  choose! v boolean_component_weight using key
  obtain ⟨w, P, q_bracket_bound, pm_identity⟩ : ∃ (w : sq_matrix D.n ℤ) (P : Finset ℕ), (E ^ p) ^ 4 ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    bounded_family_coincidence J v _ _ (by linarith) (by positivity) (fun j h => (boolean_component_weight j h).1) shift_two
  obtain ⟨i, hi⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) q_bracket_bound))
  obtain ⟨insert_erase_image, rfl⟩ := pm_identity i hi
  obtain ⟨card_le_two_pow_T, U, N, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := boolean_component_weight i insert_erase_image
  have τ := mem (i / Q) (c0 ▸ closedBall_subset_ball (by linarith) (nb i insert_erase_image))
  have indicator_vec := (hP U _ N _ (strong_implies_weak_condition u1.1) double_submodule_via_product).2.1
  obtain ⟨Φ, hΦ⟩ := hF (int_to_real_matrix (v i))
  have matrix_right_inverse : ((c₂ * (k + 1) + 1 : ℕ) + 1 : ℝ) ≤ (2 * c₂ + 2) * Y := by push_cast; nlinarith
  have matrix_left_inverse := ((pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (cH * (c₂ * (k + 1) + 1 + 1))] :
    c₂ * (k + 1) + 1 ≤ _)).trans (iterated_power_tower_bounded_height_finiteness _ matrix_right_inverse)).trans (up (p2.trans p1))
  have unit_shift_lemma : ((2 * cF + 1 + c₂ : ℕ) : ℝ) ≤ E ^ p := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    ((pow_le_pow_left₀ zero_le_two E2 _).trans (up ((Nat.le_add_left _ _).trans hp)))
  refine ⟨_, τ, U, N, u1, ⟨double_submodule_via_product.1, fun a => ⟨_, double_submodule_via_product.2 a⟩⟩, triple_product_of_t_minus_one_is_zero, fun t ht => ⟨(F.mem t ht).1 _, u1.1.2.1, (indicator_vec _).1
    (h₂ Γ _ 𝒯 A _ F gen etale_lifting ((E ^ p) ^ cF * ((E ^ p) ^ cF * E ^ p * (1 / 4) ^ (⌈E ^ p⌉₊ * (2 * cF + 1 + c₂)))) _
      (fun γ m => (left_kernel_of_one_minus_eps k _ (by nlinarith) (hch γ m) _ cc).2 _ (R.ρ false γ).2 ((R.mem false _ (schwarz_form_and_metric_smoothness ok _ cc)).2 γ)) card_le_two_pow_T _ τ
      ((h0 _ (nb i insert_erase_image)).1.trans (up p1)) ((indicator_vec _).2 (strong_implies_weak_condition u1.1).2.2) ?_ (fun γ m => ?_) t ht)⟩⟩
  · generalize E ^ p = B at etale_lifting
    have : B ≤ 4 ^ ⌈B⌉₊ := (Nat.le_ceil B).trans (by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le)
    calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by ring
      _ ≤ (4 ^ ⌈B⌉₊) ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by gcongr
      _ = 1 := by rw [← pow_mul, ← mul_pow]; norm_num
  · have s := (hH g R k a ok).2 Γ A c₂ γ hch m
    have e := (R.mem false _ (schwarz_form_and_metric_smoothness ok _ (nb i insert_erase_image))).2 γ
    change shift_le_out _ (diophantine_approx_class (multiplicative_action_instance (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) (multiplicative_action_instance (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) _)
    rw [← e]
    refine ((hΦ _ (e ▸ (F.mem _ ((F.mem _ τ).2 γ)).1 false)).2 _ _ etale_lifting).2 ((left_kernel_of_one_minus_eps _ _ matrix_right_inverse s _ (nb i insert_erase_image)).1.trans (up p1)) fun b x y =>
      trace_vanishing_condition complex_analytic_bound (f := fun z => MvPolynomial.eval (D.co D.y₀ (R.pt false z)) (Φ b x y))
        (Z := P.map ⟨fun j : ℕ => (j : ℂ) / Q, fun _ _ h => Nat.cast_injective ((div_left_inj' (Nat.cast_ne_zero.2 Q_nonneg_diagonal.ne')).1 h)⟩) ok
        (fun z h => (matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.analyticAt_eval_mv_polynomial _ z (almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt.analytic_at_iff_subalgebra_membership.2 (R.analytic false z h)) _).differentiableAt.differentiableWithinAt) s
        (fun z h => ((hΦ _ (R.mem false z h).1).2 _ _ etale_lifting).1 (entrywise_bound_int_cast_iff.2 card_le_two_pow_T) b x y) (fun z h => ?_) ?_ _ (nb i insert_erase_image)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨jJ, e⟩ := pm_identity j hj
      obtain ⟨-, U', N', r1, r2, -⟩ := boolean_component_weight j jJ
      exact ⟨nb j jJ, congrFun₂ (congrFun ((hΦ _ r1.1.1).1
        (e ▸ ((hP U' _ N' _ (strong_implies_weak_condition r1.1) r2).2.1 _).2 (strong_implies_weak_condition r1.1).2.2)) b) x y⟩
    · rw [Finset.card_map, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
      generalize E ^ p = B at etale_lifting matrix_left_inverse unit_shift_lemma q_bracket_bound
      have : (⌈B⌉₊ : ℝ) ≤ B ^ 2 := (Nat.ceil_lt_add_one (by linarith)).le.trans (by nlinarith)
      refine le_trans ?_ q_bracket_bound
      rw [pow_succ B 3, pow_succ B 2]
      gcongr

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
