module
public import Proofs.rational_approximation_regime
public import Proofs.probabilistic_energy_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)

theorem monotonicity_in_epsilon {s : Sc} {𝒮 : approximation_data_field_sieve_construction A n C₀ s} {j : ℕ} {B : box_of_consecutive_weights s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : structure_rational_lift_with_offset d 𝒮 B G ε D) (hε : ε ≤ ε') : structure_rational_lift_with_offset d 𝒮 B G ε' D :=
  ⟨h.rat, h.lift.mono hε hε, h.off⟩

theorem monotonicity_in_parameters_good_regime_eventual_bounds {s : Sc} (hs : good_regime_structure s) {𝒮 : approximation_data_field_sieve_construction A n C₀ s} {j : ℕ} {B : box_of_consecutive_weights s n C₀ j}
    {y : A.M.F} {R R' D D' ε ε' : ℝ} (h : galois_descent_data_galois_descent_heights d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D')
    (hε : ε ≤ ε') :
    galois_descent_data_galois_descent_heights d 𝒮 B y R' D' ε' := by
  have hl : ε * s.lam ≤ ε' * s.lam := mul_le_mul_of_nonneg_right hε hs.lam_is_positive.le
  exact ⟨h.rat.mono hR hD, h.h_proj_dist_bound, h.shadow.mono hε fun _ ⟨yo, sh, range, Z_satisfies_relation⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, Z_satisfies_relation.trans hl⟩⟩

theorem box_move_bound {s : Sc} {p : Nat.Primes} (S : dense_embedding_data (p := p) (A.res p) n s.lam s.sc_v_eq_inv_log_j_sq) {q q' : ℕ}
    [NeZero q] [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n)
    {y G : (A.res p).M.F}
    {yo : (product_finite_type → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (Z_satisfies_relation : dist y (S.core_morphism_map (yo B.X)) ≤ δ)
    (lift : ∀ E, zmod_equidistribution_main s E (lift_vec_to_O B.Y) → dist G (S.core_morphism_map (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • G)) (y ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • G) ≤ e) :
    approximation_property_with_shift S.T s j (e + 2 * δ + 2 * (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam * ε)) q' yo := by
  intro X Y E hXY hE
  have h_prob_indep_20 := B.unit_interval_measure hq hq'
  obtain ⟨k, hk⟩ := conj' h_prob_indep_20.1 hXY.1 fun c => (h_prob_indep_20.2 c).trans (hXY.2 c).symm
  obtain rfl : loc_action k B.X = X := funext fun ω => congrArg Prod.fst (congrFun hk ω)
  obtain rfl : loc_action k B.Y = Y := funext fun ω => congrArg Prod.snd (congrFun hk ω)
  obtain ⟨E₁, rfl⟩ : ∃ E₁, loc_action k E₁ = E := ⟨_, rename_involutive k E⟩
  obtain ⟨E₂, rfl⟩ : ∃ E₂, loc_action (B.g p) E₂ = E₁ := ⟨_, rename_involutive _ E₁⟩
  have uXY := indep_pair_iff_probabilistic_independence_bounds_3.1 h_prob_indep_20
  have h_equidistribution : zmod_equidistribution_main s (loc_action (B.g p) E₂) (lift_vec_to_O B.Y) := by
    have h := hE.loc_action (locality_preserved_under_transform (uXY.2.1.loc_action k).1) k⁻¹
    rwa [show loc_action k⁻¹ (lift_vec_to_O (loc_action k B.Y)) = lift_vec_to_O (loc_action k⁻¹ (loc_action k B.Y)) from rfl, group_action_cancel,
      group_action_cancel] at h
  have h_equidistribution_2 : zmod_equidistribution_main s E₂ (lift_vec_to_O B.Y) := by
    have h := h_equidistribution.loc_action (locality_preserved_under_transform uXY.2.1.1) (B.g p)⁻¹
    have hY : loc_action (B.g p)⁻¹ B.Y = B.Y :=
      (congrArg (loc_action (B.g p)⁻¹) (B.variable_inl_shifted p)).symm.trans (group_action_cancel _ _)
    rwa [show loc_action (B.g p)⁻¹ (lift_vec_to_O B.Y) = lift_vec_to_O (loc_action (B.g p)⁻¹ B.Y) from rfl, hY, group_action_cancel] at h
  have h_equiv := (S.T.G_satisfies_property j hj).eqv
  set c := epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam
  set g := B.g p
  set a := S.core_morphism_map (yo B.X)
  set b := S.core_morphism_map (S.T.G j E₂)
  have hb : S.core_morphism_map (S.T.G j (loc_action g E₂)) = g • b := by rw [← h_equiv g E₂ h_equidistribution_2.1, S.group_smul_x]
  have hshift : shift_label (loc_action k B.X) (fun ω => (p : ℤ) * lift_vec_to_O (loc_action k B.Y) ω) = loc_action k (loc_action g B.X) := by
    rw [B.variable_inl]; rfl
  calc _ = dist (g • (a ⊞₂ c • b)) (a ⊞₂ c • (g • b)) := by
        rw [hshift, ← eqv k _ (uXY.1.loc_action g), ← eqv g _ uXY.1, ← eqv k _ uXY.1, ← h_equiv k _ h_equidistribution.1,
          ← smul_comm k c, ← smul_add_distributive, ← smul_add_distributive, _root_.dist_smul, ← S.embedding_is_isometry, S.additive_probabilistic_independence_bounds, S.additive_probabilistic_independence_bounds,
          S.nnonneg_smul, S.group_smul_x, hb, ← smul_comm g c, ← smul_add_distributive]
    _ ≤ _ := by
      set z := y ⊞₂ c • G
      have side : ∀ w, dist G w ≤ ε → dist z (a ⊞₂ c • w) ≤ δ + c * ε := fun w hw => by
        refine (op_lipschitz y (c • G) a (c • w)).trans ?_
        rw [normed_smul_metric_space.dist_smul_nnreal]
        exact add_le_add Z_satisfies_relation (mul_le_mul_of_nonneg_left hw c.2)
      have one := side b (lift E₂ h_equidistribution_2)
      have two := side (g • b) (hb ▸ lift _ h_equidistribution)
      rw [dist_comm, ← _root_.dist_smul g] at one
      linarith [dist_triangle4 (g • (a ⊞₂ c • b)) (g • z) z (a ⊞₂ c • (g • b))]

include h₀
theorem almost_everywhere_combined_bound : ∀ᶠ s : Sc in filter_at_infinity, ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G y : A.M.F) (R D D' ε ε' ς e : ℝ), structure_rational_lift_with_offset d 𝒮 B G ε' D' →
    galois_descent_data_galois_descent_heights d 𝒮 B y R D ε → row_op_closed_property B y G ς e →
    weight_exception_sum_bound (ε + ε' + ς) fun p => ∃ yo, approx_condition_A (𝒮 p).T j (ε * s.lam) yo ∧
      approximation_property_with_shift (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.S_bound n C₀ (ex n j)) yo ∧
      dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [eventually_property_good_regime_eventual_bounds_5, eventually_exists_E n h₀] with s hs exists_good_approximation 𝒮 j hj B G y R D D' ε ε' ς e eventually_exists_b_g st mv
  refine (st.shadow.and_complexity eventually_exists_b_g.lift).and_complexity mv |>.mono le_rfl
    fun p ⟨⟨⟨yo, sh, _, Z_satisfies_relation⟩, lift⟩, move⟩ => ?_
  obtain ⟨E₀, h_disjoint_surj_4⟩ := exists_good_approximation (ex n j) B.box_nat (ex_at_least_one n j) p
  have := (lift E₀ h_disjoint_surj_4).trans' dist_nonneg
  refine ⟨yo, sh, (box_move_bound (𝒮 p) (s.sc_field_size_at_least_two _ _ _) (s.sc_field_size_at_least_two _ _ _) B hj.le sh.eqv Z_satisfies_relation lift
    move).mono (by nlinarith [hs.bound_by_lam]), Z_satisfies_relation⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity,
    ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (j : ℕ), j < n → ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F),
    structure_rational_lift_with_offset d 𝒮 B G (s.sc_inv_t_pow_a a) (s.lam ^ c) → ∃ y, galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.sc_inv_t_pow_a b) ∧
      row_op_closed_property B y G (s.sc_inv_t_pow_a b) (3 * (s.sc_inv_t_pow_a b * s.lam) + 1) := by
  obtain ⟨a₁, reduce_polynomial_identity_to_S⟩ := energy_decrease_step hA h₀ (3 * b + 4)
  obtain ⟨a₂, house_one_le_one_house_function_and_theta_polynomials⟩ := stab_one hA h₀ (3 * b + 4)
  refine ⟨max a₁ a₂, fun c => ?_⟩
  obtain ⟨C₁, hC₁⟩ := reduce_polynomial_identity_to_S c
  obtain ⟨C₂, hC₂⟩ := house_one_le_one_house_function_and_theta_polynomials c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [hC₁, hC₂, eventually_property_good_regime_eventual_bounds_5, lam_dominates_const_times_t_pow 12 (2 * b + 3), J_dominates_const_times_lam_pow 1 (C₁ + C₂ + 2)]
    with s hst hon hs hl left_kernel_of_one_minus_eps 𝒮 j hj B G hG
  have h_last_bound_3 := hs.lam_is_positive
  have ht := hs.good_regime_t_positive
  have e₁ := hs.scaled_lambda_positive (3 * b + 4)
  have e₂ := hs.scaled_lambda_positive (2 * b)
  obtain ⟨P, hP, hPl, h_bound_65, hPe⟩ : ∃ P : ℝ, 1 ≤ P ∧ 12 * P * s.t ≤ s.lam ∧
      s.t ^ 2 = P * s.sc_inv_t_pow_a (2 * b) ∧ 4 * P * s.sc_inv_t_pow_a (3 * b + 4) ≤ s.sc_inv_t_pow_a b := by
    have h := hs.t_power_times_shift (2 * b + 2) (b + 2)
    rw [show b + 2 + (2 * b + 2) = 3 * b + 4 by ring] at h
    have h' : s.t ^ (2 * b) * s.sc_inv_t_pow_a (2 * b) = 1 := by simpa [Sc.sc_inv_t_pow_a] using hs.t_power_times_shift (2 * b) 0
    have h₃ : s.t ^ (2 * b + 3) = s.t ^ (2 * b + 2) * s.t := by ring
    refine ⟨s.t ^ (2 * b + 2), one_le_pow₀ (by linarith [hs.t]), by linarith,
      by linear_combination (-s.t ^ 2) * h', by
        nlinarith [hs.strict_decay_good_regime_parameter_bounds_3 (show b < b + 2 by omega), hs.scaled_lambda_positive (b + 2)]⟩
  obtain ⟨M, h_last_obtain, hypothesis_component⟩ : ∃ M : ℕ, 2 * P < M ∧ (M : ℝ) ≤ 3 * P := ⟨⌊2 * P⌋₊ + 1, by
    push_cast; exact Nat.lt_floor_add_one _, by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * P); push_cast; linarith⟩
  have round_gamma_bounds : ∀ i ≤ M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₂ + i * s.lam ^ C₁ ≤ s.lam ^ (C₁ + C₂ + 2) ∧
      ((i : ℝ) + 1) * s.sc_inv_t_pow_a (3 * b + 4) ≤ s.sc_inv_t_pow_a b := by
    intro i hi
    have hi : (i : ℝ) ≤ 3 * P := (Nat.cast_le.2 hi).trans hypothesis_component
    have zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℝ) ≤ s.lam := by nlinarith [hs.t]
    have hD : (i : ℝ) * s.lam ^ C₁ ≤ s.lam ^ (C₁ + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right zero_set_degree_bound_degree_bounds_and_linear_dependence (by positivity)
    have := hs.sum_lambda_powers_bounded (a := C₂) (b := C₁ + 1) (m := C₁ + C₂ + 2) (by omega) (by omega)
    refine ⟨?_, by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ 4 * s.lam * s.t),
      mul_le_mul_of_nonneg_right (show 2 ≤ s.lam by linarith [hs.lambda_at_least_100]) (sq_nonneg s.lam)]
  obtain ⟨i, hi, y, hy, good⟩ := potential_decrease_lemma (M := M) (N₀ := (s.t * s.lam) ^ 2)
    (St := fun i y => galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t))
      (s.lam ^ C₂ + i * s.lam ^ C₁) ((i + 1) * s.sc_inv_t_pow_a (3 * b + 4))) (N := fun y : A.M.F => norm_from_origin y ^ 2)
    (good_function_structure_probabilistic_independence_bounds := fun y => row_op_closed_property B y G (s.sc_inv_t_pow_a b) (3 * (s.sc_inv_t_pow_a b * s.lam) + 1))
    (κ := s.sc_inv_t_pow_a (2 * b) * s.lam ^ 2 / 2)
    (by positivity) (fun y => sq_nonneg _) (by nlinarith [mul_pos e₂ (pow_pos h_last_bound_3 2)])
    (by
      obtain ⟨y, hy, hn⟩ := hon 𝒮 j hj B G (monotonicity_in_epsilon hG (hs.antitone_good_regime_parameter_bounds_2 (le_max_right a₁ a₂)))
      exact ⟨y, monotonicity_in_parameters_good_regime_eventual_bounds hs hy (by simp) (by simp) (by simp),
        pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hn 2⟩)
    (by
      intro i hi y hy hN
      obtain ⟨hR, hD, hE⟩ := round_gamma_bounds i hi.le
      obtain ⟨y', Ψ, -, hy', hn', alg_hom_result⟩ := hst 𝒮 j hj B G y _ _ _
        (monotonicity_in_epsilon hG (hs.antitone_good_regime_parameter_bounds_2 (le_max_left _ _))) hy hR (by linarith)
        (by linarith [hs.positive_index_bound hb]) (by nlinarith [norm_nonneg_normed_cone_structure_3 y, mul_pos ht h_last_bound_3])
      by_cases small : Ψ ≤ (s.sc_inv_t_pow_a b * s.lam) ^ 2
      · refine .inl (alg_hom_result.mono (hs.antitone_good_regime_parameter_bounds_2 (by omega)) fun p hp => hp.trans ?_)
        linarith [(Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq (mul_pos (hs.scaled_lambda_positive b) h_last_bound_3).le)]
      refine .inr ⟨y', monotonicity_in_parameters_good_regime_eventual_bounds hs hy' (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith), ?_⟩
      have := mul_le_mul_of_nonneg_right (hs.strict_decay_good_regime_parameter_bounds_3 (show 2 * b < 3 * b + 4 by omega))
        (sq_nonneg s.lam)
      have matrix_dim : (s.sc_inv_t_pow_a b * s.lam) ^ 2 = s.sc_inv_t_pow_a (2 * b) * s.lam ^ 2 := by unfold Sc.sc_inv_t_pow_a; ring
      nlinarith)
  obtain ⟨hR, hD, hE⟩ := round_gamma_bounds i hi.le
  exact ⟨y, monotonicity_in_parameters_good_regime_eventual_bounds hs hy hR hD hE, good⟩

theorem iterate_reduction {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c → paired_relation_structure d n C₀ j a' C' := by
  obtain ⟨a₀, is_match_at⟩ := iterate hA h₀ (a' + 1) (Nat.succ_pos a')
  refine ⟨max a₀ (a' + 1), fun c => ?_⟩
  refine (is_match_at c).imp fun C' hC' hS => ?_
  filter_upwards [eventually_exists_b_g h₀ hS, hC', almost_everywhere_combined_bound (d := d) h₀, eventually_property_good_regime_eventual_bounds_5, lam_dominates_const_times_t_pow 10 a']
    with s h_exists_basis is_match_at hper hs hl 𝒮
  obtain ⟨B, G, hG⟩ := h_exists_basis 𝒮
  obtain ⟨y, hy, alg_hom_result⟩ := is_match_at 𝒮 j hj B G (monotonicity_in_epsilon hG (hs.antitone_good_regime_parameter_bounds_2 (le_max_left _ _)))
  have h_last_bound_3 := hs.lam_is_positive
  have lam_ge_hundred : 100 * (s.sc_inv_t_pow_a (a' + 1) * s.lam) ≤ s.sc_inv_t_pow_a a' * s.lam := by
    have := mul_le_mul_of_nonneg_right (hs.step_decay a') h_last_bound_3.le
    linarith
  have eval_sum_result : 10 ≤ s.sc_inv_t_pow_a a' * s.lam := by
    have h1 : s.sc_inv_t_pow_a a' * s.t ^ a' = 1 := by simpa [mul_comm, Sc.sc_inv_t_pow_a] using hs.t_power_times_shift a' 0
    nlinarith [hs.scaled_lambda_positive a']
  have hxl : s.sc_inv_t_pow_a (a' + 1) * s.lam ≤ s.sc_inv_t_pow_a a' * s.lam := by nlinarith [hs.scaled_lambda_positive (a' + 1)]
  refine ⟨B.box_dim, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ hG hy alg_hom_result).mono ?_
    fun p ⟨yo, sh, almost_everywhere_combined_bound, Z_satisfies_relation⟩ => ⟨yo, sh.mono hxl, almost_everywhere_combined_bound.mono ?_, Z_satisfies_relation.trans hxl⟩⟩
  · linarith [hs.step_decay a', hs.antitone_good_regime_parameter_bounds_2 (le_max_right a₀ (a' + 1)), hs.scaled_lambda_positive (a' + 1)]
  · nlinarith [mul_le_mul_of_nonneg_right (hs.antitone_good_regime_parameter_bounds_2 (le_max_right a₀ (a' + 1))) h_last_bound_3.le]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation
