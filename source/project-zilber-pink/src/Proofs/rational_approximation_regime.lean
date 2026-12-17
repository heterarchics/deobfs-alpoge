module
public import Proofs.good_regime_eventual_bounds_2
import Proofs.submodule_coloring_predicate

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)

include hA in
theorem base_case_predicate_holds (a : ℕ) : eventually_rational_approximation_probabilistic_independence_bounds d n C₀ 0 a 0 := by
  filter_upwards [eventually_t_le_lam_le_J, g_and_w_positive_antitone] with s ht pos 𝒮 V _ _
  refine ⟨0, (IsRat.integrable_zero_2 hA).mono (by linarith [ht.1]) (by simp),
    weight_exception_sum_bound.ramsey_of_always (pos.1 a).le fun p E hE => le_of_eq_of_le ?_ (pos.1 a).le⟩
  change dist _ ((𝒮 p).core_morphism_map ((𝒮 p).T.G 0 E)) = 0
  rw [(𝒮 p).T.G_at_zero_vanishes E hE.1, dense_embedding_data.zero_probabilistic_independence_bounds, ← p_adic_norm_formula, (map_preserves_lattice_configuration_box_element_3 p.1 0).2]
  simp [p_adic_norm_formula]

include h₀
theorem eventually_exists_b_g {j a c : ℕ} (h : eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c) : ∀ᶠ s : Sc in good_filter, ∀ 𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s,
    ∃ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), structure_rational_lift_with_offset d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) := by
  filter_upwards [h, eventually_satisfies_good_regime_eventual_bounds n h₀] with s hL h_good_regime 𝒮
  set q := s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)
  set q' := s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)
  have : NeZero q' := ⟨by have := s.sc_field_size_at_least_two n C₀ (ex n j); omega⟩
  have hV : ∀ ω, |(inv_apply_2 (submodule_finite_support_basis q' 0) ω : ℝ)| ≤ q' := fun ω => by
    rw [inv_apply_2, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  obtain ⟨G, hG, lift⟩ := hL 𝒮 _ (h_good_regime _ 0 (ex_at_least_one n j)) hV
  obtain ⟨I, hI⟩ := exists_finite_support_decomposition hG.fin
  obtain ⟨box_dim, hX⟩ := exists_element_not_in_finset q (insert (trace_JAJA q' 0) I)
  obtain ⟨B, rfl, hY⟩ := box_existence_from_inequality (s.sc_field_size_at_least_two n C₀ _) (s.sc_field_size_at_least_two n C₀ _)
    (fun e => hX (Finset.mem_insert.2 (Or.inl e)))
  refine ⟨B, G, hG, ?_, I, hI, fun e => hX (Finset.mem_insert_of_mem e)⟩
  rw [Box.Y, hY]
  exact lift

theorem eventually_complexity_bound : ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ)
    (G : A.M.F), 1 ≤ k → ε < 1 →
    reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (inv_apply_2 (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) l)) → p_adic_norm_formula G ≤ 2 := by
  filter_upwards [eventually_positive h₀, eventually_exists_E n h₀, eventually_bound_on_G n]
    with s hP hat hG 𝒮 j hj k l ε G hk hε hL
  obtain ⟨p, hp⟩ := weight_exception_sum_bound.dense_nonempty hL hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  rw [← (map_preserves_lattice_configuration_box_element_3 p.1 G).2]
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1, ((𝒮 p).preserves_and_probabilistic_independence_bounds ((𝒮 p).T.G j E)).2,
    triangle_ineq_x (A.field_map p.1 G) ((𝒮 p).core_morphism_map ((𝒮 p).T.G j E))]

include hA
theorem eventually_rational_approximation_in_box (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s)
    {q q' : ℕ} (B : Box q q') (z : A.M.F) (R : ℝ) (cross_block_apply : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    choice_admissibility s q → choice_admissibility s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, stabilizer_of_coloring (pair_height_add B.X B.Y) (cross_block_apply p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (preserves_truncation B.X w) ≤ s.sc_inv_lam_pow_c 2 ∧
      p_adic_norm_formula w ≤ 3 * p_adic_norm_formula z + s.lam * s.t / 5 + 20 ∧ weight_exception_sum_bound (s.sc_inv_lam_pow_c 1) fun p =>
        let e := 3 * dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) + 20
        let u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B (cross_block_apply p)
        dist (B.g 6 • A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation B.Box_g6_eval u)) ≤ e ∧ p_adic_norm_formula (proj_onto_set u) ≤ e ∧
          p_adic_norm_formula (proj_onto_set (preserves_truncation B.Box_g6_eval u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := box_approximation_existence_probabilistic_independence_bounds_5 (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [good_state_ae, hQ, lam_pow_a_le_j_eventually 1 c] with s hs hQ left_kernel_of_one_minus_eps 𝒮 q q' B z R cross_block_apply hq hq' sq sq' hz hR fix
  unfold choice_admissibility at sq sq'
  have ht := hs.good_state_pos
  have root : √(Real.log q + Real.log q') ≤ s.t / 10 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  obtain ⟨w, hw, hX, hn, h_main_bound_2⟩ := hQ 𝒮 B z R _ cross_block_apply hq hq' (by nlinarith) hz
    (by linarith [hs.q_pow_ge_one k]) (by linarith) fix
  refine ⟨w, hw.mono (by linarith [hs.lam_t_sq_bound, hs.two_pow_q_leq_C hk, hs.q_pow_ge_one k]) ?_,
    hX.trans (hs.antitone_good_regime_parameter_bounds_3 hk), by nlinarith [hs.lam_pos_parameter_bounds_inequalities], h_main_bound_2.mono (hs.antitone_good_regime_parameter_bounds_3 (by omega)) fun _ h => h⟩
  linarith [hs.lambda_power_antitone (show c < c + C₁ + 1 by omega), hs.lambda_power_antitone (show C₁ < c + C₁ + 1 by omega),
    hs.q_pow_ge_one (c + C₁ + 1)]

omit hA h₀ in
theorem eventually_box_projection_lift {p : Nat.Primes} {lam η : ℝ} (S : dense_embedding_data (p := p) (A.res p) n lam η) {q q' : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0}
    (hw : step_function_threshold_probabilistic_independence_bounds w R) (h_approx_cond_3 : approx_condition_A S.T j δ (transport_y_along_coloring B.Box_g6_eval (preserves_truncation B.Box_g6_eval u)))
    (Z_satisfies_relation : dist (B.g 6 • A.field_map p w) (S.core_morphism_map (preserves_truncation B.Box_g6_eval u)) ≤ e) :
    ∃ yo, approx_condition_A S.T j (δ + 4 * e) yo ∧ step_function_threshold_probabilistic_independence_bounds (yo B.X) R ∧
      dist (A.field_map p w) (S.core_morphism_map (yo B.X)) ≤ e := by
  set v := preserves_truncation B.Box_g6_eval u
  have conjugate_in_subring : stabilizer_of_coloring B.Box_g6_eval v := holds_for_shifted B.Box_g6_eval u
  have back : transport_y_along_coloring B.Box_g6_eval v B.X = (B.g 6)⁻¹ • v := by
    have := section_action_gives_group_action conjugate_in_subring (B.g 6)⁻¹
    rwa [show loc_action (B.g 6)⁻¹ B.Box_g6_eval = B.X by rw [Box.Box_g6_eval, inverse_action_cancellation]] at this
  set r := A.field_map p w
  have hr : r.is_rat_trunc R = r := step_function_threshold_probabilistic_independence_bounds.norm_bound_idempotent ((field_ext_map_preserves_and p (δ := 0)).1 hw)
  have hx : dist r (S.core_morphism_map (transport_y_along_coloring B.Box_g6_eval v B.X)) ≤ e := by
    rwa [back, dense_embedding_data.group_smul_x, ← dist_smul (B.g 6), smul_inv_smul]
  have minimizer_stability : ∀ x y : (A.res p).M.F, dist (x.is_rat_trunc R) (y.is_rat_trunc R) ≤ dist x y := fun x y => by
    simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz R).dist_le_mul x y
  have hc : dist r (S.core_morphism_map ((transport_y_along_coloring B.Box_g6_eval v B.X).is_rat_trunc R)) ≤ e := by
    rw [dense_embedding_data.commutes_with_probabilistic_independence_bounds, ← hr]
    exact (minimizer_stability _ _).trans (hr.symm ▸ hx)
  have move : dist (transport_y_along_coloring B.Box_g6_eval v B.X) ((transport_y_along_coloring B.Box_g6_eval v B.X).is_rat_trunc R) ≤ 2 * e := by
    rw [← dense_embedding_data.embedding_is_isometry S, dense_embedding_data.commutes_with_probabilistic_independence_bounds]
    linarith [dist_triangle_left (S.core_morphism_map (transport_y_along_coloring B.Box_g6_eval v B.X)) ((S.core_morphism_map (transport_y_along_coloring B.Box_g6_eval v B.X)).is_rat_trunc R) r,
      (dense_embedding_data.commutes_with_probabilistic_independence_bounds S R _) ▸ hc]
  have eqv : Eqv fun X : saturation_set → ZMod q => (transport_y_along_coloring B.Box_g6_eval v X).is_rat_trunc R := fun g X hX => by
    rw [trunc_commutes_with_smul, h_approx_cond_3.eqv g X hX]
  refine ⟨fun X => (transport_y_along_coloring B.Box_g6_eval v X).is_rat_trunc R, ?_, trunc_satisfies_truncation_predicate R _, hc⟩
  exact (approx_condition_A.Z_satisfies_relation h_approx_cond_3 eqv (shift_preserves_property_good_regime_eventual_bounds hq _) move).mono (by linarith)

theorem one_2 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (j : ℕ),
    j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), structure_rational_lift_with_offset d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) →
    ∃ y, galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.scaled_lambda a') ∧ p_adic_norm_formula y ≤ s.t * s.lam := by
  obtain ⟨a₁, loc⟩ := dense_box_approximation_existence n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, box⟩ := eventually_rat_approximation_step_good_regime_eventual_bounds_3 hA h₀ 2
  obtain ⟨C₂, word⟩ := eventually_rational_approximation_in_box (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [good_state_ae, loc, box, word, eventually_for_large_C0 n h₀, eventually_exists_E n h₀,
    eventually_complexity_bound (A := A) (n := n) h₀, lam_pow_a_le_j_eventually 1 (c + 1), times_lam_ge_one (a₁ + a' + 2), eventually_lam_one_le 1 (a' + 1)]
    with s hs loc box word small hat h_norm_bound_12 left_kernel_of_one_minus_eps one sc_inv_lam_pow_c 𝒮 j hj B G hG
  set ε := s.scaled_lambda (a₁ + a' + 2)
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have hq := s.sc_field_size_at_least_two n C₀ (ex n j + 1)
  have lam_ge_hundred : 100 ≤ s.t := by nlinarith [hs.good_state_sq_bound, hs.good_state_pos]
  have e₂ := hs.f_strict_decay (show a' + 1 < a₁ + a' + 2 by omega)
  have e₃ := hs.step_decay a'
  have h_p_adic_transfer := hG.rat.smul hA s.lam_eq
  rw [hs.lam_eq, ← pow_succ'] at h_p_adic_transfer
  obtain ⟨z, hz, nz, matrix_int_to_zmod⟩ := box B.X _ _ _ (shift_preserves_property_good_regime_eventual_bounds hq _) (small _ (ex_plus_one_le_2n_plus_51 n j)) h_p_adic_transfer
    (by nlinarith [hs.lam_t_sq_bound, hs.good_state_pos]) (by linarith)
  rw [norm_smul_nnreal, hs.lam_eq] at nz
  have norm_squared_bound := h_norm_bound_12 𝒮 j hj.le _ B.box_nat ε G (ex_at_least_one n j)
    (by linarith [hs.f_pos_le_one (show 0 < a₁ + a' + 2 by omega)]) hG.lift
  choose cross_block_apply fix cross_block_apply_3 cross_block_apply_2 using fun p => loc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, h_proj_dist_bound, ny, ry⟩ := word 𝒮 B z _ cross_block_apply hq (s.sc_field_size_at_least_two n C₀ _) (small _ (ex_plus_one_le_2n_plus_51 n j))
    (small _ ((Nat.le_succ _).trans (ex_plus_one_le_2n_plus_51 n j)))
    (hz.mono le_rfl (hs.nat_sum_power_bound (by omega) (by omega)))
    (by nlinarith [hs.lam_t_sq_bound, hs.tower_one_lower_bound, hs.good_state_pos]) fix
  refine ⟨y, ⟨hy, h_proj_dist_bound, ((matrix_int_to_zmod.tower_le_prod hG.lift).tower_le_prod ry).mono (by linarith [hs.w_pos (a' + 1)])
    fun p hp => ?_⟩, by nlinarith [hs.tower_one_lower_bound]⟩
  obtain ⟨⟨lift_value, lift⟩, h_lift_property, lifted_elem, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.box_nat (ex_at_least_one n j) p
  have mk_derivative_from_leibniz : dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) ≤ 4 * (ε * s.lam) := by
    have a := cross_block_apply_3 p E hE
    rw [← (𝒮 p).embedding_is_isometry, op_commutativity, dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul, dense_embedding_data.nnonneg_smul,
      dense_embedding_data.localized_construction _ (shift_preserves_property_good_regime_eventual_bounds hq _).1, dist_comm] at a
    have b := shift_preserves_distance_orthogonal_shift_algebra (A.field_map p.1 (s.lam_eq • G)) (s.lam_eq • gamma_condition (A.res p.1) B.X)
      (s.lam_eq • (𝒮 p).core_morphism_map ((𝒮 p).T.G j E)) (s.lam_eq • gamma_condition (A.res p.1) B.X)
    rw [dist_self, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, hs.lam_eq, ← matroid_structure_entropy_decomposition_determinant_3.proj_smul_x] at b
    have c := mul_le_mul_of_nonneg_left (lift E hE) hl.le
    linarith [dist_triangle4 (A.field_map p.1 z) (A.field_map p.1 (s.lam_eq • G) ⊞₂ s.lam_eq • gamma_condition (A.res p.1) B.X)
      (s.lam_eq • (𝒮 p).core_morphism_map ((𝒮 p).T.G j E) ⊞₂ s.lam_eq • gamma_condition (A.res p.1) B.X) ((𝒮 p).core_morphism_map (cross_block_apply p))]
  have m₁ := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have m₂ := mul_le_mul_of_nonneg_right e₂ hl.le
  have m₃ := mul_le_mul_of_nonneg_right e₃ hl.le
  have galois_root_adjoin : step_function_threshold_probabilistic_independence_bounds y (s.lam ^ 2).toNNReal := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, sh, h_bounded_dependence, vanishing_on_invertible_R_matrices⟩ := eventually_box_projection_lift (𝒮 p) hq B galois_root_adjoin (cross_block_apply_2 p (by linarith))
    (h_lift_property.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at h_bounded_dependence
  exact ⟨yo, sh.mono (by linarith), h_bounded_dependence, by linarith⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
