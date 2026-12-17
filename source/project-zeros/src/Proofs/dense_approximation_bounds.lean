module

public import Proofs.action_distance_split
import Proofs.noncollision_error_bounds
import Proofs.equidistribution_approximation
import Proofs.modular_lintegral_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space iterated_step

private theorem char_p_nat_cast_injective (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := by
  intro a b h
  simp only [Int.cast_natCast] at h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast A p).1 h)
    (a.2.trans_le hk) (b.2.trans_le hk))

theorem dense_walsh_approximation_eventually (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (p : divisibility_constraints_full C₀ s.J)
    (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense] (T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq) (L : term_znkbkc W.M W.mass) (j : ℕ),
    j < n → ∀ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) →
    ∃ χ : step_function_structure_entropy_decomposition_determinant L.S, step_function_threshold_probabilistic_independence_bounds χ (s.lam ^ 2) ∧ L.integrated_degree χ ≠ ∞ ∧ (L.integrated_degree χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.eval_at_point_integrated_degree_energy (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (span_scaled_element E₁ E₂ i) ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [dist_bound_for_truncated_map n C₀, lam_dominates_const_times_t_pow 2 2, u_eventually_positive_approximate_embedding_pairing, eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound] with s equivariant_data hl hpos h_ball_bound_2
  intro p W _ T L j hj E₁ E₂ hE
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_3⟩ := hpos
  have l1 : 1 ≤ s.lam := by linarith
  set k := ⌈s.lam⌉₊
  set R := ⌈s.lam * s.t⌉₊
  have derivation_value_valuation_bound : k ≤ (p.1 : ℕ) :=
    Nat.ceil_le.2 (h_compat_3.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  have unit_shift_lemma : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ s.lam by nlinarith).trans (Nat.le_ceil _)
  have nat_linear_bound : (k : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have filtered_roots : (R : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by nlinarith),
      show 1 ≤ s.lam * s.t by nlinarith]
  have galois_root_adjoin : (R : ℝ) ≤ s.lam ^ 2 := by nlinarith
  have hw : √(log_ratio_expr s.sc_v_eq_inv_log_j_sq) ≤ 1 / 10 := (Real.sqrt_le_sqrt h_ball_bound_2.1).trans_eq (by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  obtain ⟨χ, monic_eval_bound, chi_differentiable_at, h_equidist_bound, h_eventually_diff⟩ := approximation_height_bound_equidistribution_approximation L (p.1 : ℕ) (k := k) (by omega) (char_p_nat_cast_injective _ _ derivation_value_valuation_bound)
    (fun i : ℤ => T.q j (span_scaled_element E₁ E₂ i) ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E₂) R (τ := s.sc_inv_lam_pow_c 17) (β := 7 / 10)
    (fun i => equivariant_data p W T j hj R (by simpa using Nat.le_ceil _)
      (by simpa using galois_root_adjoin.trans (pow_le_pow_right₀ l1 (by norm_num))) E₁ E₂ i hE)
    (fun i => (T.scaled_tower_distance_bound j hj k _ i E₁ E₂ unit_shift_lemma (char_p_nat_cast_injective _ _ derivation_value_valuation_bound) hE).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ s.lam by linarith), Nat.le_ceil s.lam]))
  have ti1 : s.sc_inv_lam_pow_c 17 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ l1)
  refine ⟨χ, monic_eval_bound.mono galois_root_adjoin, chi_differentiable_at, h_equidist_bound.trans ?_, fun i => (h_eventually_diff i).trans (by linarith)⟩
  have := mul_le_mul nat_linear_bound (pow_le_pow_left₀ (Nat.cast_nonneg R) filtered_roots 2) (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (pow_nonneg (show 0 ≤ s.lam by linarith) 3)]

private theorem polynomial_nonvanishing_eventually (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in filter_at_infinity,
    ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense] (T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq)
    (L : term_znkbkc W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : product_finite_type → ZMod (s.S_bound n C₀ (ex n j + 1))) (Y : product_finite_type → ZMod q')
    (E : product_finite_type → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S), approx_condition_A T j δ yo → uniform_random_variable X → uniform_random_variable E → Indep X (shifted_pair Y E) → stabilizer_of_coloring E y →
    dist y (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E) ≤ s.sc_inv_lam_pow_c 17 →
    (∀ v ≤ s.sc_J_pow_floor C₀ + 1, probability_x (fun ω => lift_to_power p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      lift_to_power p.1 n (shift_label X (fun ω => v * lift_vec_to_O Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.sc_J_pow_floor C₀ + 1) => yo (shift_label X fun ω => ((i : ℕ) + 1 : ℕ) * lift_vec_to_O Y ω) ⊞₂ y
    (∀ i, step_function_threshold_probabilistic_independence_bounds (z i) (s.lam ^ 5) ∧ norm_from_origin (z i) ≤ 2 * s.t ^ 2 * s.lam) →
    L.quadratic_energy_minimizer (fin_succ_cast_to_field _) (s.sc_inv_lam_pow_c 16) z ξ →
    step_function_threshold_probabilistic_independence_bounds ξ (s.lam ^ 5) → approx_condition_A T j (δ + s.sc_inv_t_pow_a a * s.lam) (transport_y_along_coloring X (preserves_truncation X (L.eval_at_point_integrated_degree_energy 0 ξ))) := by
  filter_upwards [main_displacement_bound_eventually, eventually_at_J_inv h₀, dense_walsh_approximation_eventually n h₀, dist_bound_for_truncated_map n C₀, closeness_of_dense_maps_under_small_disagreement n C₀,
      dist_bound_for_small_scale, eventually_log_bound_by_t_cubed n h₀ (ex n 0 + 1), eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound, eventually_coefficient_bounds_at_16_and_17, eventually_sqrt_lower_bound_equidistribution_approximation_4 a, eventually_positive_parameters, u_eventually_positive_approximate_embedding_pairing,
      lam_dominates_const_times_t_pow 2 2]
    with s homogeneous_submodule_as_span derivation_vanishing_2 h_hom_bound nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat infimum_related_value hhi nonvanishing_log_representation h_ball_bound_2 h_shifted_arg_fin h_bilinear_bound_3 h_construction hpos linear_le_tower
  intro p W _ T L j hj q' X Y E yo δ y ξ h_approx_cond_14 hX hE h_not_in_ideal_3 hfy hy hwr z hz exists_orthogonal_nilpotent_element place_log_norm_eq
  obtain ⟨-, coe_to_nnreal_eq⟩ := h_ball_bound_2
  obtain ⟨-, total_coeff_degree, -, apply_bound_lemma, -⟩ := h_shifted_arg_fin
  obtain ⟨pow_k_eq_16, -, -⟩ := h_construction
  have l1 : 1 ≤ s.lam := by linarith [hpos.1, hpos.2.1]
  have pow_mono_x : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := fun h => pow_le_pow_right₀ l1 h
  let f : Fin (s.sc_J_pow_floor C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ :=
    fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have stabilizer_right_proj : stabilizer_of_coloring (shifted_pair Y E) y := hfy.mono indep_right
  have cubic_polynomial_log_height_main_inequality : ∀ i, stabilizer_of_coloring (shifted_pair X (shifted_pair Y E)) (z i) := fun i =>
    indep_add_mem ((h_approx_cond_14.eqv.span_implies (linear_combination_preserves_independence_equidistribution_approximation hX h_not_in_ideal_3 (f i)).1).mono (shifted_sequence_satisfies_property (f i))) (stabilizer_right_proj.mono indep_right)
  have hsplit : tensor_rank_existence L _ _ _ _ _ _ z _ :=
    homogeneous_submodule_as_span W L _ _ _ z ξ (derivation_vanishing_2 p) (fun i => ⟨cubic_polynomial_log_height_main_inequality i, hz i⟩) exists_orthogonal_nilpotent_element place_log_norm_eq
  have hu : stabilizer_of_coloring (shifted_pair X (shifted_pair Y E)) (L.eval_at_point_integrated_degree_energy 0 ξ) := membership_preserved_under_action L pow_k_eq_16.le cubic_polynomial_log_height_main_inequality exists_orthogonal_nilpotent_element 0
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith [hpos.2.1]
  have combined_param : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t :=
    Real.coe_toNNReal _ (by nlinarith [hpos.1])
  have tower_height_base : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(section_action_is_equiv_and_identity hX (holds_for_shifted X _)).1, fun X' hX' F hF residue_field_alg_inst => ?_, fun F F' hF => ?_⟩
  · have bound := main_approximation_transfer_bound (ε := Prod.snd) hj h_approx_cond_14 hX h_not_in_ideal_3 hE
      (fun i : Fin (s.sc_J_pow_floor C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hsplit hy (a := (s.lam * s.t).toNNReal)
      (combined_param.trans_le (lt.trans (pow_mono_x (by norm_num))))
      (fun E₁ E₂ c => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat p W T j hj _ combined_param.ge (combined_param.trans_le (lt.trans (pow_mono_x (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ h_k_exists_2 => by
        obtain ⟨χ, hχ, hfin, main_theorem_assembly_3, box_extension_bound⟩ := h_hom_bound p W T L j hj E₁ E₂ h_k_exists_2
        exact ⟨χ, hχ.mono (pow_mono_x (by norm_num)), hfin,
          (mul_le_mul_of_nonneg_left main_theorem_assembly_3 pow_k_eq_16.le).trans total_coeff_degree, box_extension_bound⟩)
      (fun i => hwr _ i.2) (infimum_related_value p W T j hj) X' hX' F hF residue_field_alg_inst
    linarith
  · have denominator_nonzero_modular_units_actions : (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam : ℝ) * ((s.t ^ 2).toNNReal : ℝ) ≤ s.lam ^ 5 := by
      rw [tower_height_base]
      nlinarith [mul_le_mul_of_nonneg_right coe_to_nnreal_eq (sq_nonneg s.t), pow_mono_x (show 2 ≤ 5 by norm_num)]
    have bound := main_equidistribution_estimate_equidistribution_approximation h_approx_cond_14 hX h_not_in_ideal_3 f stabilizer_right_proj hu hsplit denominator_nonzero_modular_units_actions (by linarith) (fun X' hX' => by
      refine hhi _ _ (satisfies_probabilistic_independence_bounds_6 hX'.1) (by rw [tower_height_base]; nlinarith [hpos.2.1, hpos.1]) ?_
      have hq := nonvanishing_log_representation (ex n j + 1) (by unfold ex; omega)
      rw [norm_sq_W_eq_H hX'.1, hX'.H, ZMod.card, tower_height_base]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ s.t by linarith [hpos.1])]) F F' hF
    linarith

theorem box_approximation_with_error_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in filter_at_infinity,
    ∀ (p : divisibility_constraints_full C₀ s.J) (weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p.1) (S : dense_embedding_data weight_bracket_coefficients n s.lam s.sc_v_eq_inv_log_j_sq) (j : ℕ), j < n →
    ∀ (B : Box (s.S_bound n C₀ (ex n j + 1)) (s.S_bound n C₀ (ex n j)))
    (yo : (product_finite_type → ZMod (s.S_bound n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (map_to_V : weight_bracket_coefficients.M.F),
    approx_condition_A S.T j δ yo → step_function_threshold_probabilistic_independence_bounds (yo B.X) R → norm_from_origin (yo B.X) ≤ s.t ^ 2 * s.lam →
    R + 3 * s.lam * s.t ≤ r * s.sigma_r_V 16 →
    (r : ℝ) * s.sigma_r_V 16 ≤ s.lam ^ 4 → step_function_periodic_bounded map_to_V (s.sigma_r_V 16) (r * s.sigma_r_V 16) →
    (∀ E, zmod_equidistribution_main s E (lift_vec_to_O B.Y) → dist map_to_V (S.core_morphism_map (yo B.X ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.sigma_r_V 16 : ℝ) ^ 2 ∧ step_function_threshold_probabilistic_independence_bounds u (R + 2 * s.lam * s.t) ∧
      approx_condition_A S.T j (δ + s.sc_inv_t_pow_a a * s.lam) (transport_y_along_coloring B.X (preserves_truncation B.X u)) ∧
      ∀ σ, Function.Injective (fin_succ_cast_to_field (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (scaled_frame_vector_probabilistic_independence_bounds_3 weight_bracket_coefficients.mass (fin_succ_cast_to_field _) (s.sigma_r_V 16) r (fun i => B.g (i + 1) • map_to_V) σ 0) (S.core_morphism_map u) ≤
          √(err σ) + e + 1 := by
  filter_upwards [polynomial_nonvanishing_eventually n h₀ a, eventually_exists_good_approximation n h₀, eventually_at_J_inv h₀, dist_bound_for_small_scale, eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound, eventually_coefficient_bounds_at_16_and_17,
      eventually_positive_parameters, u_eventually_positive_approximate_embedding_pairing, t_eventually_ge_const n]
    with s vanishing_proof apply_extension derivation_vanishing_2 hhi h_ball_bound_2 h_shifted_arg_fin h_construction hpos alternative_bound_from_bundle_holds
  intro p weight_bracket_coefficients S j hj B yo δ R e r map_to_V h_approx_cond_14 hR h_red h_size_bound_5 h_r_le_r_pow4 hzb box_extension_bound
  have := S.dense
  obtain ⟨hw, coe_to_nnreal_eq⟩ := h_ball_bound_2
  obtain ⟨h_log_height_bound, -, h_witness_9, apply_bound_lemma, h_m_le_n_3⟩ := h_shifted_arg_fin
  obtain ⟨pow_k_eq_16, -, hπ⟩ := h_construction
  obtain ⟨height_of_pair_u_one, main_result_with_hypotheses_padic_matrix_lie_algebra, htJ⟩ := hpos
  rw [h_log_height_bound] at h_size_bound_5 h_r_le_r_pow4
  obtain ⟨h_pair_result, power_simplify⟩ := h_m_le_n_3 r h_r_le_r_pow4
  obtain ⟨E, hE, hXE, h_witt_in_filter, hwr⟩ := apply_extension p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := nonempty_adic_completion_module S.W.M S.W.mass
  have hX := (indep_pair_iff_probabilistic_independence_bounds_3.1 (B.unit_interval_measure (s.sc_field_size_at_least_two _ _ _) (s.sc_field_size_at_least_two _ _ _))).1
  have pair_relation_def : 0 ≤ R := (norm_nonneg_normed_cone_structure_3 _).trans (hR.ball_bounds S.W.mass).1
  have valuation_lt_one_preserved_valuation_transcendence_basis_3 : 1 ≤ s.lam * s.t := by nlinarith
  have product_bound_theta_110 : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • (S.T.G j E).is_rat_trunc s.t.toNNReal
  have successor_x : stabilizer_of_coloring E y :=
    scalar_mul_preserves_vanishing (fun g hg => by rw [trunc_commutes_with_smul, (S.T.G_satisfies_property j hj.le).eqv.span_implies hE.1 g hg]) _
  have ry : step_function_threshold_probabilistic_independence_bounds y (2 * s.lam * s.t) := by
    refine ((trunc_satisfies_truncation_predicate _ _).smul _).mono ?_
    rw [product_bound_theta_110]
    exact mul_le_mul_of_nonneg_right coe_to_nnreal_eq (by linarith)
  have vanishing_on_invertible_R_matrices : dist y (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • S.T.G j E) ≤ s.sc_inv_lam_pow_c 17 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    have hG := S.T.norm_moment_bound j hj.le E hE.1
    refine hhi _ _ hG.2 (by rw [product_bound_theta_110]; nlinarith) ?_
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.2 hj.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) j))
      (show (0 : ℝ) ≤ 100 * s.t by linarith)
    rw [hG.1, product_bound_theta_110]
    nlinarith
  set w := yo B.X ⊞₂ y with h_w_def
  have h_bounded_support : step_function_threshold_probabilistic_independence_bounds w (R + 2 * s.lam * s.t) := hR.box ry
  have etale_lifting_2 : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    have := pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)
    nlinarith
  have derivation_int_unique : ∀ i : Fin (s.sc_J_pow_floor C₀ + 1), step_function_threshold_probabilistic_independence_bounds (B.g (i + 1) • w) (R + 2 * s.lam * s.t) :=
    fun i => (smul_preserves_truncation_and (δ := 0) _).1 h_bounded_support
  have rel_update : (fun i : Fin (s.sc_J_pow_floor C₀ + 1) => B.g (i + 1) • w) =
      fun i : Fin (s.sc_J_pow_floor C₀ + 1) => yo (shift_label B.X fun ω => ((i : ℕ) + 1 : ℕ) * lift_vec_to_O B.Y ω) ⊞₂ y := by
    funext i
    rw [h_w_def, smul_add_distributive, h_approx_cond_14.eqv _ _ hX, B.variable_inl, successor_x _ (h_witt_in_filter _)]
  obtain ⟨ξ, hξ, h_xi_in_r⟩ := L.chain_has_minimum (derivation_vanishing_2 p) pow_k_eq_16 (by linarith)
    (by
      have : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
      nlinarith [pow_nonneg (show 0 ≤ s.lam by linarith) 5]) _ derivation_int_unique
  obtain ⟨err, e0, e1, e2⟩ := Z_F_property S L (ϑ := s.sigma_r_V 16) (r := r)
    (by rw [← NNReal.coe_pos, h_log_height_bound]; exact pow_k_eq_16)
    (derivation_vanishing_2 p) (inv_nonneg.2 (by linarith)) h_pair_result (by linarith)
    (by rw [h_log_height_bound]; linarith) (fun i => B.g (i + 1)) h_bounded_support hzb (h_log_height_bound ▸ hξ)
  refine ⟨L.eval_at_point_integrated_degree_energy 0 ξ, err, e0, e1, (L.shift_preserves_boundedness_integrated_degree_energy 0).2 h_xi_in_r, ?_, fun σ hσ => (e2 σ hσ).trans ?_⟩
  · rw [rel_update] at hξ
    refine vanishing_proof p S.W S.T L j hj B.X B.Y E yo δ y ξ h_approx_cond_14 hX hE.1 hXE successor_x vanishing_on_invertible_R_matrices hwr (fun i => ?_) hξ
      (h_xi_in_r.mono etale_lifting_2)
    dsimp only
    rw [← congrFun rel_update i, norm_from_origin, ← smul_zero_eq_zero_indexed_family_kernel_3 (B.g (i + 1)), _root_.dist_smul, ← norm_from_origin]
    exact ⟨(derivation_int_unique i).mono etale_lifting_2, by nlinarith [norm_subadditive_norm_group_action_properties (yo B.X) y, (ry.ball_bounds S.W.mass).1]⟩
  · have d1 := op_lipschitz (yo B.X) (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.embedding_is_isometry] at d1
    rw [h_log_height_bound]
    linarith [dist_triangle map_to_V (S.core_morphism_map (yo B.X ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • S.T.G j E)) (S.core_morphism_map w),
      box_extension_bound E hE]

end entropy_decomposition_determinant.probabilistic_independence_bounds
