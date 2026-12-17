module
public import Proofs.lattice_projection_estimate
import Proofs.equidistribution_embedding
import Proofs.equidistribution_approximation
import Proofs.lattice_valuation_bounds
import Proofs.lattice_valuation_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.generic_truncation_bounds
public import Proofs.eventually_approximation_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space weight_data_structure_analytic_structural_axioms
private theorem injective_nat_cast_in_char_p_ring_probabilistic_independence_bounds (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem _root_.bounded_height_framework_2.schanuel_constants_2.dense_witness_existence (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) (L : valuation_extension_structure W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    ∃ χ : step_function_structure_entropy_decomposition_determinant L.S, step_function_bounded_support_probabilistic_independence_bounds χ (s.lam ^ 2) ∧ L.integrated_degree χ ≠ ∞ ∧ (L.integrated_degree χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.eval_bind_one_eq_compose (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (linear_form_shift E₁ E₂ i) ⊞₂ epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.scaling_approximation_bound n C₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_and_lam_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_coefficient_bounds,
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 2 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 3 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, left_kernel_of_one_minus_eps⟩ hl₂ hl2 p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast hl2.trans k₁
  have scalar_mul_filtration_step : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (J_sq_le_prime h₀ (by linarith) p))
  have R₂ : (⌈s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⌉₊ : ℝ) ≤ 2 * (s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) by positivity), show 1 ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) by nlinarith]
  have R₃ : (⌈s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, of_target⟩ := main_approximation_theorem_equidistribution_approximation L p.1 (by omega) (injective_nat_cast_in_char_p_ring_probabilistic_independence_bounds _ p.1 scalar_mul_filtration_step) (local_height T j E₁ E₂) ⌈s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.distance_approximation_bound_convolution_shift_and_tower_norm_bounds j hj _ _ c E₁ E₂ k₃ (injective_nat_cast_in_char_p_ring_probabilistic_independence_bounds _ p.1 scalar_mul_filtration_step) hE).trans <|
      calc 7 * s.lam * √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (of_target i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s))) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_independence_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_growth_bound_2 : 2 * a + 3 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1)
    [W.IsDense] (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) (L : valuation_extension_structure W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : product_finite_type → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) (Y : product_finite_type → ZMod q') (E : product_finite_type → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S), approx_condition_A T j δ yo → proper_analytic_action_data X → proper_analytic_action_data E → Indep X (computable_pair_computable_function_closure_5_2 Y E) → stabilizer_of_fixed_point E y →
    dist y (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • T.G j E) ≤ s.sc_inv_lam_pow_c 17 →
    (∀ v ≤ s.sc_J_pow_floor C₀ + 1, probability_x (fun ω => project_x p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      project_x p.1 n (poly_aeval X (fun ω => v * term_inv Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.sc_J_pow_floor C₀ + 1) => yo (poly_aeval X fun ω => ((i : ℕ) + 1 : ℕ) * term_inv Y ω) ⊞₂ y
    (∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) (s.lam ^ 5) ∧ hermitian_norm (z i) ≤ 2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 * s.lam) → L.quadratic_energy_minimizer (fin_succ_cast_to_field _) (s.sc_inv_lam_pow_c 16) z ξ →
    step_function_bounded_support_probabilistic_independence_bounds ξ (s.lam ^ 5) → approx_condition_A T j (δ + (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam) (transport_point_along_coloring X (proj_onto_config_range X (L.eval_bind_one_eq_compose 0 ξ))) := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_main_estimate,
    bounded_height_framework_2.schanuel_constants_2.eventually_is_unit h₀,
    bounded_height_framework_2.schanuel_constants_2.dense_witness_existence n h₀,
    bounded_height_framework_2.schanuel_constants_2.scaling_approximation_bound n C₀,
    bounded_height_framework_2.schanuel_constants_2.dense_map_continuity n C₀,
    bounded_height_framework_2.schanuel_constants_2.distortion_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_log_bound_by_cubed_quantity n h₀ (ex n 0 + 1) (by unfold ex; omega),
    bounded_height_framework_2.schanuel_constants_2.eventually_and_lam_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_coefficient_bounds,
    bounded_height_framework_2.schanuel_constants_2.eventually_lower_bound_on_scaled_quantity a (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_bounds_on_sc,
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 2 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))] with s splits lift_to_QD def_X
    h_modular_step mod h_log_bound_9 log ⟨_, hi⟩ ⟨_, main_theorem_assembly_3, _, hτ, _⟩ sum_val_inf ⟨h_threshold_pos, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX fin_rank_congruence hy wrap z hz hξ range
  clear h_growth_bound_2
  let f : Fin (s.sc_J_pow_floor C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have h_exists_6 : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Y E) y := fin_rank_congruence.mono relation_right_projection
  have weighted_homogeneous_sum_height_bounds : ∀ i, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 X (computable_pair_computable_function_closure_5_2 Y E)) (z i) := fun i =>
    cond_set_closed_add ((h.eqv.holds_operator_norm_indicator_properties (compose_preserves_good_and_independent hX iX (f i)).1).mono (composed_variable_independent_of_sigma_algebra (f i))) (h_exists_6.mono relation_right_projection)
  have hs : bounded_orbit_point L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (lift_to_QD p) (fun i => ⟨weighted_homogeneous_sum_height_bounds i, hz i⟩) hξ range
  have hu := lattice_projection_preserves_membership L h_threshold_pos.le weighted_homogeneous_sum_height_bounds hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≤ s.lam ^ 2 := by nlinarith
  have h_coe_to_nnreal : ((s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)).toNNReal : ℝ) = s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.coe_toNNReal _ (by nlinarith)
  have coe_sq_eq : (((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2).toNNReal : ℝ) = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(equiv_and_proj_fixed_point hX (projection_is_fixed_point X _)).1, fun X' hX' F hF residue_field_alg_inst => ?_, fun F F' hF => ?_⟩
  · refine (main_equidistribution_result_equidistribution_approximation (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.sc_J_pow_floor C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)).toNNReal)
      (h_coe_to_nnreal.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => h_modular_step p W T j hj _ h_coe_to_nnreal.ge (h_coe_to_nnreal.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF residue_field_alg_inst).trans (by linarith)
    obtain ⟨χ, h_multilinear_2, fin, dg, of_target⟩ := def_X p W T L j hj E₁ E₂ hE
    exact ⟨χ, h_multilinear_2.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg h_threshold_pos.le).trans main_theorem_assembly_3, of_target⟩
  · refine (main_counting_estimate_with_clipping h hX iX f h_exists_6 hu hs (a := ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [coe_sq_eq]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)), pow (show 2 ≤ 5 by norm_num)]
    · refine h_log_bound_9 _ _ (local_section_satisfies_property hX'.1) (by rw [coe_sq_eq]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [gaussian_variance_eq_entropy hX'.1, hX'.H, ZMod.card, coe_sq_eq]
      nlinarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_box_approximation (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_growth_bound_2 : 2 * a + 3 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (witness_structure_algebraic_independence_closure : alg_closure_zmod_p_probabilistic_independence_bounds p.1)
    (S : dense_embedding_data witness_structure_algebraic_independence_closure n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) (j : ℕ), j < n → ∀ (B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)))
    (yo : (product_finite_type → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (integral_root_selector : witness_structure_algebraic_independence_closure.M.F),
    approx_condition_A S.T j δ yo → step_function_bounded_support_probabilistic_independence_bounds (yo B.X) R → hermitian_norm (yo B.X) ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 * s.lam → R + 3 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≤ r * s.coefficient_true_branch 16 →
    (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 → step_function_periodic_bounded integral_root_selector (s.coefficient_true_branch 16) (r * s.coefficient_true_branch 16) →
    (∀ E, zmod_equidistribution_main s E (term_inv B.Y) → dist integral_root_selector (S.map_2 (yo B.X ⊞₂ epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2 ∧ step_function_bounded_support_probabilistic_independence_bounds u (R + 2 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) ∧
      approx_condition_A S.T j (δ + (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam) (transport_point_along_coloring B.X (proj_onto_config_range B.X u)) ∧
      ∀ σ, Function.Injective (fin_succ_cast_to_field (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (scaled_frame_vector_probabilistic_independence_bounds_2 witness_structure_algebraic_independence_closure.mass (fin_succ_cast_to_field _) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1) • integral_root_selector) σ 0) (S.map_2 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_independence_bound n h₀ a (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.box_independence_eventually n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_is_unit h₀,
    bounded_height_framework_2.schanuel_constants_2.distortion_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_and_lam_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_coefficient_bounds,
    bounded_height_framework_2.schanuel_constants_2.eventually_bounds_on_sc,
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t n (bounded_height_framework_2.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ))]
    with s shadow hat lift_to_QD clip ⟨hw, hi⟩ ⟨coefficient_true_branch, _, lower_bound_2, hτ, digit_weight⟩ ⟨h_threshold_pos, _, hπ⟩ ⟨ht, hl, left_kernel_of_one_minus_eps⟩ hn p witness_structure_algebraic_independence_closure S j hj B yo δ R e r
    integral_root_selector h hR hm hr hr' hz he
  clear h_growth_bound_2
  obtain ⟨E, hE, residue_field_alg_instance, next_n_formula, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := nonempty_admissible_structure S.W.M S.W.mass
  have hX := (indep_pair_iff_probabilistic_independence_bounds_2.1 (B.bool_generator (s.sc_lower_bound_sc_parameter_definitions _ _ _) (s.sc_lower_bound_sc_parameter_definitions _ _ _))).1
  have hR₀ : 0 ≤ R := (sup_det_nonneg _).trans (hR.bounded_z_le_R S.W.mass).1
  have lt : 1 ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by nlinarith
  rw [coefficient_true_branch] at hr hr'
  have coe : ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s).toNNReal : ℝ) = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.coe_toNNReal _ (by linarith)
  set y := epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • (S.T.G j E).is_unit_dilation (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s).toNNReal
  have fin_rank_congruence : stabilizer_of_fixed_point E y := cond_set_closed_smul (fun g hg => by rw [group_action_commutes_with_scaling, (S.T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties hE.1 g hg]) _
  have ry : step_function_bounded_support_probabilistic_independence_bounds y (2 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := ((ball_of_z _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • S.T.G j E) ≤ s.sc_inv_lam_pow_c 17 := by
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, dist_comm]
    refine clip _ _ (S.T.norm_moment_bound j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.norm_moment_bound j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have h_bounded_support : step_function_bounded_support_probabilistic_independence_bounds (yo B.X ⊞₂ y) (R + 2 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := hR.box ry
  have small : R + 2 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have derivation_int_unique : ∀ i : Fin (s.sc_J_pow_floor C₀ + 1), step_function_bounded_support_probabilistic_independence_bounds (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := fun i =>
    (group_action_preserves_conditions (δ := 0) _).1 h_bounded_support
  have pair_from_finset : (fun i : Fin (s.sc_J_pow_floor C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.sc_J_pow_floor C₀ + 1) => yo (poly_aeval B.X fun ω => ((i : ℕ) + 1 : ℕ) * term_inv B.Y ω) ⊞₂ y :=
    funext fun i => by rw [smul_add_2, h.eqv _ _ hX, B.variable_inl, fin_rank_congruence _ (next_n_formula _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.existence_of_optimal_center (lift_to_QD p) h_threshold_pos (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ derivation_int_unique
  obtain ⟨err, e₀, e₁, e₂⟩ := parametrized_family_existence S L (ϑ := s.coefficient_true_branch 16) (r := r) (by rw [← NNReal.coe_pos, coefficient_true_branch]; exact h_threshold_pos) (lift_to_QD p) hJ₀
    (digit_weight r hr').1 (by positivity) (by rw [coefficient_true_branch]; linarith) (fun i => B.g (i + 1)) h_bounded_support hz (coefficient_true_branch ▸ hξ)
  refine ⟨L.eval_bind_one_eq_compose 0 ξ, err, e₀, e₁, (L.shift_preserves_radius_bound 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 residue_field_alg_instance fin_rank_congruence hy wrap (fun i => ?_) (pair_from_finset ▸ hξ)
      (range.mono small)
    rw [← pair_from_finset]
    refine ⟨(derivation_int_unique i).mono small, ?_⟩
    rw [hermitian_norm, ← primrec_compose_zero (B.g (i + 1)), _root_.dist_smul, ← hermitian_norm]
    nlinarith [norm_subadditive_sieve_projection_bounds (yo B.X) y, (ry.bounded_z_le_R S.W.mass).1]
  · have shift_isometry_applied := shift_isometry (yo B.X) (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.map_preserves_distance_core_morphism_isometry_2] at shift_isometry_applied
    rw [coefficient_true_branch]
    linarith [dist_triangle integral_root_selector (S.map_2 (yo B.X ⊞₂ epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • S.T.G j E)) (S.map_2 (yo B.X ⊞₂ y)), he E hE,
      (digit_weight r hr').2]
end entropy_decomposition_determinant.probabilistic_independence_bounds
