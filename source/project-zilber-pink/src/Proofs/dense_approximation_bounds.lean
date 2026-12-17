module
public import Proofs.action_distance_split
import Proofs.noncollision_error_bounds
import Proofs.equidistribution_approximation
import Proofs.modular_lintegral_bounds
import Proofs.modular_lintegral_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.generic_truncation_bounds
public import Proofs.dense_approximation_bounds_2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space weight_data_structure_analytic_structural_axioms
private theorem injective_nat_cast_in_char_p_ring_probabilistic_independence_bounds (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem _root_.bounded_height_framework.schanuel_constants_2.dense_witness_existence (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)) (L : term_znkbkc W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, proper_analytic_action_data (pair_height_add E₁ E₂) →
    ∃ χ : step_function_structure_entropy_decomposition_determinant L.S, step_function_threshold_probabilistic_independence_bounds χ (s.lam ^ 2) ∧ L.integrated_degree χ ≠ ∞ ∧ (L.integrated_degree χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.eval_at_point_integrated_degree_energy (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (height_inv_real_le_two E₁ E₂ i) ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.dist_bound_for_truncated_map n C₀,
    bounded_height_framework.schanuel_constants_2.eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound,
    bounded_height_framework.schanuel_constants_2.eventually_coefficient_bounds_at_16_and_17,
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 2 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 3 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, left_kernel_of_one_minus_eps⟩ hl₂ hl2 p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast hl2.trans k₁
  have iterate_f_bound : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (J_sq_le_p h₀ (by linarith) p))
  have R₂ : (⌈s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)⌉₊ : ℝ) ≤ 2 * (s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) by positivity), show 1 ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) by nlinarith]
  have R₃ : (⌈s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(log_ratio_expr (bounded_height_framework.schanuel_constants_2.inv_sq s)) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, Z_satisfies_relation⟩ := approximation_height_bound_equidistribution_approximation L p.1 (by omega) (injective_nat_cast_in_char_p_ring_probabilistic_independence_bounds _ p.1 iterate_f_bound) (epsilon_lift T j E₁ E₂) ⌈s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.scaled_tower_distance_bound j hj _ _ c E₁ E₂ k₃ (injective_nat_cast_in_char_p_ring_probabilistic_independence_bounds _ p.1 iterate_f_bound) hE).trans <|
      calc 7 * s.lam * √(log_ratio_expr (bounded_height_framework.schanuel_constants_2.inv_sq s)) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (Z_satisfies_relation i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s))) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem _root_.bounded_height_framework.schanuel_constants_2.independent_approximation_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] (h_growth_bound_2 : 2 * a + 3 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1)
    [W.IsDense] (T : flat_sequence W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)) (L : term_znkbkc W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : saturation_set → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) (Y : saturation_set → ZMod q') (E : saturation_set → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S), approx_condition_A T j δ yo → proper_analytic_action_data X → proper_analytic_action_data E → Indep X (pair_height_add Y E) → stabilizer_of_coloring E y →
    dist y (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • T.G j E) ≤ s.sc_inv_lam_pow_c 17 →
    (∀ v ≤ s.sc_J_pow_floor C₀ + 1, probability_x (fun ω => lift_zmod_equidistribution_approximation p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      lift_zmod_equidistribution_approximation p.1 n (coprimality_of_Z_up X (fun ω => v * inv_apply_2 Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.sc_J_pow_floor C₀ + 1) => yo (coprimality_of_Z_up X fun ω => ((i : ℕ) + 1 : ℕ) * inv_apply_2 Y ω) ⊞₂ y
    (∀ i, step_function_threshold_probabilistic_independence_bounds (z i) (s.lam ^ 5) ∧ p_adic_norm_formula (z i) ≤ 2 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 * s.lam) → L.quadratic_energy_minimizer (fin_succ_cast_to_field _) (s.sc_inv_lam_pow_c 16) z ξ →
    step_function_threshold_probabilistic_independence_bounds ξ (s.lam ^ 5) → approx_condition_A T j (δ + (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a * s.lam) (transport_y_along_coloring X (preserves_truncation X (L.eval_at_point_integrated_degree_energy 0 ξ))) := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_main_estimate,
    bounded_height_framework.schanuel_constants_2.eventually_at_J_inv h₀,
    bounded_height_framework.schanuel_constants_2.dense_witness_existence n h₀,
    bounded_height_framework.schanuel_constants_2.dist_bound_for_truncated_map n C₀,
    bounded_height_framework.schanuel_constants_2.closeness_of_dense_maps_under_small_disagreement n C₀,
    bounded_height_framework.schanuel_constants_2.dist_bound_for_small_scale,
    bounded_height_framework.schanuel_constants_2.eventually_log_bound_by_t_cubed n h₀ (ex n 0 + 1) (by unfold ex; omega),
    bounded_height_framework.schanuel_constants_2.eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound,
    bounded_height_framework.schanuel_constants_2.eventually_coefficient_bounds_at_16_and_17,
    bounded_height_framework.schanuel_constants_2.eventually_sqrt_lower_bound_equidistribution_approximation_4 a (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_positive_parameters,
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 2 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))] with s splits lift_to_QD base_structure_exists
    h_modular_step mod h_log_bound_12 log ⟨_, hi⟩ ⟨_, eigenvalue_equation_for_P_e, _, hτ, _⟩ sum_val_inf ⟨h_threshold_pos, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX successor_x hy wrap z hz hξ range
  clear h_growth_bound_2
  let f : Fin (s.sc_J_pow_floor C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have h_exists_3 : stabilizer_of_coloring (pair_height_add Y E) y := successor_x.mono Z_satisfies_property_with_shift
  have frobenius_lift_degree_bound_result : ∀ i, stabilizer_of_coloring (pair_height_add X (pair_height_add Y E)) (z i) := fun i =>
    predicate_closed_under_addition_sieve_projection_bounds ((h.eqv.span_implies (linear_combination_preserves_independence_equidistribution_approximation hX iX (f i)).1).mono (shifted_sequence_satisfies_property (f i))) (h_exists_3.mono Z_satisfies_property_with_shift)
  have hs : displacement_bound_condition L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (lift_to_QD p) (fun i => ⟨frobenius_lift_degree_bound_result i, hz i⟩) hξ range
  have hu := membership_preserved_under_action L h_threshold_pos.le frobenius_lift_degree_bound_result hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ≤ s.lam ^ 2 := by nlinarith
  have h_coe_to_nnreal_3 : ((s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)).toNNReal : ℝ) = s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := Real.coe_toNNReal _ (by nlinarith)
  have coe_sq_eq : (((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2).toNNReal : ℝ) = (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(section_action_is_equiv_and_identity hX (holds_for_shifted X _)).1, fun X' hX' F hF residue_field_alg_inst => ?_, fun F F' hF => ?_⟩
  · refine (main_approximation_transfer_bound (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.sc_J_pow_floor C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)).toNNReal)
      (h_coe_to_nnreal_3.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => h_modular_step p W T j hj _ h_coe_to_nnreal_3.ge (h_coe_to_nnreal_3.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF residue_field_alg_inst).trans (by linarith)
    obtain ⟨χ, h_multilinear_2, fin, dg, Z_satisfies_relation⟩ := base_structure_exists p W T L j hj E₁ E₂ hE
    exact ⟨χ, h_multilinear_2.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg h_threshold_pos.le).trans eigenvalue_equation_for_P_e, Z_satisfies_relation⟩
  · refine (main_equidistribution_estimate_equidistribution_approximation h hX iX f h_exists_3 hu hs (a := ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [coe_sq_eq]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)), pow (show 2 ≤ 5 by norm_num)]
    · refine h_log_bound_12 _ _ (satisfies_probabilistic_independence_bounds_6 hX'.1) (by rw [coe_sq_eq]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [norm_sq_W_eq_H hX'.1, hX'.H, ZMod.card, coe_sq_eq]
      nlinarith
theorem _root_.bounded_height_framework.schanuel_constants_2.box_decomposition_approximation (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] (h_growth_bound_2 : 2 * a + 3 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (p : product_dimension_structure C₀ s.J) (analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p.1)
    (S : dense_embedding_data analytic_continuation_data n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)) (j : ℕ), j < n → ∀ (B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)))
    (yo : (saturation_set → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (map_to_V : analytic_continuation_data.M.F),
    approx_condition_A S.T j δ yo → step_function_threshold_probabilistic_independence_bounds (yo B.X) R → p_adic_norm_formula (yo B.X) ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 * s.lam → R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ≤ r * s.coefficient_true_branch 16 →
    (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 → step_function_periodic_bounded map_to_V (s.coefficient_true_branch 16) (r * s.coefficient_true_branch 16) →
    (∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Y) → dist map_to_V (S.core_morphism_map (yo B.X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2 ∧ step_function_threshold_probabilistic_independence_bounds u (R + 2 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) ∧
      approx_condition_A S.T j (δ + (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a * s.lam) (transport_y_along_coloring B.X (preserves_truncation B.X u)) ∧
      ∀ σ, Function.Injective (fin_succ_cast_to_field (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (scaled_frame_vector_probabilistic_independence_bounds_3 analytic_continuation_data.mass (fin_succ_cast_to_field _) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1) • map_to_V) σ 0) (S.core_morphism_map u) ≤ √(err σ) + e + 1 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.independent_approximation_bound n h₀ a (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.box_independence_eventually n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_at_J_inv h₀,
    bounded_height_framework.schanuel_constants_2.dist_bound_for_small_scale,
    bounded_height_framework.schanuel_constants_2.eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound,
    bounded_height_framework.schanuel_constants_2.eventually_coefficient_bounds_at_16_and_17,
    bounded_height_framework.schanuel_constants_2.eventually_positive_parameters,
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t n (bounded_height_framework.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ))]
    with s shadow hat lift_to_QD clip ⟨hw, hi⟩ ⟨coefficient_true_branch, _, lower_bound_2, hτ, eta_decay_rate⟩ ⟨h_threshold_pos, _, hπ⟩ ⟨ht, hl, left_kernel_of_one_minus_eps⟩ hn p analytic_continuation_data S j hj B yo δ R e r
    map_to_V h hR hm hr hr' hz he
  clear h_growth_bound_2
  obtain ⟨E, hE, residue_field_alg_instance, mem_pow_mul_E, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := nonempty_adic_completion_module S.W.M S.W.mass
  have hX := (indep_pair_iff_probabilistic_independence_bounds_3.1 (B.equiv_extension_preserves_injectivity (s.sc_field_size_at_least_two _ _ _) (s.sc_field_size_at_least_two _ _ _))).1
  have hR₀ : 0 ≤ R := (norm_nonneg_normed_cone_structure_3 _).trans (hR.ball_bounds S.W.mass).1
  have lt : 1 ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by nlinarith
  rw [coefficient_true_branch] at hr hr'
  have coe : ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s).toNNReal : ℝ) = (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := Real.coe_toNNReal _ (by linarith)
  set y := epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • (S.T.G j E).is_rat_trunc (bounded_height_framework.schanuel_constants_2.trace_norm_weight s).toNNReal
  have successor_x : stabilizer_of_coloring E y := measurable_smul_closed (fun g hg => by rw [trunc_commutes_with_smul, (S.T.G_satisfies_property j hj.le).eqv.span_implies hE.1 g hg]) _
  have ry : step_function_threshold_probabilistic_independence_bounds y (2 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := ((trunc_satisfies_truncation_predicate _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • S.T.G j E) ≤ s.sc_inv_lam_pow_c 17 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    refine clip _ _ (S.T.norm_moment_bound j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.norm_moment_bound j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have h_bounded_support : step_function_threshold_probabilistic_independence_bounds (yo B.X ⊞₂ y) (R + 2 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := hR.box ry
  have small : R + 2 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have matrix_int_to_zmod : ∀ i : Fin (s.sc_J_pow_floor C₀ + 1), step_function_threshold_probabilistic_independence_bounds (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := fun i =>
    (smul_preserves_truncation_and (δ := 0) _).1 h_bounded_support
  have select_by_onepoint : (fun i : Fin (s.sc_J_pow_floor C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.sc_J_pow_floor C₀ + 1) => yo (coprimality_of_Z_up B.X fun ω => ((i : ℕ) + 1 : ℕ) * inv_apply_2 B.Y ω) ⊞₂ y :=
    funext fun i => by rw [smul_add_distributive, h.eqv _ _ hX, B.variable_inl, successor_x _ (mem_pow_mul_E _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.chain_has_minimum (lift_to_QD p) h_threshold_pos (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ matrix_int_to_zmod
  obtain ⟨err, e₀, e₁, e₂⟩ := error_bound_for_injective_evaluation S L (ϑ := s.coefficient_true_branch 16) (r := r) (by rw [← NNReal.coe_pos, coefficient_true_branch]; exact h_threshold_pos) (lift_to_QD p) hJ₀
    (eta_decay_rate r hr').1 (by positivity) (by rw [coefficient_true_branch]; linarith) (fun i => B.g (i + 1)) h_bounded_support hz (coefficient_true_branch ▸ hξ)
  refine ⟨L.eval_at_point_integrated_degree_energy 0 ξ, err, e₀, e₁, (L.shift_preserves_boundedness_integrated_degree_energy 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 residue_field_alg_instance successor_x hy wrap (fun i => ?_) (select_by_onepoint ▸ hξ)
      (range.mono small)
    rw [← select_by_onepoint]
    refine ⟨(matrix_int_to_zmod i).mono small, ?_⟩
    rw [p_adic_norm_formula, ← smul_zero_eq_zero_indexed_family_kernel_3 (B.g (i + 1)), _root_.dist_smul, ← p_adic_norm_formula]
    nlinarith [add_subadditive_norm (yo B.X) y, (ry.ball_bounds S.W.mass).1]
  · have shift_isometry_applied := shift_preserves_distance_orthogonal_shift_algebra (yo B.X) (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.embedding_is_isometry] at shift_isometry_applied
    rw [coefficient_true_branch]
    linarith [dist_triangle map_to_V (S.core_morphism_map (yo B.X ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • S.T.G j E)) (S.core_morphism_map (yo B.X ⊞₂ y)), he E hE,
      (eta_decay_rate r hr').2]
end entropy_decomposition_determinant.probabilistic_independence_bounds
