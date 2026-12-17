module

public import Proofs.rational_approximation_shadowing
public import Proofs.inductive_density_approximation
import Proofs.sieve_approximation_growth_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

def Sc.ceil_t_pow (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem inductive_step_combining_approximations (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity,
    ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.apply_martingale_transform j α) (z / 2 + s.sc_log_nat_ceil_bound n C₀) ε₁ D₁ →
    rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floor_exp_half z)) ε₂ D₂ →
    s.ceil_t_pow κ * (ε₁ + ε₂) ≤ √(log_ratio_expr s.sc_v_eq_inv_log_j_sq) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 →
    D₂ ≤ s.J ^ 2 / 2 →
    rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.apply_martingale_transform j (α - 1 / s.ceil_t_pow κ)) z
      (ε₁ + ε₂ + 2 * s.sc_v_eq_inv_log_j_sq * √(log_ratio_expr s.sc_v_eq_inv_log_j_sq) / s.ceil_t_pow κ + s.sc_inv_t_pow_a (κ + 5))
      (D₁ + D₂ + s.sc_bound_coefficient * Real.log (floor_exp_half z) + s.lam ^ C') := by
  obtain ⟨C', hd⟩ := symmetry_extension.exists_approximation_with_log_bound (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [hd, symmetry_extension.ceil_pow_nat_bound (κ := κ) (by omega)] with s hd ⟨h5, _, h2⟩ 𝒮 j hj
  exact hd 𝒮 j (s.ceil_t_pow κ) hj h5 h2

omit hA in
theorem base_approximation_existence {j a c : ℕ} (hj : j ≤ n) (h : eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j (a + 1) c)
    (hA : good_curve_structure d C) : ∀ᶠ s : Sc in filter_at_infinity,
    ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (z : ℝ), s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ 30 * s.sc_log_nat_ceil_bound n C₀ →
    rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) z (s.sc_inv_t_pow_a a) (s.lam ^ c) := by
  filter_upwards [h, symmetry_extension.eventually_main_relation (n := n) hA h₀, equidistribution_bound_probabilistic_independence_bounds.approximation_implies_eventually_probabilistic_independence_bounds n (C₀ := C₀) (by omega),
    eventually_bounded_quantities n (C₀ := C₀) (by omega), decay_inequality_probabilistic_independence_bounds_2 2 0 a, dominates_probabilistic_independence_bounds 1 (a + 1), eventually_positive_antitone_sequences_probabilistic_independence_bounds, J_eventually_ge_const 1, t_eventually_ge_const 0]
    with s h tr approximation_implies_eventually_probabilistic_independence_bounds ⟨hΔ, _, _⟩ h2 hti ⟨_, anti, _⟩ left_kernel_of_one_minus_eps ht 𝒮 z hz hz'
  have hz₀ : 0 ≤ z := by linarith
  have hb : (1 : ℝ) ≤ s.pred_B n C₀ := (one_le_pow₀ left_kernel_of_one_minus_eps).trans (Nat.le_ceil _)
  have log_height_upper_bound_height_bounds_and_monotonicity : Real.exp z ≤ s.S_bound n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp (30 * s.sc_log_nat_ceil_bound n C₀) := Real.exp_le_exp.2 hz'
      _ = Real.exp (s.sc_log_nat_ceil_bound n C₀) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (s.pred_B n C₀ : ℝ) ^ 30 := by rw [Sc.sc_log_nat_ceil_bound, Real.exp_log (by linarith)]
      _ ≤ (s.pred_B n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ hb (by unfold ex; omega)
      _ ≤ s.S_bound n C₀ (ex n j) := by simp only [Sc.S_bound]; push_cast; linarith
  have hL := satisfies_approximation (J := s.J) (by linarith) hz₀ 0
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (approximation_implies_eventually_probabilistic_independence_bounds z _ hz hL) fun ω => (bounded_by_exp_z hz₀ 0 ω).trans log_height_upper_bound_height_bounds_and_monotonicity
  exact tr 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.G_satisfies_property j hj).eqv, (𝒮 p).T.g_monotone_in_gamma_and_level j hj⟩) hz hL hy hl
    (anti (by omega)) (by norm_num at h2 hti; linarith)

theorem inductive_parameter_transfer (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    eventually_rational_approximation_probabilistic_independence_bounds d n C₀ (j + 1) a c → bounded_rational_shadowing d n C₀ C₁ j a c →
    bounded_rational_shadowing d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨C₂, hdb⟩ := inductive_step_combining_approximations (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := symmetry_extension.growth_bound_existence_sieve_approximation_bounds_2 n h₀ C₁ c C₂
  refine ⟨M + 1, fun aeval_homogeneous_scaling_span_integrality_transcendence log_height_upper_bound_height_bounds_and_monotonicity => ?_⟩
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  filter_upwards [hdb, hM, base_approximation_existence h₀ (a := a' + 3 + 5) hj aeval_homogeneous_scaling_span_integrality_transcendence hA, log_height_upper_bound_height_bounds_and_monotonicity, symmetry_extension.eventually_bounded_by_exponential C₁,
    symmetry_extension.ceil_pow_nat_bound (κ := a' + 3) (by omega), symmetry_extension.key_inequality_bound_sieve_approximation_bounds_2 (n := n) (by omega) (a' + 3),
    symmetry_extension.recursive_inequality_bound_sieve_approximation_bounds_2 a', eventually_bounded_quantities n (C₀ := C₀) (by omega), eventually_positive_antitone_sequences_probabilistic_independence_bounds, symmetry_extension.eventually_lo_product_bounds, u_eventually_positive_approximate_embedding_pairing]
    with s hdb ⟨hM₁, hM₂⟩ base log_height_upper_bound_height_bounds_and_monotonicity not_indep_x ⟨hgk_component, theorem_implies, transfer_prop_a⟩ h_sum_bound_3 multi_index_state_construction ⟨hΔ, _, _⟩ ⟨pos, _⟩ ⟨σ, _⟩
      ⟨ht, hl, _⟩ 𝒮 z hz hzJ
  have h_five_le_ceil_pow : (5 : ℝ) ≤ (s.ceil_t_pow (a' + 3) : ℝ) := by unfold Sc.ceil_t_pow; exact_mod_cast hgk_component
  set k : ℝ := ((s.ceil_t_pow (a' + 3) : ℕ) : ℝ)
  have w_bound_2 : 0 ≤ s.lam ^ M := pow_nonneg (by linarith) _
  replace σ : 0 ≤ s.sc_bound_coefficient := σ
  have h_aeval_witt_jacobian : 0 ≤ s.sc_log_nat_ceil_bound n C₀ := by linarith
  have hcM : s.lam ^ c ≤ s.lam ^ M := by
    have := mul_nonneg σ (mul_nonneg n.cast_nonneg (show 0 ≤ s.sc_log_nat_ceil_bound n C₀ + 1 by linarith))
    linarith [pow_nonneg (show 0 ≤ s.lam by linarith) C₂]
  have h_log_height_le : ∀ r < ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr.le).trans (Nat.floor_le (by linarith))
  have key := symmetry_extension.inductive_property_with_halving (Δ := s.sc_log_nat_ceil_bound n C₀) (Z := C₁ * s.J) (h := 1 / k)
    (N := ⌊5 * s.t⌋₊) (P := fun r α z => rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.apply_martingale_transform j α) z
      (symmetry_extension.sieve_decay_power s (a' + 3) k r) (s.sc_bound_coefficient * (j + 1) * z + (r + 1) * s.lam ^ M))
    (by linarith) (by positivity) (fun r z h₁ h₂ => by
      have e := base 𝒮 z (by linarith) h₂
      simp only [symmetry_extension.t_operator_at_one]
      refine symmetry_extension.relation_monotone_in_params_sieve_approximation_bounds_2 e ?_ ?_
      · have := pos (a' + 3 + 6); have := pos (a' + 3 + 5); have : 0 ≤ s.sc_v_eq_inv_log_j_sq := sq_nonneg _
        exact le_add_of_nonneg_right (by positivity)
      · have : 0 ≤ s.sc_bound_coefficient * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
        nlinarith [r.cast_nonneg (α := ℝ)]) (fun r hr α z h₁ h₂ hα₁ hα₂ hP => by
      obtain ⟨-, hq₁, hq₂⟩ := symmetry_extension.exp_function_log_bounds (z := z) (by linarith)
      have sup_icIci_family := (multi_index_state_construction k r theorem_implies r.cast_nonneg (h_log_height_le r hr)).1
      have e₂ := log_height_upper_bound_height_bounds_and_monotonicity 𝒮 (z - Real.log (floor_exp_half z)) (by linarith) (by linarith)
      have D₁ := (hM₂ (j + 1) (z / 2 + s.sc_log_nat_ceil_bound n C₀) r hjn (by linarith) (by linarith) (h_log_height_le r hr)).2
      have D₂ := (hM₂ j (z - Real.log (floor_exp_half z)) 0 (by linarith) (by linarith) (by linarith)
        (by linarith)).2
      have e := hdb 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) hα₂ hP e₂
        (h_sum_bound_3 k r (by linarith) transfer_prop_a (h_log_height_le r hr)) D₁ (by linarith)
      refine symmetry_extension.relation_monotone_in_params_sieve_approximation_bounds_2 e (le_of_eq (by unfold symmetry_extension.sieve_decay_power; push_cast; ring)) ?_
      have sc := mul_le_mul_of_nonneg_left (symmetry_extension.linear_combination_inequality_sieve_approximation_bounds_2 (j := j) (n := n)
        (Δ := s.sc_log_nat_ceil_bound n C₀) (by positivity) hjn h_aeval_witt_jacobian hq₁ hq₂) σ
      push_cast
      linear_combination sc + hM₁)
  obtain ⟨α, hα₁, hα₂, hfin⟩ := key _ le_rfl z hz hzJ
    (hzJ.trans (not_indep_x.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  have ⟨sup_icIci_family, fin⟩ := multi_index_state_construction k _ theorem_implies (Nat.cast_nonneg _) (Nat.floor_le (by linarith))
  intro L hL
  obtain ⟨y, hy, hlift⟩ := hfin L hL
  refine ⟨y, hy.mono le_rfl ?_, weight_exception_sum_bound.mono hlift ?_ fun p H E hE => ?_⟩
  · have := (hM₂ j z _ (by linarith) (by linarith) hzJ (Nat.floor_le (by linarith))).1
    push_cast; linarith
  · linarith [show 0 ≤ (⌊5 * s.t⌋₊ : ℝ) * (1 / k) * √(log_ratio_expr s.sc_v_eq_inv_log_j_sq) by positivity]
  refine (dist_triangle _ ((𝒮 p).core_morphism_map ((𝒮 p).T.apply_martingale_transform j α E)) _).trans ?_
  rw [dense_embedding_data.embedding_is_isometry, symmetry_extension.dist_T_G_formula (𝒮 p).T hj ⟨by linarith, hα₂⟩ hE.1]
  nlinarith [H E hE, Real.sqrt_nonneg (log_ratio_expr s.sc_v_eq_inv_log_j_sq)]

theorem base_case_approximation_probabilistic_independence_bounds (C₁ : ℝ) (a : ℕ) : bounded_rational_shadowing d n C₀ C₁ 0 a 0 := by
  filter_upwards [eventually_positive_antitone_sequences_probabilistic_independence_bounds, t_eventually_ge_const 0] with s ⟨hp, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.zero_2 hA).mono (by linarith) (by simp), weight_exception_sum_bound.dense_from_universal (hp a).le fun p E h => ?_⟩
  simpa [norm_eq_zero_iff_normed_cone_structure.1 ((restriction_preserves_invariants p.1 0).2.trans norm_zero_normed_cone_structure_3), (𝒮 p).T.G_at_zero_vanishes E h.1, dense_embedding_data.zero_probabilistic_independence_bounds]
    using (hp a).le

end entropy_decomposition_determinant.probabilistic_independence_bounds
