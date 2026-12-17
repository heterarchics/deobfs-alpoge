module

public import Proofs.sieve_approximation_bounds_2
public import Proofs.inductive_density_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

theorem relation_monotone_in_params_sieve_approximation_bounds_2 {s : Sc} {𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : rational_shadowing_existence d 𝒮 x z ε D) (hε : ε ≤ ε') (hD : D ≤ D') : rational_shadowing_existence d 𝒮 x z ε' D' := fun L hL => by
  obtain ⟨y, hy, hl⟩ := h L hL
  exact ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem exp_function_log_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ floor_exp_half z ∧ z / 2 - 1 ≤ Real.log (floor_exp_half z) ∧ Real.log (floor_exp_half z) ≤ z / 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : (1 : ℝ) ≤ floor_exp_half z :=
    by exact_mod_cast Nat.le_floor (by exact_mod_cast h1 : ((1 : ℕ) : ℝ) ≤ _)
  have below : Real.exp (z / 2) < floor_exp_half z + 1 := Nat.lt_floor_add_one _
  have e2 := Real.add_one_le_exp (1 : ℝ)
  refine ⟨by exact_mod_cast hQ, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith
  · exact (Real.log_le_log (one_pos.trans_le hQ) (Nat.floor_le (by linarith))).trans_eq
      (Real.log_exp _)

variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem induced_hom : ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) x (y : A.M.F) (L : saturation_set → ℤ)
    (z ς e ε D : ℝ), (∀ p, Eqv (x p) ∧ Le (x p) (gamma_condition (𝒮 p).W)) → s.sc_log_nat_ceil_bound n C₀ ≤ z →
    equidistribution_bound_probabilistic_independence_bounds s.J z L → IsRat d y (s.t + 1) D → reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x L → ς ≤ ε → e + s.sc_inv_lam_pow_c 1 ≤ ε →
    rational_shadowing_existence d 𝒮 x z ε D := by
  filter_upwards [equidistribution_bound_probabilistic_independence_bounds.nilpotent_vector_in_span n (C₀ := C₀) (by omega), perturbation_of_relation (A := A) (n := n) h₀ 1]
    with s nilpotent_vector_in_span Z_satisfies_relation 𝒮 x y L z ς e ε D hx hz hL hy lift h_mono_3 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (Z_satisfies_relation 𝒮 ς e _ x _ L' hx (nilpotent_vector_in_span z L' hz hL') hg
    (lift.g (fun p => (hx p).1) hL.unit_avoidance_subset g)).mono h_mono_3 he⟩

theorem diophantine_approximation_with_error_bound (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (j : ℕ)
    (α z ς e ε D : ℝ) (L : saturation_set → ℤ) (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n →
    α ∈ Set.Icc (0 : ℝ) 1 → s.sc_log_nat_ceil_bound n C₀ ≤ z → equidistribution_bound_probabilistic_independence_bounds s.J z L → IsRat d w (s.lam ^ C₁) D →
    D ≤ 2 * s.J ^ 2 → (weight_exception_sum_bound ς fun p => dist (A.field_map p.1 w) ((𝒮 p).core_morphism_map (u p)) ≤ e) →
    (∀ p E, zmod_equidistribution_main s E L → dist (preserves_truncation L (u p)) ((𝒮 p).T.apply_martingale_transform j α E) ≤ s.sc_inv_lam_pow_c 1) →
    ς + s.sc_inv_lam_pow_c 1 ≤ ε → e + 4 * s.sc_inv_lam_pow_c 1 ≤ ε → ε ≤ 1 / 2 →
    rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.apply_martingale_transform j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hC'⟩ := existence_of_good_approximant_probabilistic_independence_bounds (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', rational_approximation_step_probabilistic_independence_bounds_5 (n := n) hA h₀ 1, induced_hom (n := n) hA h₀,
    equidistribution_bound_probabilistic_independence_bounds.nilpotent_vector_in_span n (C₀ := C₀) (by omega), g_and_w_positive_antitone, eventually_c_le_lam 1, eventually_sieve_approximation_bounds_2, eventually_c_le_t (n + 1)]
    with s proj clip move nilpotent_vector_in_span ⟨_, _, tpos, anti⟩ hl holds_for_small_eta ht 𝒮 j α z ς e ε D L w u hj hα hz hL hw hD
      Z_satisfies_relation hpr h_mono_3 he hε
  obtain ⟨w', hw', -, red⟩ := proj 𝒮 L w _ D u hL.unit_avoidance_subset hw (pow_le_pow_right₀ hl C₁.le_succ) hD
  have small : s.sc_inv_lam_pow_c (C₁ + 1) ≤ s.sc_inv_lam_pow_c 1 := anti (by omega)
  have lift : reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (ς + s.sc_inv_lam_pow_c (C₁ + 1)) (e + s.sc_inv_lam_pow_c (C₁ + 1) + s.sc_inv_lam_pow_c 1) w'
      (fun p => (𝒮 p).T.apply_martingale_transform j α) L := weight_exception_sum_bound.mono (Z_satisfies_relation.tower_le_prod red) le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have h₃ := hpr p E hE
    rw [← (𝒮 p).embedding_is_isometry] at h₃
    linarith [dist_triangle (A.field_map p.1 w') ((𝒮 p).core_morphism_map (preserves_truncation L (u p)))
      ((𝒮 p).core_morphism_map ((𝒮 p).T.apply_martingale_transform j α E))]
  have one : √(n * log_ratio_expr s.inv_sq) ≤ 1 := by
    have hu : s.t⁻¹ * s.t = 1 := inv_mul_cancel₀ (by linarith)
    have : (n : ℝ) * s.t⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
    exact Real.sqrt_le_one.2 ((mul_le_mul_of_nonneg_left holds_for_small_eta.le_good_regime_parameter_bounds n.cast_nonneg).trans this)
  obtain ⟨y, hy, opaque_theorem_in_namespace_Y⟩ := clip 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.interpolation_bound_convolution_shift_and_tower_norm_bounds j hj α hα E hE).1,
    (norm_bound_of_T _ hj hα (by linarith [holds_for_small_eta.h_eta_bound_5, holds_for_small_eta.pos]) hE).trans one,
    ((t_operator_convex_combination_property _ hj hα).valid_implies_well_formed E hE).step_mean⟩) (nilpotent_vector_in_span z L hz hL) (by linarith) (by linarith [tpos 1]) hw' lift
  exact move 𝒮 _ y L z _ _ ε _ (fun p => ⟨(t_operator_convex_combination_property _ hj hα).eqv, le_threshold_bound _ hj hα⟩) hz hL hy opaque_theorem_in_namespace_Y
    (by linarith) (by linarith)

set_option maxHeartbeats 400000 in
theorem doubling (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (j k : ℕ),
    j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.sc_log_nat_ceil_bound n C₀ ≤ z →
    z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.apply_martingale_transform j α) (z / 2 + s.sc_log_nat_ceil_bound n C₀) ε₁ D₁ →
    rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floor_exp_half z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(log_ratio_expr s.inv_sq) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.apply_martingale_transform j (α - 1 / k)) z
      (ε₁ + ε₂ + 2 * s.inv_sq * √(log_ratio_expr s.inv_sq) / k + s.scaled_lambda (κ + 5))
      (D₁ + D₂ + s.sc_bound_coefficient * Real.log (floor_exp_half z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Filter.Eventually.of_forall fun s 𝒮 j k hj => absurd hj j.not_lt_zero⟩
  obtain ⟨C₂, fibre⟩ := main_approximation_refined hA h₀ C₁ κ
  obtain ⟨C₃, extend_differentiable_off_finite_set⟩ := diophantine_approximation_with_error_bound (n := n) hA h₀ 4
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [fibre, extend_differentiable_off_finite_set, eventually_inequality n (C₀ := C₀) (by omega), combined_distance_bound n h₀ 1,
    equidistribution_bound_probabilistic_independence_bounds.nilpotent_vector_in_span n (C₀ := C₀) (by omega), asymptotic_bound_triple hn κ, eventually_sieve_approximation_bounds_2, eventually_sqrt_bounds_sieve_approximation_bounds_2_3, eventually_lo_product_bounds, g_and_w_positive_antitone,
    eventually_lam_one_le 16 (κ + 5), eventually_c_le_t 4, aeval_bind1_substitution_eq 2 κ, eventually_c_le_lam 2, lam_pow_a_le_j_eventually (2 * C₁) 1, lam_pow_a_le_j_eventually 2 C₂, eventually_c_le_J 4,
    triple_bound_on_w_and_v n (C₀ := C₀) (by omega)]
    with s fibre extend_differentiable_off_finite_set vars loc nilpotent_vector_in_span ⟨b₁, _, _⟩ holds_for_small_eta theta_series_eq sl ⟨_, _, h_equivariant_submodule, _⟩ h_shift_3 ht hlt hl hJC hJ2
      left_kernel_of_one_minus_eps padic_lie_hyp 𝒮 j k hj hk theorem_implies α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h_factorization_8 y_exists_2 hε obtain_extra_2 d_bound
  have norm_nonneg_z : 0 ≤ z := by linarith [padic_lie_hyp.1]
  obtain ⟨h_q_plus_one_bound, -, h_log_bound_7⟩ := exp_function_log_bounds norm_nonneg_z
  have h_log_eq : 0 ≤ Real.log (floor_exp_half z) := Real.log_nonneg (by exact_mod_cast h_q_plus_one_bound)
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 1 / (k : ℝ) ≤ 1 / 5 := by gcongr
  have hk₁ : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hα₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hk₁.1]⟩
  obtain ⟨l', hl'⟩ := exists_element_not_in_finset (2 * ⌊Real.exp (z - Real.log (floor_exp_half z))⌋₊ + 1)
    {box_level_from_exponential (z / 2 + s.sc_log_nat_ceil_bound n C₀) 0}
  have V := vars z 0 l' hz fun e => hl' (Finset.mem_singleton.2 e.symm)
  dsimp only at V
  obtain ⟨hL, shift, hat⟩ := V
  have approximation_step_ten := satisfies_approximation (J := s.J) (z := z / 2 + s.sc_log_nat_ceil_bound n C₀) (by linarith) (by linarith) 0
  have sY := satisfies_approximation (J := s.J) (z := z - Real.log (floor_exp_half z)) (by linarith) (by linarith) l'
  obtain ⟨y₁, r₁, l₁⟩ := h_factorization_8 _ approximation_step_ten
  obtain ⟨y₂, r₂, l₂⟩ := y_exists_2 _ sY
  generalize shifted_index_map (z / 2 + s.sc_log_nat_ceil_bound n C₀) 0 = X at *
  generalize shifted_index_map (z - Real.log (floor_exp_half z)) l' = Y at *
  choose g hg using fun v : Fin k => shift (negated_fin_embedding k v) (by
    rw [negated_fin_embedding, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg v.1.cast_nonneg]
    exact (show ((v : ℕ) : ℝ) ≤ k by exact_mod_cast v.2.le).trans (theorem_implies.trans hlt))
  choose E' h_indep_surj h_surj_6 h_extend_finite using hat
  choose E₁ E₂ u₁₂ Z_satisfies_relation proj using fun p : product_dimension_structure C₀ s.J => loc p (𝒮 p).W ((𝒮 p).T.apply_martingale_transform j (α - 1 / k))
    ((𝒮 p).T.apply_martingale_transform j (1 / k)) _ _ _ (E' p) (t_operator_convex_combination_property _ hj hα₁) (t_operator_convex_combination_property _ hj hk₁) (le_threshold_bound _ hj hα₁)
    (le_threshold_bound _ hj hk₁) approximation_step_ten.unit_avoidance_subset sY.unit_avoidance_subset (nilpotent_vector_in_span z _ (by linarith) hL) (h_indep_surj p) (h_surj_6 p) (h_extend_finite p)
  let U : mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂ := ⟨X, Y, approximation_step_ten.unit_avoidance_subset, sY.unit_avoidance_subset, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    u₁₂, fun p v => equidistribution_pair_decomposition (by linarith) (u₁₂ p) (Z_satisfies_relation p) (hg v)⟩
  obtain ⟨w, hw, red⟩ := fibre 𝒮 j k (floor_exp_half z) α ε₁ ε₂ D₁ D₂ U hj hk theorem_implies h_q_plus_one_bound (by linarith) hα hα'
    hε obtain_extra_2 d_bound
  have hε₀ : ε₁ + ε₂ ≤ 1 / 80 := by
    by_contra h
    nlinarith [hε.trans b₁]
  have hN : 0 ≤ 2 * s.inv_sq * √(log_ratio_expr s.inv_sq) / k := by have := holds_for_small_eta.pos; positivity
  have opaque_implication_3 : s.t⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hN' : 2 * s.inv_sq * √(log_ratio_expr s.inv_sq) / k ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [holds_for_small_eta.small, holds_for_small_eta.pos, theta_series_eq.2, Real.sqrt_nonneg (log_ratio_expr s.inv_sq)]
  have positive_definite_lattice_reduction_holds : s.scaled_lambda (κ + 5) ≤ 1 / 4 :=
    (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans opaque_implication_3
  have hD : D₁ + D₂ + s.sc_bound_coefficient * Real.log (floor_exp_half z) + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by
    have h₁ := mul_le_mul (show s.sc_bound_coefficient ≤ s.lam from sl.2) (show Real.log (floor_exp_half z) ≤ C₁ * s.J by
      linarith) h_log_eq (by linarith)
    rw [pow_one] at hJC
    nlinarith
  change weight_exception_sum_bound _ (fun p => dist (A.field_map p.1 w) ((𝒮 p).core_morphism_map ((𝒮 p).T.apply_martingale_transform j (α - 1 / k)
    (height_inv_real_le_two (E₁ p) (E₂ p) (floor_exp_half z)) ⊞₂ (𝒮 p).T.apply_martingale_transform j (1 / k) (E₂ p))) ≤ _) at red
  have h_extra_24 := extend_differentiable_off_finite_set 𝒮 j (α - 1 / k) z (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1)
    (ε₁ + ε₂ + 12 * s.sc_inv_lam_pow_c 1 + 2 * s.inv_sq * √(log_ratio_expr s.inv_sq) / k)
    (ε₁ + ε₂ + 2 * s.inv_sq * √(log_ratio_expr s.inv_sq) / k + s.scaled_lambda (κ + 5)) _ _ w _ hj hα₁ (by linarith) hL hw hD red
    proj (by linarith only [h_shift_3, h_equivariant_submodule 1, hN]) (by linarith only [h_shift_3, hN])
    (by linarith only [hε₀, hN', positive_definite_lattice_reduction_holds])
  exact relation_monotone_in_params_sieve_approximation_bounds_2 h_extra_24 le_rfl (by linarith [power_sum_bound_sieve_approximation_bounds_2_3 hl C₂ C₃])

end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
