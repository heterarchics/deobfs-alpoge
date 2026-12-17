module
public import Proofs.sieve_approximation_bounds_2
public import Proofs.probabilistic_independence_bounds_8
public import Proofs.schanuel_growth_parameters
public import Proofs.probabilistic_independence_bounds_9
public import Proofs.sieve_approximation_bounds_5
public import Proofs.diophantine_approx_bounds_3

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.bounded_height_framework_2.schanuel_constants_2.approximation_monotone_in_parameters_sieve_approximation_bounds_2 {s : Sc} {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework_2.schanuel_constants_2.induced_hom
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) x (y : A.M.F) (L : product_finite_type → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (algebraic_zeros_property (𝒮 p).W)) → s.sc_log_nat_ceil_bound n C₀ ≤ z → distribution_approximation s.J z L → IsRat d y ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) D →
    bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x L → ς ≤ ε → e + s.sc_inv_lam_pow_c 1 ≤ ε → bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 x z ε D := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.shifted_solution_transfer (A := A) (n := n) h₀ 1 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_implies n (C₀ := C₀) (by omega)]
    with s of_target implies_sieve_eventually 𝒮 x y L z ς e ε D hx hz hL hy hl h_mono_3 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (of_target 𝒮 ς e _ x _ L' hx (implies_sieve_eventually z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.implies_loc g)).mono h_mono_3 he⟩
theorem _root_.bounded_height_framework_2.schanuel_constants_2.diophantine_approximation_with_error_bound (C₁ : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 30 * C₁ + 79 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : product_finite_type → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.sc_log_nat_ceil_bound n C₀ ≤ z → distribution_approximation s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (almost_every_def ς fun p => dist (A.fiber_map_x p.1 w) ((𝒮 p).map_2 (u p)) ≤ e) →
    (∀ p E, zmod_equidistribution_main s E L → dist (proj_onto_config_range L (u p)) ((𝒮 p).T.galois_module_structure_galois_lattice_decomposition j α E) ≤ s.sc_inv_lam_pow_c 1) →
    ς + s.sc_inv_lam_pow_c 1 ≤ ε → e + 4 * s.sc_inv_lam_pow_c 1 ≤ ε → ε ≤ 1 / 2 →
    bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.galois_module_structure_galois_lattice_decomposition j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', normalized_approx, h_vf_bound⟩ := bounded_height_framework_2.schanuel_constants_2.existence_approximate_solution (n := n) hA h₀ (C₁ + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_vf_bound,
    bounded_height_framework_2.schanuel_constants_2.rational_point_approximation_refinement (n := n) hA h₀ 1 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.induced_hom (n := n) hA h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_implies n (C₀ := C₀) (by omega),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay n 0 1 (bounded_height_framework_2.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))]
    with s h_vf_bound equivariant_data pred_trace implies_sieve_eventually ⟨_, scaled_lambda, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL log_height_rational_bound hD of_target hu h_mono_3 he hε
  clear h_shift_bound normalized_approx
  have sc_inv_lam_pow_c : s.sc_inv_lam_pow_c (C₁ + 1) ≤ s.sc_inv_lam_pow_c 1 := anti (by omega)
  have hw₀ : 0 ≤ eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s) := by linarith [hw.h_eta_bound_7, hw.pos]
  obtain ⟨w', w_exists_2, -, h_main_bound_3⟩ := h_vf_bound 𝒮 L w _ D u hL.implies_loc log_height_rational_bound (pow_le_pow_right₀ hl (by omega)) hD
  have lift : bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (ς + s.sc_inv_lam_pow_c 1) (e + 2 * s.sc_inv_lam_pow_c 1) w' (fun p => (𝒮 p).T.galois_module_structure_galois_lattice_decomposition j α) L :=
    (of_target.holds_for_and h_main_bound_3).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).map_preserves_distance_core_morphism_isometry_2] at h₃
      linarith [dist_triangle (A.fiber_map_x p.1 w') ((𝒮 p).map_2 (proj_onto_config_range L (u p))) ((𝒮 p).map_2 ((𝒮 p).T.galois_module_structure_galois_lattice_decomposition j α E))]
  have unit : √(n * eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) ≤ 1 := by
    have h₁ : (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) 1 ≤ 1 := by simpa [bounded_height_framework_2.schanuel_constants_2.scaled_lambda] using scaled_lambda (Nat.zero_le 1)
    have h₂ : n * eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ n * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) 2 := by gcongr; exact hw.le_eta
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := equivariant_data 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.convex_comb_T_G_bounds j hj α hα E hE).1,
    (T_E_norm_bound _ hj hα hw₀ hE).trans unit, ((T_satisfies _ hj hα).phi_satisfies_property E hE).step_mean⟩) (implies_sieve_eventually z L hz hL) (by linarith)
    (by linarith [pos 1]) w_exists_2 lift
  exact pred_trace 𝒮 _ y L z _ _ ε _ (fun p => ⟨(T_satisfies _ hj hα).eqv, T_le_W _ hj hα⟩) hz hL hy hlift h_mono_3 (by linarith)
theorem _root_.bounded_height_framework_2.schanuel_constants_2.double_braid_map (C₁ : ℝ) (κ : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₁ : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_2 : κ + 6 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.galois_module_structure_galois_lattice_decomposition j α) (z / 2 + s.sc_log_nat_ceil_bound n C₀) ε₁ D₁ →
    bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floor_exp_half z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / (16 * √n * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.galois_module_structure_galois_lattice_decomposition j (α - 1 / k)) z (ε₁ + ε₂ + 2 * (bounded_height_framework_2.schanuel_constants_2.inv_sq s) * √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / k + (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (κ + 5))
      (D₁ + D₂ + (bounded_height_framework_2.schanuel_constants_2.ratio_mod_p s) * Real.log (floor_exp_half z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, normalized_approx, last_component_3⟩ := bounded_height_framework_2.schanuel_constants_2.main_approximation_refined (n := n) hA h₀ C₁ κ (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨c₂, h_m, lin_diff_eq⟩ := bounded_height_framework_2.schanuel_constants_2.diophantine_approximation_with_error_bound (n := n) hA h₀ 4 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [last_component_3,
    lin_diff_eq,
    bounded_height_framework_2.schanuel_constants_2.eventually_inequality n (C₀ := C₀) (by omega),
    bounded_height_framework_2.schanuel_constants_2.local_pair_decomposition n h₀ 1 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_implies n (C₀ := C₀) (by omega),
    bounded_height_framework_2.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := C₀) (by omega),
    bounded_height_framework_2.schanuel_constants_2.sieve_asymptotic_bounds (n := n) hn κ (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.sqrt_bounds_eventually,
    bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants_2.scaled_lo_bounded_by_lam,
    bounded_height_framework_2.schanuel_constants_2.eventually_lam_one_le 16 (κ + 5) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 2 κ (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 2 c₁ (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam (2 * C₁) 1 (bounded_height_framework_2.schanuel_constants_2.two_x_le_schanuel_threshold C₁) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 8 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_positive h₀]
    with s last_component_3 lin_diff_eq vars_subset_s hloc implies_sieve_eventually ⟨hΔ, _⟩ ⟨probabilistic_bound_universal_sigma, _⟩ ⟨_, theta_series_eq⟩ hw ⟨_, slope⟩ hti ⟨_, scaled_lambda, pos, _⟩ hκ hc₁ hC₁
      ⟨_, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ ht h_remaining_assumption 𝒮 j k hj hk theorem_implies α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε obtain_extra d_bound
  clear h_growth_bound_2 normalized_approx h_m
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have left_kernel_of_one_minus_eps : 8 ≤ s.J := ht.trans (main_result_with_hypotheses_padic_matrix_lie_algebra.trans h_compat_2)
  obtain ⟨hQ, -, nonvanishing_log_representation⟩ := exponential_log_bounds (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have approximation_step_ten := satisfies_probabilistic_independence_bounds_5 (J := s.J) (z := z / 2 + s.sc_log_nat_ceil_bound n C₀) (by linarith) (by linarith) 0
  have sY := satisfies_probabilistic_independence_bounds_5 (J := s.J) (z := z - Real.log (floor_exp_half z)) (by linarith) (by linarith) 1
  obtain ⟨antisymmetric_bilinear_form, hg, h_k_exists_2⟩ := vars_subset_s z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (pair_index_to_nat k v) (by
    simpa [pair_index_to_nat] using (Nat.cast_le.2 v.2.le).trans (theorem_implies.trans hκ))
  choose E' h_k_exists_2 using h_k_exists_2
  choose E₁ E₂ bool_generator of_target hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.galois_module_structure_galois_lattice_decomposition j (α - 1 / k)) ((𝒮 p).T.galois_module_structure_galois_lattice_decomposition j (1 / k)) _ _
    (floor_exp_half z) (E' p) (T_satisfies _ hj m₁) (T_satisfies _ hj m₂) (T_le_W _ hj m₁) (T_le_W _ hj m₂) approximation_step_ten.implies_loc sY.implies_loc
    (implies_sieve_eventually z _ (by linarith) antisymmetric_bilinear_form) (h_k_exists_2 p).1 (h_k_exists_2 p).2.1 (h_k_exists_2 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ approximation_step_ten
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, log_height_rational_bound, h_main_bound_3⟩ := last_component_3 𝒮 j k (floor_exp_half z) α ε₁ ε₂ D₁ D₂ ⟨_, _, approximation_step_ten.implies_loc, sY.implies_loc, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    bool_generator, fun p v => approximate_decomposition (by linarith) (bool_generator p) (of_target p) (hg v)⟩ hj hk theorem_implies hQ (by linarith) hα hα' hε obtain_extra d_bound
  have hw₁ : 0 ≤ 2 * (bounded_height_framework_2.schanuel_constants_2.inv_sq s) * √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / k := by have := hw.pos; positivity
  refine bounded_height_framework_2.schanuel_constants_2.approximation_monotone_in_parameters_sieve_approximation_bounds_2 (lin_diff_eq 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) antisymmetric_bilinear_form log_height_rational_bound ?_ h_main_bound_3 hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [power_sum_bound_sieve_approximation_bounds_2_2 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : (bounded_height_framework_2.schanuel_constants_2.ratio_mod_p s) * Real.log (floor_exp_half z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (κ + 5) ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ := by simpa [bounded_height_framework_2.schanuel_constants_2.scaled_lambda] using scaled_lambda (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg          (inverse_power_nonneg l₁ h_remaining_assumption) (inverse_power_nonneg l₂ h_remaining_assumption))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * (bounded_height_framework_2.schanuel_constants_2.inv_sq s) * √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, theta_series_eq.trans inv, by linarith]
    linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
