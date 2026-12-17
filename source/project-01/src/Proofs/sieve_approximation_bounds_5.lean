module
public import Proofs.diophantine_lattice_approximation
public import Proofs.rational_approximation_shadow
public import Proofs.schanuel_growth_parameters
public import Proofs.rational_lift_approximation
public import Proofs.diophantine_approximation_bounds_5
public import Proofs.sieve_approximation_bounds_2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.bounded_height_framework_2.schanuel_constants_2.sieve_asymptotic_bounds (hn : 0 < n) (κ : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] (h_growth_bound_2 : κ + 3 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / (16 * √n * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) ≤ 1 / 16 ∧
    12 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ κ ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (√(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / (16 * √n * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s))) ∧ (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ 1 / √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants_2.sqrt_bounds_eventually,
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t (768 * √n) (κ + 2) (bounded_height_framework_2.schanuel_constants_2.seven_hundred_sixty_eight_sqrt_n_le_T n) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J] with s hw ⟨w₁, w₂⟩ hl ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩
  clear h_growth_bound_2
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by linarith
  have hst : √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ κ = 768 * √n * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ (κ + 2) / 2 * ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ / 2 / (16 * √n * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s))) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / (16 * √n * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s))) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.lower_endpoint_bound
  · calc (bounded_height_framework_2.schanuel_constants_2.inv_sq s) = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ := sq _
      _ ≤ 1 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ := by gcongr
      _ ≤ 1 / √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by rw [one_mul, one_div]; gcongr
structure _root_.bounded_height_framework_2.schanuel_constants_2.mirror_pair_structure (d : entropy_structure A) {s : Sc} (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : product_finite_type → ℤ
  Y : product_finite_type → ℤ
  h_loc : Loc X
  loc_y : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  is_rat_d_y1 : IsRat d y₁ ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) D₁
  rat_approximation : IsRat d y₂ ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) D₂
  lift_single_arg : bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.galois_module_structure_galois_lattice_decomposition j α) X
  lift₂ : bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → equiv_relabeling_as_monodromy_matrix
  E₁ : ∀ p : divisibility_constraints_full C₀ s.J, product_finite_type → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : divisibility_constraints_full C₀ s.J, product_finite_type → ZMod ((p.1 : ℕ) ^ n)
  bool_generator : ∀ p, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (E₁ p) (E₂ p))
  hat : ∀ p v, zmod_equidistribution_main s (linear_form_shift (E₁ p) (E₂ p) (pair_index_to_nat k v)) (loc_rename (g v) X) ∧ zmod_equidistribution_main s (E₂ p) (loc_rename (g v) Y)
abbrev _root_.bounded_height_framework_2.schanuel_constants_2.mirror_pair_structure.x {s : Sc} {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : bounded_height_framework_2.schanuel_constants_2.mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : divisibility_constraints_full C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := approximation_step_frobenius_approximation_convergence (𝒮 p).T j α (linear_form_shift (U.E₁ p) (U.E₂ p) (pair_index_to_nat k v)) (U.E₂ p)
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework_2.schanuel_constants_2.lagrange_decomposition_existence
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : bounded_height_framework_2.schanuel_constants_2.mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.finite_step_range_condition (z v)) ∧ (∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).step_mean| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      almost_every_def (ε₁ + ε₂ + s.sc_inv_lam_pow_c 1) fun p => ∀ v,
        dist (A.fiber_map_x p.1 (z v)) ((𝒮 p).map_2 (U.x p v)) ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (ε₁ + ε₂) + 3) := by
  obtain ⟨C', normalized_approx, almost_every⟩ := bounded_height_framework_2.schanuel_constants_2.rational_approximation_triangle_inequality hA h₀
  refine ⟨C', by omega, ?_⟩
  filter_upwards [almost_every,
    bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 0 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s almost_every hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα obtain_extra d_bound
  clear normalized_approx
  obtain ⟨z, R, fin, int, hR, mean, hD, of_target⟩ := almost_every _ _ _ _ U.is_rat_d_y1 U.rat_approximation obtain_extra d_bound
  refine ⟨fun v => U.g v • z, R, fun v => fin.sigma_fst_is_type_fn _, fun v => bounded_iff.1
    ((group_action_preserves_conditions (U.g v)).2 (bounded_iff.2 int)), hR, fun v => by rwa [(group_action_preserves_moments _ _).2], ?_, ?_⟩
  · exact sum_bounded_by_constant fun v => (d.degree_invariant_under_torsor (U.g v) fin).trans_le hD
  · refine ((U.lift_single_arg.holds_for_and U.lift₂).holds_for_and of_target).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_2]
    refine scalar_mul_preserves_dist_bound (𝒮 p) hj hα U.h_loc U.loc_y (fun E E' hE h_k_exists_2 => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [approximation_step_frobenius_approximation_convergence, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_preserves_addition_core_morphism_isometry_2]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam := by linarith [hw.lower_endpoint_bound]
    gcongr
    exacts [h₁ E hE, h₂ E' h_k_exists_2]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.exists_analytic_curve_in_cone (C₁ : ℝ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₁ : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : bounded_height_framework_2.schanuel_constants_2.mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (hermitian_norm h * (∑ v, a v - hermitian_norm h))) ∧
      almost_every_def (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p => (∀ v, k * |a v - hermitian_norm (U.x p v)| ≤ k * (lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.fiber_map_x p.1 h) ((𝒮 p).map_2 (morphism_evaluation_at_points p.1 (pair_index_to_nat k) (U.x p) Q)) ≤ k * (lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (ε₁ + ε₂) + 6)) := by
  obtain ⟨c₁, normalized_approx, almost_every⟩ := bounded_height_framework_2.schanuel_constants_2.lagrange_decomposition_existence (n := n) hA h₀
  obtain ⟨c₂, h_m, h_approx_bound_13⟩ := bounded_height_framework_2.schanuel_constants_2.existence_of_bounding_constant_sieve_approximation_bounds_2 hA 2
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [almost_every,
    h_approx_bound_13,
    bounded_height_framework_2.schanuel_constants_2.distance_bound_matrix_family (n := n) hA h₀ C₁,
    bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 c₁ (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 2 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 4 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))]
    with s almost_every h_approx_bound_13 h_main_bound_3 hw hc₁ h_compat_3 ⟨_, _, h_compat_2⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk exists_compatible_beta hQ nonvanishing_log_representation hα obtain_extra d_bound
  clear normalized_approx h_m
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam := by linarith [hw.lower_endpoint_bound]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ left_kernel_of_one_minus_eps two_ne_zero
  have half_sq_le_cube : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ left_kernel_of_one_minus_eps (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, of_target⟩ := almost_every 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (obtain_extra.trans half_sq_le_cube) (d_bound.trans half_sq_le_cube)
  obtain ⟨h_sieve_weight, log_height_rational_bound⟩ := sieve_main_estimate_sieve_approximation_bounds_2 hA hf hz hQ mean
  have h_approx_bound_13 := h_approx_bound_13 (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (exists_compatible_beta.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have h_main_bound_3 := h_main_bound_3 𝒮 z R Q hf hz hQ exists_compatible_beta hR nonvanishing_log_representation (hD.trans <|
    calc k * (lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => hermitian_norm (z v).shift_by_neg_mean, log_height_rational_bound.mono ?_ (h_approx_bound_13.trans ?_),
    (of_target.holds_for_and h_main_bound_3).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact exists_compatible_beta.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (power_sum_bound_sieve_approximation_bounds_2_2 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, hermitian_norm (z v).shift_by_neg_mean - _)) + _ ≤ _
    linarith
  · have := (coordinate_difference_bounded_by_distance (𝒮 p) _ _).trans ((dist_triangle_with_offset p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(dist_triangle_with_offset p.1 _ _).trans (add_le_add h_sieve_weight (h₂ (U.x p))), sum_bounded_by_constant h₁]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.main_approximation_refined (C₁ : ℝ) (κ : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₁ : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_2 : κ + 3 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : bounded_height_framework_2.schanuel_constants_2.mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / (16 * √n * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + (bounded_height_framework_2.schanuel_constants_2.ratio_mod_p s) * Real.log Q + s.lam ^ C') ∧
      almost_every_def (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p => dist (A.fiber_map_x p.1 w) ((𝒮 p).map_2
        ((𝒮 p).T.galois_module_structure_galois_lattice_decomposition j (α - 1 / k) (linear_form_shift (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.galois_module_structure_galois_lattice_decomposition j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.sc_inv_lam_pow_c 1 + 2 * (bounded_height_framework_2.schanuel_constants_2.inv_sq s) * √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', normalized_approx, h_hom_bound⟩ := bounded_height_framework_2.schanuel_constants_2.exists_analytic_curve_in_cone (n := n) hA h₀ C₁
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_hom_bound,
    bounded_height_framework_2.schanuel_constants_2.sieve_asymptotic_bounds (n := n) hn κ (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 2 κ (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 4 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_positive h₀]
    with s h_hom_bound ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, h_compat_2⟩ hl h_remaining_assumption 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk theorem_implies hQ nonvanishing_log_representation hα hα' hε obtain_extra d_bound
  clear h_growth_bound_2 normalized_approx
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam := by linarith [hw.lower_endpoint_bound]
  have one : 1 ≤ k * lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : divisibility_constraints_full C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (theorem_implies.trans hκ).trans (h_compat_2.trans (this.trans p.2.1))
  obtain ⟨h, a, log_height_rational_bound, good⟩ := h_hom_bound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (theorem_implies.trans hκ) hQ nonvanishing_log_representation
    ⟨by linarith, hα'⟩ obtain_extra d_bound
  have hti : s.sc_inv_lam_pow_c 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * epsilon_bound_lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, epsilon_bound_lo, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (log_height_rational_bound.smul hA ((k : ℝ≥0) * epsilon_bound_lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (inverse_power_nonneg U.lift_single_arg h_remaining_assumption) (inverse_power_nonneg U.lift₂ h_remaining_assumption)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.almost_every_nonempty small h_remaining_assumption
    have hβ : k * (lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (ε₁ + ε₂) + 6) ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / (8 * √n * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) :=
      calc _ = lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (√(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / (16 * √n * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s))) +
            lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (√(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) / (16 * √n * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s))) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := quadratic_form_bound_sieve_approximation_bounds_2 hw (by linarith) hj hk (hkp p) hα hα' (U.bool_generator p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((coordinate_difference_bounded_by_distance (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), bounded_height_framework_2.schanuel_constants_2.ratio_mod_p]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [adelic_structure.proj_smul_x]
    refine inverse_scaling_dist_bound (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.bool_generator p) Q (hp.2.trans ?_)
    have : 6 ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * (12 * s.sc_inv_lam_pow_c 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.lower_endpoint_bound
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
