module

public import Proofs.elstructure_depth_bound
public import Proofs.rational_approximation_shadowing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

theorem power_sum_bound_sieve_approximation_bounds_2_3 {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have ha : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have hb : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h0 : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_bounded_by_card_times_max_sieve_approximation_bounds_2 {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c :=
  calc ∑ v, f v ≤ ∑ _v : Fin k, c := Finset.sum_le_sum fun v _ => h v
    _ = k * c := by simp

theorem triangle_inequality_with_shift (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.field_map P y.is_rat_of) a ≤ |y.step_mean| + dist (A.field_map P y) a := by
  have hc : dist (A.field_map P y.is_rat_of) (A.field_map P y) ≤ |y.step_mean| := by
    calc _ ≤ dist y.is_rat_of y := map_is_lipschitz_one_lattice_configuration_box_element P _ _
      _ = |y.step_mean| := dist_eq_abs_val (submodule_index_one A) y
  linarith [dist_triangle (A.field_map P y.is_rat_of) (A.field_map P y) a]

theorem function_difference_bound_by_distance {P : Nat.Primes} {lam η : ℝ} (S : dense_embedding_data (p := P) (A.res P) n lam η)
    (y : A.M.F) (x : S.W.M.F) : |p_adic_norm_formula y - p_adic_norm_formula x| ≤ dist (A.field_map P y) (S.core_morphism_map x) := by
  rw [← (map_preserves_lattice_configuration_box_element_3 P y).2, ← (S.preserves_and_probabilistic_independence_bounds x).2]
  exact norm_lipschitz_sieve_approximation_bounds_2_3 _ _

theorem main_estimate_with_constraints (hA : good_curve_structure d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q)
    (hm : ∀ v, |(z v).step_mean| ≤ 2) :
    let h := (mk_elstructure_from_family z R hf hz).box_sum_over_finite_set (imag_det_def (Q, 1))
    |h.step_mean| ≤ 2 * k ∧ IsRat d h.is_rat_of (k * R + 2 * k) (d.D h) := by
  intro h
  have off := existence_special_elstructure (mk_elstructure_from_family z R hf hz) (fun _ => rfl) hQ
  have hh : h = (mk_elstructure_from_family z R hf hz).prime_power_vanishing.box_sum_over_finite_set (imag_det_def (Q, 1)) := (matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ off).symm
  have h_sieve_weight_2 : |h.step_mean| ≤ 2 * k := by
    rw [hh, matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum _ off.1]
    calc |∑ v, (z v).step_mean| ≤ ∑ v, |(z v).step_mean| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ k * 2 := sum_bounded_by_card_times_max_sieve_approximation_bounds_2 hm
      _ = 2 * k := mul_comm _ _
  have hR : step_function_threshold_probabilistic_independence_bounds h (k * R) := by
    have := (bounded_at_one_iff.2 (matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity (mk_elstructure_from_family z R hf hz).tomatrix_step_function_data_structure off.1)).2
    rw [← hh] at this
    have e : (((mk_elstructure_from_family z R hf hz).tomatrix_step_function_data_structure.is_real_vector : ℕ) : ℝ) = k * R := by
      simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, mk_elstructure_from_family, construct_diagram_data]
    rwa [e] at this
  refine ⟨h_sieve_weight_2, IsRat.mono (IsRat.is_rat_of hA (matroid_structure_entropy_decomposition_determinant_3.field_element_property _ hf _) hR) ?_ le_rfl⟩
  linarith

theorem asymptotic_bound_triple (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in good_filter, √(log_ratio_expr s.inv_sq) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.inv_sq s.lam * (√(log_ratio_expr s.inv_sq) / (16 * √n * √s.t)) ∧ s.inv_sq ≤ 1 / √s.t := by
  filter_upwards [eventually_sqrt_bounds_sieve_approximation_bounds_2_3, eventually_t_le_lam_le_J, eventually_sieve_approximation_bounds_2, aeval_bind1_substitution_eq (768 * (n : ℝ)) (κ + 2)] with s hw hp hW hl
  have height_of_finite_family_nonneg : 0 < s.t := by linarith [hp.1]
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsn' : √(n : ℝ) ≤ n := by nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hst : 1 ≤ √s.t := Real.one_le_sqrt.mpr (by linarith [hp.1])
  have hst' : √s.t ≤ s.t := by nlinarith [Real.mul_self_sqrt height_of_finite_family_nonneg.le]
  have hti : s.t⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp.1
  refine ⟨by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hw.2], ?_, ?_⟩
  · have hD : 16 * √(n : ℝ) * √s.t ≤ 16 * n * s.t := by gcongr
    calc 12 * s.t ^ κ ≤ s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) := by
          rw [show s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) = s.lam / (64 * n * s.t ^ 2) by
            field_simp; ring, le_div_iff₀ (by positivity)]
          linarith [show 12 * s.t ^ κ * (64 * n * s.t ^ 2) = 768 * n * s.t ^ (κ + 2) by ring]
      _ ≤ lo s.inv_sq s.lam * (√(log_ratio_expr s.inv_sq) / (16 * √(n : ℝ) * √s.t)) := by
          gcongr
          all_goals first | exact hW.lower_endpoint_bound | exact hw.1 | linarith [hW.lower_endpoint_bound]
  · calc s.inv_sq = s.t⁻¹ ^ 2 := rfl
      _ ≤ s.t⁻¹ := by nlinarith [inv_nonneg.2 height_of_finite_family_nonneg.le]
      _ ≤ 1 / √s.t := by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hst'

structure mirror_pair_structure (d : entropy_structure A) {s : Sc} (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : saturation_set → ℤ
  Y : saturation_set → ℤ
  h_loc : Loc X
  loc_y : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  is_rat_d_y1 : IsRat d y₁ (s.t + 1) D₁
  rat_approximation : IsRat d y₂ (s.t + 1) D₂
  lift_single_arg : reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.apply_martingale_transform j α) X
  lift₂ : reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → equiv_relabeling_as_monodromy_matrix
  E₁ : ∀ p : product_dimension_structure C₀ s.J, saturation_set → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : product_dimension_structure C₀ s.J, saturation_set → ZMod ((p.1 : ℕ) ^ n)
  equiv_extension_preserves_injectivity : ∀ p, proper_analytic_action_data (pair_height_add (E₁ p) (E₂ p))
  hat : ∀ p v, zmod_equidistribution_main s (height_inv_real_le_two (E₁ p) (E₂ p) (negated_fin_embedding k v)) (loc_action (g v) X) ∧ zmod_equidistribution_main s (E₂ p) (loc_action (g v) Y)

abbrev mirror_pair_structure.x {s : Sc} {𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂)
    (p : product_dimension_structure C₀ s.J) (v : Fin k) : (𝒮 p).W.M.F :=
  scaled_ker_projection (𝒮 p).T j α (height_inv_real_le_two (U.E₁ p) (U.E₂ p) (negated_fin_embedding k v)) (U.E₂ p)

private theorem scalar_mul_preserves_property_sieve_approximation_bounds_2 (g : equiv_relabeling_as_monodromy_matrix) {z : A.M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • z) R := by
  refine ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), ?_, ?_⟩
  · change (A.act.hom g).app Unit (z.step _) = ⊤
    rw [h.2.1]
    exact map_top _
  · change (A.act.hom g).app Unit (z.step _) = ⊥
    rw [h.2.2]
    exact map_bot _

private theorem lo_bounded_by_lam : ∀ᶠ s : Sc in good_filter, 1 ≤ lo s.inv_sq s.lam ∧ lo s.inv_sq s.lam ≤ s.lam := by
  filter_upwards [eventually_sieve_approximation_bounds_2, eventually_t_le_lam_le_J] with s hw hp
  exact ⟨by linarith [hw.lower_endpoint_bound, hp.1, hp.2.1], hw.lo_le⟩

variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem exists_pow_two_bound : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (j k : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 →
    D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.finite_step_range_condition (z v)) ∧
      (∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).step_mean| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.inv_sq s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      weight_exception_sum_bound (ε₁ + ε₂ + s.sc_inv_lam_pow_c 1) fun p => ∀ v,
        dist (A.field_map p.1 (z v)) ((𝒮 p).core_morphism_map (U.x p v)) ≤ lo s.inv_sq s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hC'⟩ := additive_combination_bound hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hC', lo_bounded_by_lam] with s hs h_log_ratio
  have hlo : 0 ≤ lo s.inv_sq s.lam := by linarith [h_log_ratio.1]
  intro 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα obtain_extra_2 d_bound
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ := hs U.y₁ U.y₂ D₁ D₂ U.is_rat_d_y1 U.rat_approximation obtain_extra_2 d_bound
  refine ⟨fun v => U.g v • z, R, fun v => hf.map_submodule_by_linear _, fun v => scalar_mul_preserves_property_sieve_approximation_bounds_2 _ hz, hR,
    fun v => by rw [(group_action_preserves_components _ _).2]; exact hm, sum_bounded_by_card_times_max_sieve_approximation_bounds_2 fun v => (d.degree_invariant_under_torsor _ hf).trans_le hD, ?_⟩
  refine ((U.lift_single_arg.tower_le_prod U.lift₂).tower_le_prod good).mono le_rfl ?_
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩ v
  beta_reduce
  rw [projection_commutes_with_smul_probabilistic_independence_bounds_3]
  refine distance_bound_under_group_action_sieve_approximation_bounds_2 (𝒮 p) hj hα U.h_loc U.loc_y (fun E E' hE h_k_exists_3 => ?_) (U.g v) (U.hat p v).1
    (U.hat p v).2
  rw [scaled_ker_projection, dense_embedding_data.nnonneg_smul, dense_embedding_data.additive_probabilistic_independence_bounds]
  refine (h₃ _ _).trans ?_
  gcongr
  exacts [h₁ E hE, h₂ E' h_k_exists_3]

theorem existence_rat_approximation_C21 (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.inv_sq s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (p_adic_norm_formula h * (∑ v, a v - p_adic_norm_formula h))) ∧
      weight_exception_sum_bound (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p =>
        (∀ v, k * |a v - p_adic_norm_formula (U.x p v)| ≤ k * (lo s.inv_sq s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.field_map p.1 h) ((𝒮 p).core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding k) (U.x p) Q)) ≤
          k * (lo s.inv_sq s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨C₂, hC₂⟩ := exists_pow_two_bound hA h₀
  obtain ⟨C₃, nd_coeff_result⟩ := depth_bound_eventually hA 2
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [hC₂, nd_coeff_result, distance_bound_elstructure hA h₀ C₁, lo_bounded_by_lam, eventually_t_le_lam_le_J, lam_pow_a_le_j_eventually 1 2, lam_pow_a_le_j_eventually 1 (C₂ + 2)]
    with s hL hH hF hlo hp hJ2 hJC
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk exists_compatible_beta hQ h_log_eq hα obtain_extra_2 d_bound
  obtain ⟨height_of_pair_u_one, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ := hp
  have linear_le_tower : 2 ≤ s.lam := by linarith
  have left_kernel_of_one_minus_eps : 2 ≤ s.J := by linarith
  have modular_estimates_2 : s.J ^ 2 / 2 ≤ s.J ^ 3 := by
    nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ s.J by linarith) (show 2 ≤ 3 by norm_num)]
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ :=
    hL 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (obtain_extra_2.trans modular_estimates_2) (d_bound.trans modular_estimates_2)
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_k_le_lambda_sq : (k : ℝ) ≤ s.lam ^ 2 := exists_compatible_beta.trans (by nlinarith)
  obtain ⟨h_sieve_weight_2, log_height_rational_bound⟩ := main_estimate_with_constraints hA hf hz hQ hm
  have h_apply_11 : d.D ((mk_elstructure_from_family z R hf hz).box_sum_over_finite_set (imag_det_def (Q, 1))) ≤ ∑ v, d.D (z v) + Real.log Q *
      (p_adic_norm_formula ((mk_elstructure_from_family z R hf hz).box_sum_over_finite_set (imag_det_def (Q, 1))).is_rat_of * (∑ v, p_adic_norm_formula (z v).is_rat_of -
        p_adic_norm_formula ((mk_elstructure_from_family z R hf hz).box_sum_over_finite_set (imag_det_def (Q, 1))).is_rat_of)) + s.lam ^ C₃ :=
    hH _ R Q hQ (fun _ => rfl) (fun _ => rfl) rfl h_k_le_lambda_sq hR
  have h_sum_eq_9 : ∑ v, d.D (z v) ≤ s.J ^ 4 := by
    have hY : 0 ≤ s.J ^ 2 + s.lam ^ C₂ := by positivity
    have hX : lo s.inv_sq s.lam * (D₁ + D₂ + s.lam ^ C₂) ≤ s.lam * (s.J ^ 2 + s.lam ^ C₂) := by
      calc _ ≤ lo s.inv_sq s.lam * (s.J ^ 2 + s.lam ^ C₂) := by gcongr; linarith [hlo.1]; linarith
        _ ≤ _ := by gcongr; exact hlo.2
    have bound_iterated : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have k_leq_R_bound : 2 * s.J ^ 3 ≤ s.J ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ s.J by linarith) 3]
    have card_le_two_pow_T : s.lam ^ 2 * s.J ^ 2 ≤ s.J * s.J ^ 2 := by gcongr; linarith
    calc ∑ v, d.D (z v) ≤ k * (lo s.inv_sq s.lam * (D₁ + D₂ + s.lam ^ C₂)) := hD
      _ ≤ k * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ ≤ s.lam * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ = s.lam ^ 2 * s.J ^ 2 + s.lam ^ (C₂ + 2) := by ring
      _ ≤ s.J ^ 4 := by nlinarith
  refine ⟨((mk_elstructure_from_family z R hf hz).box_sum_over_finite_set (imag_det_def (Q, 1))).is_rat_of, fun v => p_adic_norm_formula (z v).is_rat_of, log_height_rational_bound.mono ?_ ?_, ?_⟩
  · have q_bracket_bound : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := by gcongr
    have pm_identity : 2 * s.lam ≤ s.lam ^ 3 := by rw [pow_succ]; nlinarith
    have ev_negation_identity : 2 * s.lam ^ 3 ≤ s.lam ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 :     ℝ) ≤ s.lam by linarith) 3]
    have four_arg_typed_product : s.lam * s.lam ^ 2 = s.lam ^ 3 := by ring
    linarith
  · have key : k * lo s.inv_sq s.lam * s.lam ^ C₂ + s.lam ^ C₃ ≤
        k * lo s.inv_sq s.lam * s.lam ^ (C₂ + C₃ + 1) := by
      have h1 := power_sum_bound_sieve_approximation_bounds_2_3 linear_le_tower C₂ C₃
      have h2 : 1 ≤ k * lo s.inv_sq s.lam := by nlinarith [hlo.1]
      have h3 : 0 ≤ s.lam ^ C₃ := by positivity
      nlinarith
    nlinarith [h_apply_11, hD, key]
  · refine (good.tower_le_prod (hF 𝒮 z R Q hf hz hQ exists_compatible_beta hR h_log_eq h_sum_eq_9)).mono (by linarith) ?_
    rintro p ⟨hg, hr⟩
    have transition_matrix_existence : (0 : ℝ) ≤ k := by linarith
    refine ⟨fun v => ?_, ?_⟩
    · have e1 := (function_difference_bound_by_distance (𝒮 p) (z v).is_rat_of (U.x p v)).trans (triangle_inequality_with_shift p.1 _ _)
      exact mul_le_mul_of_nonneg_left (by linarith [hg v, hm v]) transition_matrix_existence
    · have e1 := triangle_inequality_with_shift p.1 ((mk_elstructure_from_family z R hf hz).box_sum_over_finite_set (imag_det_def (Q, 1)))
        ((𝒮 p).core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding k) (U.x p) Q))
      have e2 := hr (U.x p)
      have g_inverse_lipschitz := sum_bounded_by_card_times_max_sieve_approximation_bounds_2 hg
      have eventually_property_c_at_top : (k : ℝ) * (lo s.inv_sq s.lam * (ε₁ + ε₂) + 6) =
        k * (lo s.inv_sq s.lam * (ε₁ + ε₂) + 3) + 3 * k := by ring
      linarith

theorem main_approximation_refined (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(log_ratio_expr s.inv_sq) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.sc_bound_coefficient * Real.log Q + s.lam ^ C') ∧
      weight_exception_sum_bound (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p => dist (A.field_map p.1 w) ((𝒮 p).core_morphism_map
        ((𝒮 p).T.apply_martingale_transform j (α - 1 / k) (height_inv_real_le_two (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.apply_martingale_transform j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.sc_inv_lam_pow_c 1 + 2 * s.inv_sq * √(log_ratio_expr s.inv_sq) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C₂, hC₂⟩ := existence_rat_approximation_C21 hA h₀ C₁
  refine ⟨C₂, ?_⟩
  filter_upwards [hC₂, eventually_sieve_approximation_bounds_2, eventually_t_le_lam_le_J, aeval_bind1_substitution_eq 2 κ, eventually_c_le_lam 8, asymptotic_bound_triple hn κ, eventually_positive h₀]
    with s hC hw hp hκ h_ten_pow_le hb h_remaining_assumption
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk transfer_prop_a hQ h_log_eq hα hα' hε obtain_extra_2 d_bound
  obtain ⟨height_of_pair_u_one, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ := hp
  obtain ⟨hb1, hb2, h_growth_bound_12⟩ := hb
  have hgk_component : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have exists_compatible_beta : (k : ℝ) ≤ s.lam := by linarith
  have hlo := hw.lower_endpoint_bound
  have h_lo_nonneg_2 : 0 < lo s.inv_sq s.lam := by linarith
  obtain ⟨h, a, log_height_rational_bound, h_ae_nonsingular⟩ :=
    hC 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) exists_compatible_beta hQ h_log_eq ⟨by linarith, hα'⟩ obtain_extra_2 d_bound
  set u := √(log_ratio_expr s.inv_sq) / (16 * √(n : ℝ) * √s.t) with hu
  have epsilon_minus_one_mem : ε₁ + ε₂ ≤ 1 / 16 := by rcases le_or_gt (ε₁ + ε₂) 0 with h0 | h0 <;> nlinarith
  have hβ : (k : ℝ) * (lo s.inv_sq s.lam * (ε₁ + ε₂) + 6) ≤
      lo s.inv_sq s.lam * √(log_ratio_expr s.inv_sq) / (8 * √(n : ℝ) * √s.t) := by
    have e1 : (k : ℝ) * (lo s.inv_sq s.lam * (ε₁ + ε₂)) ≤ lo s.inv_sq s.lam * u := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hε h_lo_nonneg_2.le
    have e2 : lo s.inv_sq s.lam * √(log_ratio_expr s.inv_sq) / (8 * √(n : ℝ) * √s.t) = 2 * (lo s.inv_sq s.lam * u) := by
      rw [hu]; field_simp; ring
    rw [e2]; nlinarith
  have hkp : ∀ p : product_dimension_structure C₀ s.J, k ≤ ((p.1 : ℕ)) := fun p => by
    exact_mod_cast (show (k : ℝ) ≤ ((p.1 : ℕ) : ℝ) by
      linarith [le_self_pow₀ (show 1 ≤ s.J by linarith) (show C₀ ≠ 0 by omega), p.2.1])
  have hti : s.sc_inv_lam_pow_c 1 = s.lam⁻¹ := by simp [Sc.sc_inv_lam_pow_c]
  have h_log_cubed_eq_3 : ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1 < 1 := by
    rw [hti]
    have : s.lam⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_ten_pow_le
    linarith
  obtain ⟨p₀, ha₀, hd₀⟩ := h_ae_nonsingular.dense_nonempty h_log_cubed_eq_3 h_remaining_assumption
  have hH : p_adic_norm_formula h * (∑ v, a v - p_adic_norm_formula h) ≤ (1 + 3 / √s.t) * (k * lo s.inv_sq s.lam ^ 2 * log_ratio_expr s.inv_sq) :=
    weighted_sum_inequality_sieve_approximation_bounds_2 (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p₀) (hα := hα)
      (hα' := hα') (hE := U.equiv_extension_preserves_injectivity p₀) (Q := (Q : ℤ)) (𝒮 p₀).T (by linarith) h_growth_bound_12 hβ ha₀
      ((function_difference_bound_by_distance (𝒮 p₀) h _).trans hd₀)
  set c : ℝ≥0 := ((k : ℝ≥0) * epsilon_bound_lo s.inv_sq s.lam)⁻¹ with hc
  have h_basis_ext : (c : ℝ) = ((k : ℝ) * lo s.inv_sq s.lam)⁻¹ := by
    simp [hc, epsilon_bound_lo, Real.coe_toNNReal _ h_lo_nonneg_2.le]
  have h_ratio_ne_zero : 0 < (k : ℝ) * lo s.inv_sq s.lam := by positivity
  refine ⟨c • h, (log_height_rational_bound.smul hA c).mono ?_ ?_, h_ae_nonsingular.mono le_rfl fun p hp => ?_⟩
  · rw [h_basis_ext]
    have : ((k : ℝ) * lo s.inv_sq s.lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have : 0 ≤ s.lam ^ 4 := by positivity
    nlinarith
  · rw [h_basis_ext, mul_add, ← mul_assoc, inv_mul_cancel₀ h_ratio_ne_zero.ne', one_mul]
    have nonvanishing_log_representation : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have : ((k : ℝ) * lo s.inv_sq s.lam)⁻¹ * (Real.log Q * (p_adic_norm_formula h * (∑ v, a v - p_adic_norm_formula h))) ≤
        s.sc_bound_coefficient * Real.log Q := by
      rw [mul_left_comm, mul_comm s.sc_bound_coefficient]
      refine mul_le_mul_of_nonneg_left ?_ nonvanishing_log_representation
      rw [inv_mul_le_iff₀ h_ratio_ne_zero, Sc.sc_bound_coefficient]
      calc _ ≤ (1 + 3 / √s.t) * (k * lo s.inv_sq s.lam ^ 2 * log_ratio_expr s.inv_sq) := hH
        _ = _ := by ring
    linarith
  · rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x]
    have hd : dist (A.field_map p.1 h) ((𝒮 p).core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding k) (U.x p) Q)) ≤
        k * lo s.inv_sq s.lam * (ε₁ + ε₂ + 6 / lo s.inv_sq s.lam) := by
      refine hp.2.trans (le_of_eq ?_)
      field_simp
    have := scaled_point_distance_bound_sieve_approximation_bounds_2 (𝒮 p) (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p)
      (hα := hα) (hα' := hα') (hE := U.equiv_extension_preserves_injectivity p) (Q := (Q : ℤ)) hd
    refine this.trans ?_
    have : 6 / lo s.inv_sq s.lam ≤ 12 * s.sc_inv_lam_pow_c 1 := by
      rw [hti, div_le_iff₀ h_lo_nonneg_2]
      have : 0 < s.lam := by linarith
      field_simp
      linarith
    linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
