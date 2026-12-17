import Proofs.bilinear_energy_pairing
import Proofs.shift_projection_commutes
import Proofs.pi_submodule_lattice
import Proofs.delta_bounded_paths
import Proofs.step_function_structure
import Proofs.busemann_function_geodesic

open scoped NNReal
open Filter Topology
noncomputable section
namespace multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space katet_metric_space multivariate_polynomial_homogeneous.step_function_projection

private theorem bound_d_squared_le_2c {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hN : 1 ≤ N) (pow_le_house_pow : c ≤ N * r ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ r) (corollary_Q : 0 ≤ b)
    (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcmp : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) :
    d ^ 2 ≤ 2 * c := by
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have height_of_finite_family_nonneg : 0 ≤ 1 / N := by positivity
  have hs : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one valuation_bound_submodule_2]; exact hN
  have h_analytic_2 : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by rw [le_div_iff₀ hr]; nlinarith
    linarith
  have h_nonneg_expr : 0 ≤ N * r - c / r := by rw [sub_nonneg, div_le_iff₀ hr]; nlinarith
  have local_cont_diff_congruence_2 := pow_le_pow_left₀ h_nonneg_expr h_analytic_2 2
  have main_implication_one_holds_number_theoretic_transfer := pow_le_pow_left₀ ha0 ha 2
  have hb2 := pow_le_pow_left₀ corollary_Q hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2
      - 1 / N * (1 - 1 / N) * (N * r - c / r) ^ 2 =
        (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left main_implication_one_holds_number_theoretic_transfer hs
  have h2 := mul_le_mul_of_nonneg_left hb2 height_of_finite_family_nonneg
  have h3 := mul_le_mul_of_nonneg_left local_cont_diff_congruence_2 (mul_nonneg height_of_finite_family_nonneg hs)
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

private theorem wb_bound_via_amgm {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) : W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  refine le_of_mul_le_mul_left ?_ hN
  have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
  rw [mul_add, mul_add, e]
  nlinarith [sq_nonneg (N * W - B)]

section theory_with_continuous_lub

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

private theorem lipschitz_bound_b (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n n' : v.T.tonorm_structure_entropy_decomposition_determinant.X) :
    |v.b y n - v.b y n'| ≤ norm_from_origin y.shift_by_neg_mean * dist n n' :=
  (v.norm_map_lipschitz_and_bilinear_bounds y y).2.2.1.busemann_lipschitz_convex_geometry_busemann_2 n n'

private theorem shift_bound_bilinear_lipschitz_energy (x Θ : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.scale_selection (x ⊞₂ Θ)) (v.scale_selection x) ≤ norm_from_origin Θ.shift_by_neg_mean := by
  refine (v.norm_map_lipschitz_and_bilinear_bounds _ _).1.trans_eq ?_
  rw [← add_op_commutes_with_projection, dist_comm, dist_self_add_eq_norm]

private theorem b_triangle_inequality_with_shift (x Θ T : step_function_structure_entropy_decomposition_determinant 𝔏) :
    v.b T (v.scale_selection x) + inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean - norm_from_origin T.shift_by_neg_mean * √(2 * (v.b Θ (v.scale_selection x) - inner_product_form x.shift_by_neg_mean Θ.shift_by_neg_mean)) ≤
      v.b T (v.scale_selection (x ⊞₂ Θ)) := by
  set r := norm_from_origin Θ.shift_by_neg_mean with h_r_def
  set c := v.b Θ (v.scale_selection x) - inner_product_form x.shift_by_neg_mean Θ.shift_by_neg_mean
  have hc : 0 ≤ c := by
    have := (v.parallelogram_and_inner_product_inequality Θ x).1
    rw [dist_symm_normed_cone_structure] at this
    linarith
  have valuation_subring_integral_2 : 0 ≤ norm_from_origin T.shift_by_neg_mean := dist_nonneg
  have height_zero_one_bound := shift_bound_bilinear_lipschitz_energy v x Θ
  have lipschitz_bound := lipschitz_bound_b v T (v.scale_selection (x ⊞₂ Θ)) (v.scale_selection x)
  have h_inner_bound := inner_le_norm_mul_norm_normed_cone_structure_2 T.shift_by_neg_mean Θ.shift_by_neg_mean
  rw [← h_r_def] at height_zero_one_bound h_inner_bound
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at height_zero_one_bound h_inner_bound
    rw [le_antisymm height_zero_one_bound dist_nonneg, mul_zero] at lipschitz_bound
    rw [mul_zero] at h_inner_bound
    have := abs_le.1 lipschitz_bound
    have := abs_le.1 h_inner_bound
    have : 0 ≤ norm_from_origin T.shift_by_neg_mean * √(2 * c) := mul_nonneg valuation_subring_integral_2 (Real.sqrt_nonneg _)
    linarith
  set K := v.b T (v.scale_selection x) - inner_product_form T.shift_by_neg_mean x.shift_by_neg_mean
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.scale_selection x) + inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean - norm_from_origin T.shift_by_neg_mean * √(2 * c) - K / N ≤ v.b T (v.scale_selection (x ⊞₂ Θ)) := by
    intro N hN pow_le_house_pow
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
    set p₀ := v.scale_selection x
    set p₁ := v.scale_selection (x ⊞₂ Θ)
    set transform_neg_I_smul_composition := v.scale_selection (x ⊞₂ (N : ℝ≥0) • Θ)
    have h_shift_commute : (x ⊞₂ (N : ℝ≥0) • Θ).shift_by_neg_mean = x.shift_by_neg_mean ⊞₂ (N : ℝ≥0) • Θ.shift_by_neg_mean := by
      rw [← add_op_commutes_with_projection, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one valuation_bound_submodule_2]; exact hN⟩
    set m := is_isometric_embedding_convex_comb p₀ transform_neg_I_smul_composition (1 / N)
    have h_dist_bound_2 : dist p₁ transform_neg_I_smul_composition ≤ (N - 1) * r := by
      refine (v.norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ?_
      rw [h_shift_commute, ← add_op_commutes_with_projection]
      refine (shift_isometry _ _ _ _).trans ?_
      have upper_set : dist Θ.shift_by_neg_mean ((N : ℝ≥0) • Θ.shift_by_neg_mean) = norm_from_origin Θ.shift_by_neg_mean * ((N : ℝ) - 1) := by
        have h := ray_param_by_norm Θ.shift_by_neg_mean 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, upper_set, mul_comm]
    have h_inner_product_bound_2 : inner_product_form Θ.shift_by_neg_mean x.shift_by_neg_mean + N * r ^ 2 ≤ v.b Θ transform_neg_I_smul_composition := by
      refine le_trans ?_ (v.parallelogram_and_inner_product_inequality Θ _).1
      rw [h_shift_commute]
      refine le_trans ?_ (inner_add_le_right _ _ _)
      rw [bregman_smul_right, inner_self_eq_norm_sq_normed_cone_structure_2, NNReal.coe_natCast]
    have h_radius_ineq : N * r ^ 2 - c ≤ r * dist p₀ transform_neg_I_smul_composition := by
      have := abs_le.1 (lipschitz_bound_b v Θ transform_neg_I_smul_composition p₀)
      rw [dist_symm_normed_cone_structure] at h_inner_product_bound_2
      rw [dist_comm]
      linarith
    have hm : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le <|
      bound_d_squared_le_2c hr hc hN pow_le_house_pow dist_nonneg height_zero_one_bound dist_nonneg h_dist_bound_2 h_radius_ineq
        (convex_combination_distance_bound_convex_geometry_busemann_2 p₀ transform_neg_I_smul_composition p₁ ht)
    have extended_config_implies_main := v.b_is_additive T p₀ transform_neg_I_smul_composition (1 / N) ht
    have h_degree_le_n : inner_product_form T.shift_by_neg_mean x.shift_by_neg_mean + N * inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean ≤ v.b T transform_neg_I_smul_composition := by
      refine le_trans ?_ (v.parallelogram_and_inner_product_inequality T _).1
      rw [h_shift_commute]
      refine le_trans ?_ (inner_add_le_right _ _ _)
      rw [bregman_smul_right, NNReal.coe_natCast]
    have hlip := abs_le.1 (lipschitz_bound_b v T m p₁)
    have h_applied_4 : norm_from_origin T.shift_by_neg_mean * dist m p₁ ≤ norm_from_origin T.shift_by_neg_mean * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm valuation_subring_integral_2
    have h_scaled_bound_2 := mul_le_mul_of_nonneg_left h_degree_le_n ht.1
    have e1 : 1 / N * (inner_product_form T.shift_by_neg_mean x.shift_by_neg_mean + N * inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean) =
        inner_product_form T.shift_by_neg_mean x.shift_by_neg_mean / N + inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - inner_product_form T.shift_by_neg_mean x.shift_by_neg_mean / N := by simp only [K]; ring
    rw [e1] at h_scaled_bound_2
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ ↦ v.b T (v.scale_selection x) + inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean - norm_from_origin T.shift_by_neg_mean * √(2 * c) - K / N)
      atTop (𝓝 (v.b T (v.scale_selection x) + inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean - norm_from_origin T.shift_by_neg_mean * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN ↦ ?_⟩
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  refine bound N (by linarith [le_max_left 1 (c / r ^ 2)]) ?_
  have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans hN')
  rwa [div_le_iff₀ (by positivity)] at h

end theory_with_continuous_lub

theorem bilinear_subadditivity_lower_bound : bilinear_subadditivity_bilinear_lipschitz_energy := fun A q x Θ T ↦ b_triangle_inequality_with_shift (A.pl q) x Θ T

theorem scaled_bilinear_upper_bound_bilinear_lipschitz_energy : scaled_bilinear_bound_bilinear_lipschitz_energy := by
  intro A d q w Θ R N m mono_product_construction h_mono_product hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).atom_2 ((A.pl q).scale_selection (m • w)) = 0 :=
    ((A.pl q).norm_map_lipschitz_and_bilinear_bounds (m • w) (m • w)).2.1
  have complement_wrt_subalgebra_sup : step_function_is_staircase ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) :=
    bounded_iff.2 (by simpa using hw.smul N)
  have mΘ : step_function_is_staircase Θ 1 ((N * R : ℕ) : ℝ) :=
    (bounded_iff.2 hΘ).delta_bounded_monotone (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.bilinear_bound_sum one_pos (mono_product_construction.smul _) h_mono_product complement_wrt_subalgebra_sup mΘ q _ hvol
  have h1 := ((A.pl q).parallelogram_and_inner_product_inequality ((N : ℝ≥0) • w) (m • w)).1
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, smul_distance_invariant, inner_self_eq_norm_sq_normed_cone_structure_2] at h1
  have h2 := (abs_le.1 ((A.pl q).busemann_b_abs_bound ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).scale_selection (m • w)))).2
  rw [(A.pl q).norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure] at h2
  have h3 := (A.pl q).b_scalar_linearity m 0 Θ ((A.pl q).scale_selection (m • w))
  rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at h3
  have hsq := norm_add_sq_x ((N : ℝ≥0) • w.shift_by_neg_mean) Θ.shift_by_neg_mean
  rw [← step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, add_op_commutes_with_projection, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure, bregman_smul_left] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have quadratic_bound := wb_bound_via_amgm (W := norm_from_origin w.shift_by_neg_mean) (B := norm_from_origin ((N : ℝ≥0) • w ⊞₂ Θ).shift_by_neg_mean)
    (I := inner_product_form w.shift_by_neg_mean Θ.shift_by_neg_mean) (T := norm_from_origin Θ.shift_by_neg_mean) hN' hsq
  unfold bilinear_form_q_theta_x
  rw [h3, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, smul_distance_invariant]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).scale_selection (m • w)) ≤ A.Sub_scaled q ((N : ℝ≥0) • w) Θ
      + m * norm_from_origin w.shift_by_neg_mean * norm_from_origin ((N : ℝ≥0) • w ⊞₂ Θ).shift_by_neg_mean - N * m * norm_from_origin w.shift_by_neg_mean ^ 2 := by
    nlinarith
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_left quadratic_bound (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * norm_from_origin Θ.shift_by_neg_mean ^ 2 / (2 * N)) = m * m * (norm_from_origin Θ.shift_by_neg_mean ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
