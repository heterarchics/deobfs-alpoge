module
public import Proofs.energy_estimate_bounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field.main_existence_theorem

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 800000 in
theorem main_distance_bound_lattice_approximation_and_height_bounds (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (shifted_family HI δ a₀ : ℝ≥0) (effective_transfer_hyp : 0 < shifted_family) (h_prod_not_in_d : 0 < HI) (hi_le_half_product : (HI : ℝ) ≤ V.card * shifted_family / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha₀ : 0 < a₀) (h_a0_le_shifted : a₀ ≤ shifted_family)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' centralizer_module_def : M.F} (hT : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, centralizer_module_def ⊞₂ Fs v = T) (extended_sum_with_sigma def_height_bounds_and_constructions_5 mX' mY' N U e : ℝ)
    (hΦ : ∀ v ∈ V, norm_from_origin (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, norm_from_origin (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ inner_product_form (Φ v) (u v))
    {ξ η : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) (hη : η.martingale_integrable) (h_xi_pow_eq_one : norm_from_origin ξ ^ 2 ≤ N + o₁) (h_eta_nonneg_2 : norm_from_origin η ^ 2 ≤ U + o₁)
    (height_diff_bound : HI * def_height_bounds_and_constructions_5 - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (HI • centralizer_module_def) ξ - ξ.sup_value)
    (h_lipschitz_bound : HI * mY' - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (HI • centralizer_module_def) η - η.sup_value)
    (lipschitz_approx : ∀ v ∈ V, shifted_family * extended_sum_with_sigma - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension v (shifted_family • Fs v) ξ)
    (h_lipschitz_bound_5 : ∀ v ∈ V, shifted_family * mX' - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension v (shifted_family • Fs v) η)
    (h_approx_bound_25 : ∀ v ∈ V, (δ * a₀ : ℝ≥0) * N - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension v ((δ * a₀) • Φ v) ξ)
    (lipschitz_bound : ∀ v ∈ V, a₀ * U - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension v (a₀ • u v) η)
    (height_bound_ineq : -HI * (extended_sum_with_sigma + def_height_bounds_and_constructions_5) - o ≤ HI * inner_product_form ξ (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ T'))
    (h_inner_product_bound_6 : -HI * (mX' + mY') - o ≤ HI * inner_product_form η (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ T')) :
    e ≤ inner_product_form ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * a₀) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < shifted_family := by exact_mod_cast effective_transfer_hyp
  have hH : (0 : ℝ) < HI := by exact_mod_cast h_prod_not_in_d
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have moller_column_decomposition : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have h_poly_coeff_nonneg : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  obtain ⟨χ, w_def_x⟩ : ∃ χ : linear_recurrence_and_polynomial_bounds p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.martingale_integrable := w_def_x ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = martingale_type_via_monotone_linear_growth.lipschitz_extension v z ξ + δ * martingale_type_via_monotone_linear_growth.lipschitz_extension v z η - martingale_type_via_monotone_linear_growth.lipschitz_extension v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨off_diagonal_block, z_decomposition⟩ : ∃ off_diagonal_block : OnePoint K → M.F, ∀ v,
      g v (shifted_family • Fs v) ≤ g v (off_diagonal_block v) ∧ g v ((δ * a₀) • Φ v) ≤ g v (off_diagonal_block v) :=
    ⟨fun v => if g v (shifted_family • Fs v) ≤ g v ((δ * a₀) • Φ v) then (δ * a₀) • Φ v else shifted_family • Fs v, fun v => by
      dsimp only
      split_ifs with h
      exacts [⟨h, le_rfl⟩, ⟨le_rfl, (not_le.mp h).le⟩]⟩
  have kernel_nonzero_2 : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, exists_orthogonal_nilpotent_element⟩ := V.exists_min_image (fun v => g v (off_diagonal_block v)) kernel_nonzero_2
  have hqc : (V.card : ℝ) * g w (off_diagonal_block w) ≤ ∑ v ∈ V, g v (off_diagonal_block v) := by
    have := Finset.card_nsmul_le_sum V (fun v => g v (off_diagonal_block v)) (g w (off_diagonal_block w)) exists_orthogonal_nilpotent_element
    rwa [nsmul_eq_mul] at this
  have hsum : ∑ v ∈ V, g v (off_diagonal_block v) = ∑ v ∈ V, martingale_type_via_monotone_linear_growth.lipschitz_extension v (off_diagonal_block v) ξ + δ * ∑ v ∈ V, martingale_type_via_monotone_linear_growth.lipschitz_extension v (off_diagonal_block v) η -
      ∑ v ∈ V, martingale_type_via_monotone_linear_growth.lipschitz_extension v (off_diagonal_block v) χ := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := martingale_type_via_monotone_linear_growth.superadditive (insert OnePoint.infty V) (Function.update off_diagonal_block OnePoint.infty (HI • centralizer_module_def)) hξ (hη.smul δ)
  rw [← w_def_x, martingale_type_via_monotone_linear_growth.energy_smul] at hb
  simp only [insert_point_additivity hV] at hb
  unfold martingale_type_via_monotone_linear_growth.divisibility_relation at hb
  have h1 := field_step_inequality p OnePoint.infty w (HI • centralizer_module_def) hχ
  rw [inner_smul_right_normed_cone_structure] at h1
  have h_mul_le_mul_14 := mul_le_mul_of_nonneg_left h_lipschitz_bound hd.le
  have hG : ∑ v ∈ V, g v (off_diagonal_block v) ≤ HI * inner_product_form (χ.support_pair w) centralizer_module_def - HI * def_height_bounds_and_constructions_5 - δ * (HI * mY') + o + δ * o := by
    rw [hsum]
    linarith
  have hA := normed_smul_metric_space.additive_pairing (χ.support_pair w) centralizer_module_def (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.determinant_increases_distance (χ.support_pair w)
  have hD := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation χ (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ T') w
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity] at hD
  have hE := normed_smul_metric_space.additive_pairing (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ T') ξ (δ • η)
  rw [← w_def_x, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ T') ξ, inner_symm_normed_cone_structure (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ T') η, inner_symm_normed_cone_structure (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ T') χ] at hE
  have hB := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound χ w (shifted_family • Fs w)
  rw [inner_smul_left_nnreal, inner_symm_normed_cone_structure (Fs w)] at hB
  have h_approx_bound_21 := (z_decomposition w).1
  rw [hg] at h_approx_bound_21
  have j_cusp_form_discriminant_decay := mul_le_mul_of_nonneg_left (h_lipschitz_bound_5 w hw) hd.le
  have bdd_above_witness : shifted_family * extended_sum_with_sigma - o + δ * (shifted_family * mX' - o) - g w (off_diagonal_block w) ≤ shifted_family * inner_product_form (χ.support_pair w) (Fs w) := by
    linarith [lipschitz_approx w hw]
  have h_submodule_le : inner_product_form (χ.support_pair w) centralizer_module_def ≤ -inner_product_form ξ (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ T') - δ * inner_product_form η (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ T') - inner_product_form (χ.support_pair w) (Fs w) := by
    linarith
  have q_bracket_bound := mul_le_mul_of_nonneg_left hG hL.le
  have pm_identity := mul_le_mul_of_nonneg_left h_submodule_le (mul_pos hL hH).le
  have ev_negation_identity := mul_le_mul_of_nonneg_left height_bound_ineq hL.le
  have four_arg_typed_product := mul_le_mul_of_nonneg_left h_inner_product_bound_6 (mul_pos hL hd).le
  have field_extension_rational_function_closure := mul_le_mul_of_nonneg_left bdd_above_witness hH.le
  have v_le_bound_expr : (shifted_family : ℝ) * ∑ v ∈ V, g v (off_diagonal_block v) ≤
      2 * (1 + δ) * o * shifted_family + HI * ((1 + δ) * o + g w (off_diagonal_block w)) := by
    linarith
  have h_aeval_eq_submodule : g w (off_diagonal_block w) ≤ 10 * o :=
    cost_bound_c_le_10o hL (by exact_mod_cast hq) hi_le_half_product hd.le moller_column_decomposition ho hqc v_le_bound_expr
  have hgt := (z_decomposition w).2
  rw [hg] at hgt
  have ha := h_approx_bound_25 w hw
  push_cast at ha
  have hlip := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z η w (a₀ • u w) ((δ * a₀) • Φ w)
  have modular_difference_expression_derivative : dist (a₀ • u w) ((δ * a₀) • Φ w) ^ 2 ≤ (a₀ : ℝ) ^ 2 * U + ((δ : ℝ) * a₀) ^ 2 * N -
      2 * a₀ * (δ * a₀) * e := by
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, norm_smul_nnreal, smul_invariant_dist, mul_pow, mul_pow, hu w hw, hΦ w hw, inner_symm_normed_cone_structure (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ a₀ * (δ * a₀) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have sq_nonneg_dist := sq_nonneg (dist (a₀ • u w) ((δ * a₀) • Φ w) - a₀ * norm_from_origin η)
  have r1 := mul_le_mul_of_nonneg_left hlip h_poly_coeff_nonneg.le
  have r2 := mul_le_mul_of_nonneg_left (lipschitz_bound w hw) h_poly_coeff_nonneg.le
  have real_inequality_convexity := mul_le_mul_of_nonneg_left h_eta_nonneg_2 (sq_nonneg (a₀ : ℝ))
  have h_derivative_def : a₀ * (δ * a₀) * e - (δ * a₀) ^ 2 * N / 2 - a₀ * o - a₀ ^ 2 * o₁ / 2 ≤
      (a₀ : ℝ) * martingale_type_via_monotone_linear_growth.lipschitz_extension w ((δ * a₀) • Φ w) η := by
    linarith
  have hcf := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound χ w ((δ * a₀) • Φ w)
  rw [inner_smul_left_nnreal] at hcf
  have hcs := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 (Φ w) (χ.support_pair w))
  rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3] at hcs
  have hQ : norm_from_origin χ ^ 2 = norm_from_origin ξ ^ 2 + (δ : ℝ) ^ 2 * norm_from_origin η ^ 2 + 2 * δ * inner_product_form ξ η := by
    rw [w_def_x, normed_smul_metric_space.norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure]
    ring
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ δ * a₀ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs height_of_finite_family_nonneg
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (norm_from_origin (Φ w)) (norm_from_origin χ)) height_of_finite_family_nonneg
  have h_lipschitz_bound_2 : martingale_type_via_monotone_linear_growth.lipschitz_extension w ((δ * a₀) • Φ w) χ ≤
      δ * a₀ * (N + (norm_from_origin ξ ^ 2 + δ ^ 2 * norm_from_origin η ^ 2 + 2 * δ * inner_product_form ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact energy_estimate_main h_poly_coeff_nonneg hd moller_column_decomposition ho ho₁ ha h_derivative_def h_lipschitz_bound_2 (by linarith) h_xi_pow_eq_one h_eta_nonneg_2

end spectral_character_approximation.lattice_approximation_and_height_bounds
