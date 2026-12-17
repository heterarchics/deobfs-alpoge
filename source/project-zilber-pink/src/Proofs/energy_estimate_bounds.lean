module
public import Proofs.field_step_inequality

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem insert_point_additivity {Λ : chain_threshold_structure K} {N : Finset (OnePoint K)} {s : OnePoint K} (hs : s ∉ N)
    (z : OnePoint K → M.F) (x : M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) [DecidableEq (OnePoint K)] :
    martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (insert s N) (Function.update z s x) ξ = martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z ξ + martingale_type_via_monotone_linear_growth.derivation_image s x ξ := by
  unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N, martingale_type_via_monotone_linear_growth.derivation_image w (Function.update z s x w) ξ = ∑ w ∈ N, martingale_type_via_monotone_linear_growth.derivation_image w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

theorem cost_bound_c_le_10o {L H q δ o G c : ℝ} (hL : 0 < L) (hq : 1 ≤ q) (hH : H ≤ q * L / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ho : 0 ≤ o) (hqc : q * c ≤ G) (hG : L * G ≤ 2 * (1 + δ) * o * L + H * ((1 + δ) * o + c)) : c ≤ 10 * o := by
  by_contra hc
  push_neg at hc
  have zero_character_bounded_denominator : 0 < q := by linarith
  have h1 : q * (10 * o) < q * c := mul_lt_mul_of_pos_left hc zero_character_bounded_denominator
  have h2 : 0 ≤ (q - 1) * o := mul_nonneg (by linarith) ho
  have h3 : 0 ≤ (1 - δ) * o := mul_nonneg (by linarith) ho
  have h4 : 0 ≤ q * ((1 - δ) * o) := mul_nonneg zero_character_bounded_denominator.le h3
  have hX : 0 < q * c / 2 - 2 * (1 + δ) * o - q * (1 + δ) * o / 2 := by nlinarith
  have log_l_bound := mul_pos hL hX
  have h5 : L * (q * c) ≤ L * G := mul_le_mul_of_nonneg_left hqc hL.le
  have reduction_coordinate_height_dichotomy : H * ((1 + δ) * o + c) ≤ q * L / 2 * ((1 + δ) * o + c) :=
    mul_le_mul_of_nonneg_right hH (by nlinarith)
  nlinarith

theorem energy_estimate_main {L δ o o₁ N U e P h_approx_bound_20 w_energy_param term_uqffxl S h_param_4 : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ho : 0 ≤ o)
    (ho₁ : 0 ≤ o₁) (ha : δ * L * N - o ≤ term_uqffxl)
    (hb : L * (δ * L) * e - (δ * L) ^ 2 * N / 2 - L * o - L ^ 2 * o₁ / 2 ≤ L * S)
    (hc : h_param_4 ≤ δ * L * (N + (h_approx_bound_20 + δ ^ 2 * w_energy_param + 2 * δ * P)) / 2) (hd : term_uqffxl + δ * S - h_param_4 ≤ 10 * o)
    (he : h_approx_bound_20 ≤ N + o₁) (hf : w_energy_param ≤ U + o₁) :
    e ≤ P + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * L) + 2 * o₁ / δ := by
  have p1 := mul_le_mul_of_nonneg_left hd hL.le
  have p2 := mul_le_mul_of_nonneg_left ha hL.le
  have two_pow_le_ack_three := mul_le_mul_of_nonneg_left hb hδ.le
  have pow_four_le_two_pow := mul_le_mul_of_nonneg_left hc hL.le
  have ad_H_is_diagonalizable := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ δ * L * L / 2)
  have hecke_Hv_satisfies_condition := mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ δ ^ 3 * L ^ 2 / 2)
  have prime_bound_3 : 0 ≤ (1 - δ) * o * L := mul_nonneg (mul_nonneg (by linarith) ho) hL.le
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have power_eight_le_two_pow : 0 ≤ δ * L ^ 2 * o₁ * (1 - δ ^ 2 / 2) := mul_nonneg (by positivity) (by linarith)
  have key : L * (δ ^ 2 * L * e) ≤ L * (δ ^ 2 * L * (P + δ * (N + U) / 2) + 12 * o + 2 * δ * L * o₁) := by
    nlinarith
  have strict_fderiv_matrix_exp := le_of_mul_le_mul_left key hL
  have hpos : 0 < δ ^ 2 * L := by positivity
  have fraction_surj : 12 * o / (δ ^ 2 * L) + 2 * o₁ / δ = (12 * o + 2 * δ * L * o₁) / (δ ^ 2 * L) := by
    field_simp
  rw [add_assoc, fraction_surj]
  have : e - (P + δ * (N + U) / 2) ≤ (12 * o + 2 * δ * L * o₁) / (δ ^ 2 * L) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
theorem energy_estimate_vector_valued (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (shifted_family HI δ : ℝ≥0) (effective_transfer_hyp : 0 < shifted_family) (h_prod_not_in_d : 0 < HI) (hi_le_half_product : (HI : ℝ) ≤ V.card * shifted_family / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' centralizer_module_def : M.F} (hT : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, centralizer_module_def ⊞₂ Fs v = T) (extended_sum_with_sigma def_height_bounds_and_constructions_5 N U e : ℝ)
    (hΦ : ∀ v ∈ V, p_adic_norm_formula (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, p_adic_norm_formula (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ fin_sum_inclusion (Φ v) (u v))
    {ξ η : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) (hη : η.martingale_integrable) (h_xi_pow_eq_one : p_adic_norm_formula ξ ^ 2 ≤ N + o₁) (h_eta_nonneg_2 : p_adic_norm_formula η ^ 2 ≤ U + o₁)
    (height_diff_bound : HI * def_height_bounds_and_constructions_5 - o ≤ martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (HI • centralizer_module_def) ξ - ξ.digit_weighted_with_piecewise_gamma)
    (h_lipschitz_bound : -o ≤ martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (HI • centralizer_module_def) η - η.digit_weighted_with_piecewise_gamma)
    (lipschitz_approx : ∀ v ∈ V, shifted_family * extended_sum_with_sigma - o ≤ martingale_type_via_monotone_linear_growth.derivation_image v (shifted_family • Fs v) ξ)
    (h_lipschitz_bound_3 : ∀ v ∈ V, shifted_family * U - o ≤ martingale_type_via_monotone_linear_growth.derivation_image v (shifted_family • Fs v) η)
    (h_approx_bound_23 : ∀ v ∈ V, (δ * shifted_family : ℝ≥0) * N - o ≤ martingale_type_via_monotone_linear_growth.derivation_image v ((δ * shifted_family) • Φ v) ξ)
    (lipschitz_bound : ∀ v ∈ V, shifted_family * U - o ≤ martingale_type_via_monotone_linear_growth.derivation_image v (shifted_family • u v) η)
    (height_bound_ineq : -HI * (extended_sum_with_sigma + def_height_bounds_and_constructions_5) - o ≤ HI * fin_sum_inclusion ξ (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ T'))
    (h_inner_product_bound_3 : -HI * U - o ≤ HI * fin_sum_inclusion η (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ T')) :
    e ≤ fin_sum_inclusion ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * shifted_family) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < shifted_family := by exact_mod_cast effective_transfer_hyp
  have hH : (0 : ℝ) < HI := by exact_mod_cast h_prod_not_in_d
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have moller_column_decomposition : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  obtain ⟨χ, w_def_x⟩ : ∃ χ : linear_recurrence_and_polynomial_bounds p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.martingale_integrable := w_def_x ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = martingale_type_via_monotone_linear_growth.derivation_image v z ξ + δ * martingale_type_via_monotone_linear_growth.derivation_image v z η - martingale_type_via_monotone_linear_growth.derivation_image v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨twist_unit, z_decomposition⟩ : ∃ twist_unit : OnePoint K → M.F, ∀ v,
      g v (shifted_family • Fs v) ≤ g v (twist_unit v) ∧ g v ((δ * shifted_family) • Φ v) ≤ g v (twist_unit v) :=
    ⟨fun v => if g v (shifted_family • Fs v) ≤ g v ((δ * shifted_family) • Φ v) then (δ * shifted_family) • Φ v else shifted_family • Fs v, fun v => by
      dsimp only
      split_ifs with h
      exacts [⟨h, le_rfl⟩, ⟨le_rfl, (not_le.mp h).le⟩]⟩
  have kernel_nonzero : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, exists_orthogonal_nilpotent_element⟩ := V.exists_min_image (fun v => g v (twist_unit v)) kernel_nonzero
  have hqc : (V.card : ℝ) * g w (twist_unit w) ≤ ∑ v ∈ V, g v (twist_unit v) := by
    have := Finset.card_nsmul_le_sum V (fun v => g v (twist_unit v)) (g w (twist_unit w)) exists_orthogonal_nilpotent_element
    rwa [nsmul_eq_mul] at this
  have hsum : ∑ v ∈ V, g v (twist_unit v) = ∑ v ∈ V, martingale_type_via_monotone_linear_growth.derivation_image v (twist_unit v) ξ + δ * ∑ v ∈ V, martingale_type_via_monotone_linear_growth.derivation_image v (twist_unit v) η -
      ∑ v ∈ V, martingale_type_via_monotone_linear_growth.derivation_image v (twist_unit v) χ := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := martingale_type_via_monotone_linear_growth.superadditive (insert OnePoint.infty V) (Function.update twist_unit OnePoint.infty (HI • centralizer_module_def)) hξ (hη.smul δ)
  rw [← w_def_x, martingale_type_via_monotone_linear_growth.energy_smul] at hb
  simp only [insert_point_additivity hV] at hb
  unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration at hb
  have h1 := field_step_inequality p OnePoint.infty w (HI • centralizer_module_def) hχ
  rw [inner_smul_right_normed_cone_structure] at h1
  have h_mul_le_mul_16 := mul_le_mul_of_nonneg_left h_lipschitz_bound hd.le
  have hG : ∑ v ∈ V, g v (twist_unit v) ≤ HI * fin_sum_inclusion (χ.box_sum_over_finite_set w) centralizer_module_def - HI * def_height_bounds_and_constructions_5 + o + δ * o := by
    rw [hsum]
    linarith
  have hA := normed_smul_metric_space.additive_pairing (χ.box_sum_over_finite_set w) centralizer_module_def (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.determinant_increases_distance (χ.box_sum_over_finite_set w)
  have hD := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation χ (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ T') w
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity] at hD
  have hE := normed_smul_metric_space.additive_pairing (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ T') ξ (δ • η)
  rw [← w_def_x, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ T') ξ, hermitian_trace_form_symmetric (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ T') η, hermitian_trace_form_symmetric (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ T') χ] at hE
  have hB := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound χ w (shifted_family • Fs w)
  rw [inner_smul_left_nnreal, hermitian_trace_form_symmetric (Fs w)] at hB
  have h_approx_bound_19 := (z_decomposition w).1
  rw [hg] at h_approx_bound_19
  have delta_eq_difference := mul_le_mul_of_nonneg_left (h_lipschitz_bound_3 w hw) hd.le
  have bdd_above_witness : shifted_family * extended_sum_with_sigma - o + δ * (shifted_family * U - o) - g w (twist_unit w) ≤ shifted_family * fin_sum_inclusion (χ.box_sum_over_finite_set w) (Fs w) := by
    linarith [lipschitz_approx w hw]
  have h_submodule_le : fin_sum_inclusion (χ.box_sum_over_finite_set w) centralizer_module_def ≤ -fin_sum_inclusion ξ (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ T') - δ * fin_sum_inclusion η (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ T') - fin_sum_inclusion (χ.box_sum_over_finite_set w) (Fs w) := by
    linarith
  have q_bracket_bound := mul_le_mul_of_nonneg_left hG hL.le
  have pm_identity := mul_le_mul_of_nonneg_left h_submodule_le (mul_pos hL hH).le
  have ev_negation_identity := mul_le_mul_of_nonneg_left height_bound_ineq hL.le
  have four_arg_typed_product := mul_le_mul_of_nonneg_left h_inner_product_bound_3 (mul_pos hL hd).le
  have field_extension_rational_function_closure := mul_le_mul_of_nonneg_left bdd_above_witness hH.le
  have v_le_bound_expr : (shifted_family : ℝ) * ∑ v ∈ V, g v (twist_unit v) ≤
      2 * (1 + δ) * o * shifted_family + HI * ((1 + δ) * o + g w (twist_unit w)) := by
    linarith
  have h_aeval_eq_submodule : g w (twist_unit w) ≤ 10 * o :=
    cost_bound_c_le_10o hL (by exact_mod_cast hq) hi_le_half_product hd.le moller_column_decomposition ho hqc v_le_bound_expr
  have hgt := (z_decomposition w).2
  rw [hg] at hgt
  have ha := h_approx_bound_23 w hw
  push_cast at ha
  have hlip := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z η w (shifted_family • u w) ((δ * shifted_family) • Φ w)
  have modular_difference_expression_derivative : dist (shifted_family • u w) ((δ * shifted_family) • Φ w) ^ 2 ≤ (shifted_family : ℝ) ^ 2 * U + ((δ : ℝ) * shifted_family) ^ 2 * N -
      2 * shifted_family * (δ * shifted_family) * e := by
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, norm_smul_nnreal, bracket_group_invariant, mul_pow, mul_pow, hu w hw, hΦ w hw, hermitian_trace_form_symmetric (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ shifted_family * (δ * shifted_family) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have sq_nonneg_dist := sq_nonneg (dist (shifted_family • u w) ((δ * shifted_family) • Φ w) - shifted_family * p_adic_norm_formula η)
  have r1 := mul_le_mul_of_nonneg_left hlip hL.le
  have r2 := mul_le_mul_of_nonneg_left (lipschitz_bound w hw) hL.le
  have minimum_exponential_sum_implies_zero_derivative := mul_le_mul_of_nonneg_left h_eta_nonneg_2 (sq_nonneg (shifted_family : ℝ))
  have h_derivative_def : shifted_family * (δ * shifted_family) * e - (δ * shifted_family) ^ 2 * N / 2 - shifted_family * o - shifted_family ^ 2 * o₁ / 2 ≤
      (shifted_family : ℝ) * martingale_type_via_monotone_linear_growth.derivation_image w ((δ * shifted_family) • Φ w) η := by
    linarith
  have hcf := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound χ w ((δ * shifted_family) • Φ w)
  rw [inner_smul_left_nnreal] at hcf
  have hcs := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 (Φ w) (χ.box_sum_over_finite_set w))
  rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3] at hcs
  have hQ : p_adic_norm_formula χ ^ 2 = p_adic_norm_formula ξ ^ 2 + (δ : ℝ) ^ 2 * p_adic_norm_formula η ^ 2 + 2 * δ * fin_sum_inclusion ξ η := by
    rw [w_def_x, normed_smul_metric_space.norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure]
    ring
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ δ * shifted_family := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs height_of_finite_family_nonneg
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (p_adic_norm_formula (Φ w)) (p_adic_norm_formula χ)) height_of_finite_family_nonneg
  have h_lipschitz_bound_2 : martingale_type_via_monotone_linear_growth.derivation_image w ((δ * shifted_family) • Φ w) χ ≤
      δ * shifted_family * (N + (p_adic_norm_formula ξ ^ 2 + δ ^ 2 * p_adic_norm_formula η ^ 2 + 2 * δ * fin_sum_inclusion ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact energy_estimate_main hL hd moller_column_decomposition ho ho₁ ha h_derivative_def h_lipschitz_bound_2 (by linarith) h_xi_pow_eq_one h_eta_nonneg_2

end additive_combinatorics_sieve.Field.main_existence_theorem
