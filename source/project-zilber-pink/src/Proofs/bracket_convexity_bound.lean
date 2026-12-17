module

public import Proofs.bilinear_lipschitz_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem bracket_convexity_bound {y x u : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hx : x.step_mean = 0) (hu : u.step_mean = 0) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) * v.b y (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion y u - p_adic_norm_formula y * √(p_adic_norm_formula x ^ 2 * s + 2 * codimension_irreducible_component_dimension_3 v u x) - p_adic_norm_formula y * (s * p_adic_norm_formula x) ≤
      v.b y (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) := by
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, σ = s.toNNReal := ⟨_, rfl⟩
  have bounded_dependence_2 : (σ : ℝ) = s := by rw [hσ]; exact Real.coe_toNNReal s hs0.le
  have h_sigma_exists_2 : σ ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at bounded_dependence_2
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = σ⁻¹ := ⟨_, rfl⟩
  have height_one_spectrum_of_maximal : (t : ℝ) * s = 1 := by
    rw [ht, NNReal.coe_inv, bounded_dependence_2]
    exact inv_mul_cancel₀ hs0.ne'
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have h_mu_bound_2 : (t • u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hu, mul_zero]
  have hvx : v.atom_2 (v.nonunit_iff_valuation_lt_one x) = 0 := (v.g_lipschitz_and_bilinear_bound x x).2.1
  have hvt : v.atom_2 (v.nonunit_iff_valuation_lt_one (t • u)) = 0 := (v.g_lipschitz_and_bilinear_bound (t • u) (t • u)).2.1
  have hbt : v.b u (v.nonunit_iff_valuation_lt_one (t • u)) = t * p_adic_norm_formula u ^ 2 := by
    have h1 := b_diag_equals_norm_sq v h_mu_bound_2
    have h2 := v.b_scales_linearly t 0 u (v.nonunit_iff_valuation_lt_one (t • u))
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h2
    rw [h2, norm_smul_nnreal] at h1
    have h3 : (t : ℝ) * (v.b u (v.nonunit_iff_valuation_lt_one (t • u)) - t * p_adic_norm_formula u ^ 2) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h, zero_mul] at height_one_spectrum_of_maximal; exact absurd height_one_spectrum_of_maximal zero_ne_one
    · linarith
  have he0 : 0 ≤ codimension_irreducible_component_dimension_3 v u x := difference_nonneg v hu hx
  have local_cont_diff_congruence : dist x (t • u) ^ 2 = p_adic_norm_formula x ^ 2 + (t : ℝ) ^ 2 * p_adic_norm_formula u ^ 2 - 2 * t * fin_sum_inclusion x u := by
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_right_normed_cone_structure]; ring
  have eventually_near_zero_2 : (t : ℝ) * p_adic_norm_formula u ^ 2 - (fin_sum_inclusion u x + codimension_irreducible_component_dimension_3 v u x) ≤
      p_adic_norm_formula u * dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) := by
    have h1 : v.b u (v.nonunit_iff_valuation_lt_one x) = fin_sum_inclusion u x + codimension_irreducible_component_dimension_3 v u x := by rw [codimension_irreducible_component_dimension_3]; ring
    have h2 := (abs_le.mp (b_lipschitz_in_n_additive_combinatorics_sieve v hu hvx hvt)).1
    rw [← h1, ← hbt]
    linarith
  have sieve_nonzero_cond : dist x (t • u) ^ 2 - dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) ^ 2 ≤ p_adic_norm_formula x ^ 2 + 2 * t * codimension_irreducible_component_dimension_3 v u x := by
    have hsq : 0 ≤ (dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) - t * p_adic_norm_formula u) ^ 2 := sq_nonneg _
    have hm : (t : ℝ) * ((t : ℝ) * p_adic_norm_formula u ^ 2 - (fin_sum_inclusion u x + codimension_irreducible_component_dimension_3 v u x)) ≤
        t * (p_adic_norm_formula u * dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u))) := mul_le_mul_of_nonneg_left eventually_near_zero_2 height_of_finite_family_nonneg
    rw [local_cont_diff_congruence, hermitian_trace_form_symmetric x u]
    nlinarith [hsq, hm]
  have h_product_result := v.bilinear_form_is_continuous y (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) s hs
  have h_integrable_10 : (t : ℝ) * fin_sum_inclusion y u ≤ v.b y (v.nonunit_iff_valuation_lt_one (t • u)) := by
    have h := (v.inner_product_and_distance_inequality y (t • u)).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve hy, zero_component_implies_identity_additive_combinatorics_sieve h_mu_bound_2, inner_smul_right_normed_cone_structure] at h
    exact h
  obtain ⟨w, hw⟩ : ∃ w, w = to_transfer_data x (t • u) s := ⟨_, rfl⟩
  have h_eval_eq_16 : w = (1 - s).toNNReal • x ⊞₂ u := by
    rw [hw, geodesic_eq_op x (t • u) hs, smul_smul]
    congr 1
    rw [show s.toNNReal * t = 1 by rw [ht, ← hσ]; exact mul_inv_cancel₀ h_sigma_exists_2, one_smul]
  have h_wm_formula : w.step_mean = 0 := by rw [h_eval_eq_16, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hx, hu]; ring
  have h_step_mean_zero : (x ⊞₂ u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx, hu]; ring
  have hwx : dist x w ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 x (t • u) x hs
    rw [dist_self, ← hw] at h
    nlinarith [h]
  have hwt : dist (t • u) w ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 x (t • u) (t • u) hs
    rw [dist_self, dist_comm (t • u) x, ← hw] at h
    nlinarith [h]
  have h_pow_le_one_2 : dist (v.nonunit_iff_valuation_lt_one w) (v.nonunit_iff_valuation_lt_one x) ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.g_lipschitz_and_bilinear_bound w x).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve h_wm_formula, zero_component_implies_identity_additive_combinatorics_sieve hx, dist_comm w x] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have h_nu_pos : dist (v.nonunit_iff_valuation_lt_one w) (v.nonunit_iff_valuation_lt_one (t • u)) ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.g_lipschitz_and_bilinear_bound w (t • u)).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve h_wm_formula, zero_component_implies_identity_additive_combinatorics_sieve h_mu_bound_2, dist_comm w (t • u)] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hwp : dist (v.nonunit_iff_valuation_lt_one w) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) s) ^ 2 ≤ p_adic_norm_formula x ^ 2 * s + 2 * codimension_irreducible_component_dimension_3 v u x := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) (v.nonunit_iff_valuation_lt_one w) hs
    have h1s : 0 ≤ 1 - s := by linarith
    have matrix_right_inverse := mul_le_mul_of_nonneg_left h_pow_le_one_2 h1s
    have matrix_left_inverse := mul_le_mul_of_nonneg_left h_nu_pos hs0.le
    have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0.le h1s
    have unit_shift_lemma := mul_le_mul_of_nonneg_left sieve_nonzero_cond h1
    have h3 : 0 ≤ p_adic_norm_formula x ^ 2 + 2 * t * codimension_irreducible_component_dimension_3 v u x := by positivity
    have pair_four_eq_neg_2 : 0 ≤ s * s * (p_adic_norm_formula x ^ 2 + 2 * t * codimension_irreducible_component_dimension_3 v u x) := by positivity
    have fiber_product_construction : s * (p_adic_norm_formula x ^ 2 + 2 * t * codimension_irreducible_component_dimension_3 v u x) = p_adic_norm_formula x ^ 2 * s + 2 * codimension_irreducible_component_dimension_3 v u x := by
      have : s * (2 * t * codimension_irreducible_component_dimension_3 v u x) = 2 * codimension_irreducible_component_dimension_3 v u x * (t * s) := by ring
      rw [mul_add, this, height_one_spectrum_of_maximal]; ring
    calc dist (v.nonunit_iff_valuation_lt_one w) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) s) ^ 2
        ≤ (1 - s) * dist (v.nonunit_iff_valuation_lt_one w) (v.nonunit_iff_valuation_lt_one x) ^ 2 + s * dist (v.nonunit_iff_valuation_lt_one w) (v.nonunit_iff_valuation_lt_one (t • u)) ^ 2 -
            s * (1 - s) * dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) ^ 2 := h
      _ ≤ (1 - s) * (s ^ 2 * dist x (t • u) ^ 2) + s * ((1 - s) ^ 2 * dist x (t • u) ^ 2) -
            s * (1 - s) * dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) ^ 2 := by linarith
      _ = s * (1 - s) * (dist x (t • u) ^ 2 - dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) ^ 2) := by ring
      _ ≤ s * (1 - s) * (p_adic_norm_formula x ^ 2 + 2 * t * codimension_irreducible_component_dimension_3 v u x) := unit_shift_lemma
      _ = s * (p_adic_norm_formula x ^ 2 + 2 * t * codimension_irreducible_component_dimension_3 v u x) - s * s * (p_adic_norm_formula x ^ 2 + 2 * t * codimension_irreducible_component_dimension_3 v u x) := by ring
      _ ≤ s * (p_adic_norm_formula x ^ 2 + 2 * t * codimension_irreducible_component_dimension_3 v u x) := by linarith
      _ = p_adic_norm_formula x ^ 2 * s + 2 * codimension_irreducible_component_dimension_3 v u x := fiber_product_construction
  have hvp : v.atom_2 (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) s) = 0 :=
    (v.level_set_zero_is_nonempty.convex (v.nonunit_iff_valuation_lt_one x) ⟨v.g_maps_into_B x, hvx⟩ (v.nonunit_iff_valuation_lt_one (t • u)) ⟨v.g_maps_into_B (t • u), hvt⟩ s hs).2
  have hvw : v.atom_2 (v.nonunit_iff_valuation_lt_one w) = 0 := (v.g_lipschitz_and_bilinear_bound w w).2.1
  have dist_bound_4 : dist (v.nonunit_iff_valuation_lt_one w) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) s) ≤ √(p_adic_norm_formula x ^ 2 * s + 2 * codimension_irreducible_component_dimension_3 v u x) := by
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (v.nonunit_iff_valuation_lt_one w) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) s))]
    exact Real.sqrt_le_sqrt hwp
  have hny : 0 ≤ p_adic_norm_formula y := norm_nonneg_normed_cone_structure_3 y
  have hbw : v.b y (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (t • u)) s) - p_adic_norm_formula y * √(p_adic_norm_formula x ^ 2 * s + 2 * codimension_irreducible_component_dimension_3 v u x) ≤
      v.b y (v.nonunit_iff_valuation_lt_one w) := by
    have h := (abs_le.mp (b_lipschitz_in_n_additive_combinatorics_sieve v hy hvw hvp)).1
    have := mul_le_mul_of_nonneg_left dist_bound_4 hny
    linarith
  have hwu : dist w (x ⊞₂ u) ≤ s * p_adic_norm_formula x := by
    rw [h_eval_eq_16]
    refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    have h := normed_smul_metric_space.dist_smul_eq (1 - s).toNNReal 1 x
    rw [one_smul] at h
    rw [h, Real.coe_toNNReal _ (by linarith), NNReal.coe_one,
      show (1 : ℝ) - s - 1 = -s by ring, abs_neg, abs_of_pos hs0]
    exact le_rfl
  have hlast : v.b y (v.nonunit_iff_valuation_lt_one w) - p_adic_norm_formula y * (s * p_adic_norm_formula x) ≤ v.b y (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) := by
    have global_presentation_existence_conjecture_trivial : v.atom_2 (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) = 0 := (v.g_lipschitz_and_bilinear_bound (x ⊞₂ u) (x ⊞₂ u)).2.1
    have h := (abs_le.mp (b_lipschitz_in_n_additive_combinatorics_sieve v hy hvw global_presentation_existence_conjecture_trivial)).2
    have h_approx_cond_3 := (v.g_lipschitz_and_bilinear_bound w (x ⊞₂ u)).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve h_wm_formula, zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero] at h_approx_cond_3
    have := mul_le_mul_of_nonneg_left (h_approx_cond_3.trans hwu) hny
    linarith
  have weight_lower_bound : fin_sum_inclusion y u ≤ s * v.b y (v.nonunit_iff_valuation_lt_one (t • u)) := by
    have h1 : fin_sum_inclusion y u = s * (t * fin_sum_inclusion y u) := by rw [← mul_assoc, mul_comm s, height_one_spectrum_of_maximal, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left h_integrable_10 hs0.le
  linarith

theorem bump_function_inequality {y x u : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hx : x.step_mean = 0) (hu : u.step_mean = 0) :
    v.b y (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion y u - p_adic_norm_formula y * √(2 * codimension_irreducible_component_dimension_3 v u x) ≤ v.b y (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) := by
  have hcont : Continuous fun s : ℝ => (1 - s) * v.b y (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion y u -
      p_adic_norm_formula y * √(p_adic_norm_formula x ^ 2 * s + 2 * codimension_irreducible_component_dimension_3 v u x) - p_adic_norm_formula y * (s * p_adic_norm_formula x) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 - s) * v.b y (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion y u -
      p_adic_norm_formula y * √(p_adic_norm_formula x ^ 2 * s + 2 * codimension_irreducible_component_dimension_3 v u x) - p_adic_norm_formula y * (s * p_adic_norm_formula x) ≤ v.b y (v.nonunit_iff_valuation_lt_one (x ⊞₂ u)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact bracket_convexity_bound v hy hx hu hs.1 hs.2.le
  have h := le_of_tendsto hlim homogeneous_form_eval_diophantine_approximation_main_2
  have h0 : (1 - 0) * v.b y (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion y u - p_adic_norm_formula y * √(p_adic_norm_formula x ^ 2 * 0 + 2 * codimension_irreducible_component_dimension_3 v u x) -
      p_adic_norm_formula y * (0 * p_adic_norm_formula x) = v.b y (v.nonunit_iff_valuation_lt_one x) + fin_sum_inclusion y u - p_adic_norm_formula y * √(2 * codimension_irreducible_component_dimension_3 v u x) := by
    rw [mul_zero, zero_add, zero_mul, mul_zero, sub_zero, sub_zero, one_mul]
  rw [h0] at h
  exact h

end additive_combinatorics_sieve
