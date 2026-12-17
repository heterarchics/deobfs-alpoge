module

public import Proofs.weierstrass_torsion_height

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma height_nonneg_height_bound_algebraic_independence (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma one_le_one_plus_log_discriminant : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma weierstrass_conductor_bound (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, kodaira_type_indicator v W ≤ 1) :
    curve_conductor_height W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold curve_conductor_height
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v boolean_component_weight ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra h_mem_set
    have h2 : kodaira_type_indicator v W ≠ 2 := by have := hS v h_mem_set; omega
    simp [Function.mem_support, h2] at boolean_component_weight

private lemma conditional_result_from_hypotheses (hR : j_height_bound_conjecture_valuation_height_bounds_5) (hT : height_decomposition_bound_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : j_invariant_height_bound_valuation_height_bounds_5_2) :
    height_bound_by_conductor_valuation_height_bounds_5_3 := by
  intro d
  obtain ⟨C, hC⟩ := hR
  obtain ⟨A, hA⟩ := left_kernel_of_one_minus_eps (1 / 200) (by norm_num) d
  refine ⟨8 * (7 * |C| + |A|), fun F _ _ hd W p hΔ hp h_extra_26 h_det_norm_lower_bound ↦ ?_⟩
  have hl := one_le_one_plus_log_discriminant (F := F)
  have anti_commute := hA F hd W hΔ
  set l := 1 + log |(discr F : ℝ)|
  have hh := height_nonneg_height_bound_algebraic_independence (j_invariant_variant W)
  have h_bound_32 := hC F W p hΔ hp (by omega) h_det_norm_lower_bound
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ h_extra_26
  have fraction_surj : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h_mul_le_mul_18 := mul_le_mul_of_nonneg_right fraction_surj hh
  have h_span_ideal : |C| ≤ |C| * l := le_mul_of_one_le_right (abs_nonneg C) hl
  have last_witness : A * l ≤ |A| * l := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_abs_l_nonneg : 0 ≤ |A| * l := mul_nonneg (abs_nonneg A) (by linarith)
  linarith [le_abs_self C, abs_nonneg C]

theorem main_conjunction_of_two_properties : conjunction_of_height_and_finiteness := by
  intro hR hT left_kernel_of_one_minus_eps
  have homog_poly_span_dim := conditional_result_from_hypotheses hR hT left_kernel_of_one_minus_eps
  refine ⟨homog_poly_span_dim, fun F _ _ S ↦ ?_⟩
  obtain ⟨A, hA⟩ := homog_poly_span_dim (finrank ℚ F)
  set B := 85 * ((∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
    A * (1 + log |(discr F : ℝ)|) with b_def
  refine (finite_setOfPred_logHeight₁_le F (finrank ℚ F * B)).subset ?_
  rintro _ ⟨W, p, hΔ, rfl, hS, hp, h_extra_26, h_det_norm_lower_bound⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := hA F rfl W p hΔ hp h_extra_26 h_det_norm_lower_bound
  have hS' := weierstrass_conductor_bound W S hS
  have h_approx_bound_9 : ht (j_invariant_variant W) ≤ B := by rw [b_def]; linarith
  exact (div_le_iff₀' hd).mp h_approx_bound_9

end valuation_height_bounds_4
