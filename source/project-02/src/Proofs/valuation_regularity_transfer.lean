import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



section

open CategoryTheory AlgebraicGeometry KaehlerDifferential geometric_setup_field_extension_valuation

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (p : Spec (.of L) ⟶ X)

theorem valuation_implies_regularity {f : X.functionField} {a : L} (h : stalk_eval_at_point p f a) :
    f ∈ stalk_image_subring (derivative_region p) := by
  obtain ⟨a', h1, -⟩ := h
  exact ⟨a', h1⟩

theorem valuation_multiplicative_scheme_function_field_main_construction {f g : X.functionField} {a b : L} (hf : stalk_eval_at_point p f a)
    (hg : stalk_eval_at_point p g b) :
    stalk_eval_at_point p (f * g) (a * b) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  obtain ⟨b', rfl, rfl⟩ := hg
  exact ⟨a' * b', map_mul _ _ _, map_mul _ _ _⟩

theorem valuation_power_scheme_function_field_main_construction {f : X.functionField} {a : L} (hf : stalk_eval_at_point p f a) (m : ℕ) :
    stalk_eval_at_point p (f ^ m) (a ^ m) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  exact ⟨a' ^ m, map_pow _ _ _, map_pow _ _ _⟩

theorem valuation_unique_scheme_function_field_main_construction (ad_module_type : evaluation_at_maximal_ideal) {f : X.functionField} {a b : L}
    (ha : stalk_eval_at_point p f a) (hb : stalk_eval_at_point p f b) : a = b := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := ad_module_type X L p
  obtain ⟨h, rfl⟩ := (hψ f a).1 ha
  obtain ⟨h', rfl⟩ := (hψ f b).1 hb
  rfl

theorem valuation_inverse_scheme_function_field_main_construction (ad_module_type : evaluation_at_maximal_ideal) {f : X.functionField} {a : L} (ha : stalk_eval_at_point p f a)
    (ha0 : a ≠ 0) :
    stalk_eval_at_point p f⁻¹ a⁻¹ := by
  obtain ⟨⟨ψ, hψ, h_period_pair_eq⟩, -⟩ := ad_module_type X L p
  obtain ⟨h, rfl⟩ := (hψ f _).1 ha
  have hu := (h_period_pair_eq ⟨f, h⟩).1 ha0
  refine (hψ _ _).2 ⟨hu.2.2, ?_⟩
  have : ψ ⟨f⁻¹, hu.2.2⟩ * ψ ⟨f, h⟩ = 1 := by
    rw [← map_mul, ← map_one ψ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hu.1)
  exact eq_inv_of_mul_eq_one_left this

end

theorem scalar_mul_power_map {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (a : K)
    (ω : Ω[K⁄k]) :
    omega_tprod k m (a • ω) = a ^ m • omega_tprod k m ω := by
  unfold omega_tprod
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) (fun _ => a) (fun _ => ω)]
  simp

theorem valuation_transfer_across_morphisms (ad_module_type : evaluation_at_maximal_ideal) (uniform_bounded_oestreicher : iterative_approximation_estimates) (SL : regularity_condition)
    {Φ : geometric_setup_field_extension_valuation} {E : Type} [Field E] (φ : Φ.pullback_context E) (m : ℕ) (η : Φ.K) (η' : φ.C.field)
    (y : φ.C.X)
    (κ : φ.C.field) (h_nonneg_expression : κ ≠ 0) (hκ : stalk_eval_at_point φ.q (Φ.c (φ.i y) / Φ.c (derivative_region φ.q)) κ)
    (hη : stalk_eval_at_point φ.q (η / Φ.c (derivative_region φ.q) ^ m) η')
    (hreg : η / Φ.c (φ.i y) ^ m ∈ stalk_image_subring (φ.i y)) :
    η' * (κ⁻¹) ^ m ∈ stalk_image_subring y ∧ ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ φ.C.X) a,
      derivative_region p = y → (stalk_eval_at_point (p ≫ φ.i) (η / Φ.c (φ.i y) ^ m) a ↔ stalk_eval_at_point p (η' * (κ⁻¹) ^ m) a) := by
  obtain ⟨-, hR⟩ := uniform_bounded_oestreicher φ.C.X Φ.X φ.i
  obtain ⟨f', h_witness_134, fourth_component, -, hiff⟩ := hR y _ hreg
  have h1 := (SL Φ (φ.i y)).1
  have h2 := (SL Φ (derivative_region φ.q)).1
  have hg : stalk_eval_at_point φ.q (η / Φ.c (φ.i y) ^ m) (η' * (κ⁻¹) ^ m) := by
    have := valuation_multiplicative_scheme_function_field_main_construction _ hη
      (valuation_power_scheme_function_field_main_construction _ (valuation_inverse_scheme_function_field_main_construction _ ad_module_type hκ h_nonneg_expression) m)
    convert this using 1
    rw [inv_div, div_pow]
    field_simp
  obtain rfl := valuation_unique_scheme_function_field_main_construction _ ad_module_type h_witness_134 hg
  exact ⟨fourth_component, hiff⟩

end


theorem implication_chain_four_conclusion : implication_chain_nine_hypotheses := by
  intro G _ ad_module_type uniform_bounded_oestreicher forcing_condition_index core_existence_statement SL commutation_relation_with_lifting matrix_factorization_inductive Φ E _ _ φ x
  obtain ⟨τ, hτ, -⟩ := (G.transcendental_periodicity_condition_holds E φ.C 0).1 x
  obtain ⟨-, h_tau_commutes, h_intro_var_48⟩ := core_existence_statement E φ.C x τ hτ
  obtain ⟨ϑ, h_threshold_pos⟩ := commutation_relation_with_lifting Φ E φ
  obtain ⟨h_mat_factor, h_factorization_6, h_factor_7, hreg, pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero, e0, he0, factorization_result⟩ := matrix_factorization_inductive Φ E φ ϑ h_threshold_pos x.sequence_term
  obtain ⟨e2, e2_exists, h_dual_deriv_2⟩ := hreg τ h_tau_commutes
  obtain ⟨e1, h_encode_eq, h_zero_2⟩ := h_intro_var_48 pair_zero_eq_encode_decode_state rational_in_zmultiples_implies_zero
  have he : e0 = e1 * e2 := by
    have h := factorization_result.symm.trans h_zero_2
    rw [h_dual_deriv_2, smul_smul] at h
    have h' := smul_left_injective φ.C.field h_threshold_pos.1 h
    exact mul_right_cancel₀ h_factorization_6 (by rw [h']; ring)
  have he1 : e1 ≠ 0 := fun h => he0.1 (by rw [he, h, zero_mul])
  have e2_intertwining : e2 ≠ 0 := fun h => he0.1 (by rw [he, h, mul_zero])
  have e2_inv_in_stalk : e2⁻¹ ∈ stalk_image_subring x.sequence_term := by
    have : e2⁻¹ = e1 * e0⁻¹ := by rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ he1, one_mul]
    rw [this]
    exact mul_mem h_encode_eq he0.2.2
  obtain ⟨⟨ψ, h_intertwining_cond, h_extension_6⟩, -⟩ := ad_module_type φ.C.X E x.1
  obtain ⟨l, hl⟩ : ∃ l, ψ ⟨e2⁻¹, e2_inv_in_stalk⟩ = l := ⟨_, rfl⟩
  have h_l_in_v : stalk_eval_at_point x.1 e2⁻¹ l := (h_intertwining_cond _ _).2 ⟨e2_inv_in_stalk, hl⟩
  have h_last_bound : l ≠ 0 :=
    hl ▸ (h_extension_6 ⟨e2⁻¹, e2_inv_in_stalk⟩).2 ⟨inv_ne_zero e2_intertwining, e2_inv_in_stalk, by rw [inv_inv]; exact e2_exists⟩
  have hw0 : e2 * h_mat_factor ≠ 0 := mul_ne_zero e2_intertwining h_factorization_6
  refine ⟨τ, (e2 * h_mat_factor)⁻¹, l, hτ, h_last_bound, ?_, ?_⟩
  · rw [h_dual_deriv_2, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    exact h_threshold_pos
  intro T m η η' α hT eta_bound hα hα0
  have h_tendsto_sum : derivative_region (CategoryTheory.CategoryStruct.comp x.1 φ.i) = φ.i x.sequence_term := rfl
  rw [h_tendsto_sum] at hα
  refine ⟨?_, ?_, mul_ne_zero hα0 (pow_ne_zero _ h_last_bound)⟩
  · simp only [submodule_infimum_outside_set, Submodule.mem_iInf]
    intro y hy
    obtain ⟨h_pair_7, h_factorization_step, h_factor_8, -, successor_x, hfy, eval_mv_poly_map, h_vanishing_6, h_valuation_bound_17⟩ := matrix_factorization_inductive Φ E φ ϑ h_threshold_pos y
    have hR := (valuation_transfer_across_morphisms ad_module_type uniform_bounded_oestreicher SL φ m η η' y h_pair_7 h_factorization_step h_factor_8 eta_bound
      (hT y hy)).1
    have theta_eq_eval_inverse : ϑ = (eval_mv_poly_map * h_pair_7)⁻¹ • KaehlerDifferential.D E φ.C.field successor_x := by
      rw [h_valuation_bound_17, smul_smul, inv_mul_cancel₀ (mul_ne_zero h_vanishing_6.1 h_factorization_step), one_smul]
    have hs : (η' * (e2 * h_mat_factor)⁻¹ ^ m) • omega_tprod E m (KaehlerDifferential.D E φ.C.field τ)
        = (η' * h_pair_7⁻¹ ^ m * eval_mv_poly_map⁻¹ ^ m) • omega_tprod E m (KaehlerDifferential.D E φ.C.field successor_x) := by
      rw [mul_smul, ← scalar_mul_power_map, h_dual_deriv_2, smul_smul, inv_mul_cancel₀ hw0,
        one_smul, theta_eq_eval_inverse, scalar_mul_power_map, smul_smul]
      congr 1
      ring
    rw [hs]
    exact Submodule.subset_span
      ⟨_, mul_mem hR (pow_mem h_vanishing_6.2.2 m), fun _ => successor_x, fun _ => hfy, rfl⟩
  · have hR := valuation_transfer_across_morphisms ad_module_type uniform_bounded_oestreicher SL φ m η η' x.sequence_term h_mat_factor h_factorization_6 h_factor_7 eta_bound
      (by have h := valuation_implies_regularity _ hα; rwa [h_tendsto_sum] at h)
    have frame_derivative_formula := (hR.2 E x.1 α rfl).1 hα
    have global_presentation_existence_conjecture_trivial := valuation_multiplicative_scheme_function_field_main_construction _ frame_derivative_formula (valuation_power_scheme_function_field_main_construction _ h_l_in_v m)
    refine ((forcing_condition_index E φ.C).2.2 x _ _).1 ?_
    convert global_presentation_existence_conjecture_trivial using 1
    ring

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
