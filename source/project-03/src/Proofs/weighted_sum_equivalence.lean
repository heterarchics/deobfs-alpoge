module
public import Proofs.valuation_push_coefficients

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open Polynomial IntermediateField bounded_height_framework.V

open valuation_adjoin_simple in
theorem weighted_sum_change_of_variables_implies_equivalence_preservation : prop_implies_heights_valuations_kahler_4 := by
  intro reduce_polynomial_identity_to_S k _ _ G G' ⟨E, _, _, t, y, s, w, hG, hG'⟩
  classical
  obtain ⟨P₁, Q₁, hQ₁, ht⟩ := exists_divisor_for_nonzero_element (show t ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₂, Q₂, hQ₂, hy⟩ := exists_divisor_for_nonzero_element (show y ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₃, Q₃, h_q3, hs⟩ := exists_divisor_for_nonzero_element (show s ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  obtain ⟨P₄, Q₄, four_term_decomposition, hw⟩ := exists_divisor_for_nonzero_element (show w ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  have hl : aeval t G.leadingCoeff ≠ 0 := aeval_t_nonzero hG.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG.natDegree_pos))
  have hl' : aeval s G'.leadingCoeff ≠ 0 := aeval_t_nonzero hG'.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG'.natDegree_pos))
  have hd := nonvanishing_derivative_under_seminormative_condition hG'
  obtain ⟨Γ₂, B₂, hB₂, -, poly_identity_reduced⟩ := reduce_polynomial_identity_to_S k E G' s w 0 hG'
    {t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹}
  obtain ⟨Γ₁, B₁, hB₁, -, poly_identity_reduction⟩ := reduce_polynomial_identity_to_S k E G t y 0 hG
    {t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹}
  refine ⟨Γ₁ ∪ Γ₂ ∪ (coefficients_of_bivariate_polynomial G ∪ coefficients_of_bivariate_polynomial G' ∪ coefficients_of_bivariate_polynomial (derivative G') ∪ coefficients_of_bivariate_polynomial (C G.leadingCoeff) ∪
    coefficients_of_bivariate_polynomial (C G'.leadingCoeff) ∪ coefficients_of_bivariate_polynomial P₁ ∪ coefficients_of_bivariate_polynomial Q₁ ∪ coefficients_of_bivariate_polynomial P₂ ∪ coefficients_of_bivariate_polynomial Q₂ ∪ coefficients_of_bivariate_polynomial P₃ ∪ coefficients_of_bivariate_polynomial Q₃ ∪
    coefficients_of_bivariate_polynomial P₄ ∪ coefficients_of_bivariate_polynomial Q₄), ?_⟩
  intro F _ canonical_lift_to_function h_ih_result_5 K _ _ t₁ y₁ infimum_related_value
  have hc : ∀ P : k[X][X], (∀ c ∈ coefficients_of_bivariate_polynomial P, c ∈ Γ₁ ∪ Γ₂ ∪ (coefficients_of_bivariate_polynomial G ∪ coefficients_of_bivariate_polynomial G' ∪ coefficients_of_bivariate_polynomial (derivative G') ∪
      coefficients_of_bivariate_polynomial (C G.leadingCoeff) ∪ coefficients_of_bivariate_polynomial (C G'.leadingCoeff) ∪ coefficients_of_bivariate_polynomial P₁ ∪ coefficients_of_bivariate_polynomial Q₁ ∪ coefficients_of_bivariate_polynomial P₂ ∪ coefficients_of_bivariate_polynomial Q₂ ∪
      coefficients_of_bivariate_polynomial P₃ ∪ coefficients_of_bivariate_polynomial Q₃ ∪ coefficients_of_bivariate_polynomial P₄ ∪ coefficients_of_bivariate_polynomial Q₄)) → ∀ i j, (P.coeff i).coeff j ∈ canonical_lift_to_function.A :=
    fun P hP => coefficients_in_subring P fun c hc => h_ih_result_5.1 c (hP c hc)
  have cG := hc G (by intro c hc; simp [hc])
  have h_computable_14 := hc G' (by intro c hc; simp [hc])
  have sigma_embedding_s_component := hc (derivative G') (by intro c hc; simp [hc])
  have cl : ∀ j, G.leadingCoeff.coeff j ∈ canonical_lift_to_function.A := fun j => by
    simpa using hc (C G.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have h_in_closure_3 : ∀ j, G'.leadingCoeff.coeff j ∈ canonical_lift_to_function.A := fun j => by
    simpa using hc (C G'.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have c₁ := hc P₁ (by intro c hc; simp [hc])
  have d₁ := hc Q₁ (by intro c hc; simp [hc])
  have c₂ := hc P₂ (by intro c hc; simp [hc])
  have d₂ := hc Q₂ (by intro c hc; simp [hc])
  have c₃ := hc P₃ (by intro c hc; simp [hc])
  have d₃ := hc Q₃ (by intro c hc; simp [hc])
  have c₄ := hc P₄ (by intro c hc; simp [hc])
  have h_dvd_trans := hc Q₄ (by intro c hc; simp [hc])
  obtain ⟨z, h_intro_var_14, h_xj_in_o, hzt, hzy, -⟩ := poly_identity_reduction K (push K canonical_lift_to_function) ⟨fun g hg => h_ih_result_5.1 g (by simp [hg]), h_ih_result_5.2⟩ t₁ y₁
    (by rw [spec_commutes_with_push, evalEval_map_eq_eval2]; exact infimum_related_value.root)
    (by rw [map_poly_commutes_with_push, eval_map, ← aeval_def]; exact aeval_t_nonzero infimum_related_value.transcendental (map_poly_ne_zero canonical_lift_to_function hB₁))
  have one_point_measure_def : ∀ x ∈ ({t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹} : Finset E), x ∈ z.A :=
    h_intro_var_14.1
  set s₁ := z.val s with hs₁
  set w₁ := z.val w with hw₁
  have ev : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ canonical_lift_to_function.A) → ∀ a b : E, a ∈ z.A → b ∈ z.A →
      _ := fun P hP a b ha hb => bivariate_eval2_mem_and_val_commute h_xj_in_o P hP ha hb
  have ht₁ : t₁ = (spec canonical_lift_to_function P₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec canonical_lift_to_function Q₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₁ d₁ s w (one_point_measure_def s (by simp)) (one_point_measure_def w (by simp))
    rw [← hzt, valuation_map_div z (one_point_measure_def t (by simp)) hQ.1 (one_point_measure_def _ (by simp)) hQ₁ ht,
      (ev P₁ c₁ s w (one_point_measure_def s (by simp)) (one_point_measure_def w (by simp))).2, hQ.2]
  have hy₁ : y₁ = (spec canonical_lift_to_function P₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec canonical_lift_to_function Q₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₂ d₂ s w (one_point_measure_def s (by simp)) (one_point_measure_def w (by simp))
    rw [← hzy, valuation_map_div z (one_point_measure_def y (by simp)) hQ.1 (one_point_measure_def _ (by simp)) hQ₂ hy,
      (ev P₂ c₂ s w (one_point_measure_def s (by simp)) (one_point_measure_def w (by simp))).2, hQ.2]
  have s1_iterate_le : s₁ = (spec canonical_lift_to_function P₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec canonical_lift_to_function Q₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₃ d₃ t y (one_point_measure_def t (by simp)) (one_point_measure_def y (by simp))
    rw [hs₁, valuation_map_div z (one_point_measure_def s (by simp)) hQ.1 (one_point_measure_def _ (by simp)) h_q3 hs,
      (ev P₃ c₃ t y (one_point_measure_def t (by simp)) (one_point_measure_def y (by simp))).2, hQ.2, hzt, hzy]
  have h_w1_eq : w₁ = (spec canonical_lift_to_function P₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec canonical_lift_to_function Q₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₄ h_dvd_trans t y (one_point_measure_def t (by simp)) (one_point_measure_def y (by simp))
    rw [hw₁, valuation_map_div z (one_point_measure_def w (by simp)) hQ.1 (one_point_measure_def _ (by simp)) four_term_decomposition hw,
      (ev P₄ c₄ t y (one_point_measure_def t (by simp)) (one_point_measure_def y (by simp))).2, hQ.2, hzt, hzy]
  have bounded_integral_power_and_root : (spec canonical_lift_to_function G').eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ = 0 := by
    rw [← (ev G' h_computable_14 s w (one_point_measure_def s (by simp)) (one_point_measure_def w (by simp))).2, hG'.root, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  have hlc : aeval s₁ (lift_polynomial_heights_valuations_kahler canonical_lift_to_function G'.leadingCoeff) ≠ 0 := by
    have h := aeval_coeff_mem_and_val_commute h_xj_in_o _ h_in_closure_3 (one_point_measure_def s (by simp))
    rw [← h.2]
    exact val_ne_zero_x z h.1 (one_point_measure_def _ (by simp)) hl'
  have logHeight_nat_bound : (spec canonical_lift_to_function G').natDegree = G'.natDegree :=
    map_iterated_poly_natDegree canonical_lift_to_function fun h => hlc (by rw [h, map_zero])
  have eval_split_vars_hom_map : (spec canonical_lift_to_function G').map (aeval s₁ : F[X] →ₐ[F] K).toRingHom ≠ 0 := map_leading_coeff_nonzero_implies_map_ne_zero canonical_lift_to_function _ hlc
  have h_proj_in_span : (spec canonical_lift_to_function G').map (adjoin_simple_eval_ring_hom_valuation_adjoin_simple s₁) ≠ 0 :=
    map_leading_coeff_nonzero_implies_map_ne_zero canonical_lift_to_function _ fun h => hlc (by rw [← adjoin_simple_eval_coeq_valuation_adjoin_simple, h]; rfl)
  have pred_trace : Transcendental F s₁ :=
    transcendental_from_bivariate_relation (spec canonical_lift_to_function G') (spec canonical_lift_to_function P₁) (spec canonical_lift_to_function Q₁) eval_split_vars_hom_map bounded_integral_power_and_root (ht₁ ▸ infimum_related_value.transcendental)
  have hmem : ∀ x ∈ ({s₁, w₁} : Set K), x ∈ F⟮s₁, w₁⟯ := fun x hx => subset_adjoin F _ hx
  have hadj : F⟮s₁, w₁⟯ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← infimum_related_value.adjoin_eq, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    have h1 := hmem s₁ (by simp)
    have h2 := hmem w₁ (by simp)
    exact ⟨ht₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _),
      hy₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _)⟩
  have hint := isIntegral_of_eval_eq_zero h_proj_in_span bounded_integral_power_and_root
  refine ⟨s₁, w₁, pred_trace, hadj, bounded_integral_power_and_root, logHeight_nat_bound ▸ hG'.natDegree_pos, ?_⟩
  rw [finrank_eq_minpoly_degree hadj hint]
  refine le_antisymm ?_ (minpoly_degree_le_under_range_condition h_proj_in_span bounded_integral_power_and_root)
  let ι := algebraMap K (AlgebraicClosure K)
  have h_finite_dim_3 : ∀ c : F, ι (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c :=
    fun c => (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) c).symm
  have iota_sum_eq_j_pow : Transcendental F (ι s₁) := fun ⟨p, hp, h0⟩ =>
    pred_trace ⟨p, hp, ι.injective (by rw [phi_commutes_with_aeval ι h_finite_dim_3, h0, map_zero])⟩
  have h_lift_ne_zero : (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom (lift_polynomial_heights_valuations_kahler canonical_lift_to_function G'.leadingCoeff) ≠ 0 := by
    change aeval (ι s₁) _ ≠ 0
    rw [← phi_commutes_with_aeval ι h_finite_dim_3]
    exact (_root_.map_ne_zero ι).mpr hlc
  have h_nat_degree_le_p := natDegree_map_of_leadingCoeff_ne_zero (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom
    (show _ ≠ 0 by rw [leadingCoeff, logHeight_nat_bound, spec_coeff]; exact h_lift_ne_zero)
  rw [← h_nat_degree_le_p]
  refine (root_degree_bound_via_derivative (map_leading_coeff_nonzero_implies_map_ne_zero canonical_lift_to_function _ h_lift_ne_zero)
    (Polynomial.map_ne_zero (f := ι.comp (algebraMap F⟮s₁⟯ K)) (minpoly.ne_zero hint)) fun w' hw' => ?_).trans (natDegree_map_le)
  have hw'' : (spec canonical_lift_to_function G').eval₂ (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom w' = 0 := by
    rwa [IsRoot, eval_map] at hw'
  obtain ⟨z', h_eq_7, z_prime_in_o, h_z'_property, lift_eq_2, -⟩ := poly_identity_reduced (AlgebraicClosure K) (push _ canonical_lift_to_function)
    ⟨fun g hg => h_ih_result_5.1 g (by simp [hg]), h_ih_result_5.2⟩ (ι s₁) w' (by rw [spec_commutes_with_push, evalEval_map_eq_eval2]; exact hw'')
    (by rw [map_poly_commutes_with_push, eval_map, ← aeval_def]; exact aeval_t_nonzero iota_sum_eq_j_pow (map_poly_ne_zero canonical_lift_to_function hB₂))
  have h_all_in_set : ∀ x ∈ ({t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹} : Finset E), x ∈ z'.A := h_eq_7.1
  have eval2_vanishing_specialized : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ canonical_lift_to_function.A) → ∀ a b : E, a ∈ z'.A → b ∈ z'.A →
      _ := fun P hP a b ha hb => bivariate_eval2_mem_and_val_commute z_prime_in_o P hP ha hb
  set t' := z'.val t
  set y'' := z'.val y
  have h_extra_49 : (spec canonical_lift_to_function G).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' = 0 := by
    rw [← (eval2_vanishing_specialized G cG t y (h_all_in_set t (by simp)) (h_all_in_set y (by simp))).2, hG.root, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  have hlt : aeval t' (lift_polynomial_heights_valuations_kahler canonical_lift_to_function G.leadingCoeff) ≠ 0 := by
    have h := aeval_coeff_mem_and_val_commute z_prime_in_o _ cl (h_all_in_set t (by simp))
    rw [← h.2]
    exact val_ne_zero_x z' h.1 (h_all_in_set _ (by simp)) hl
  have integrality_under_hasse_derivative_property : ι s₁ = (spec canonical_lift_to_function P₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec canonical_lift_to_function Q₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := eval2_vanishing_specialized Q₃ d₃ t y (h_all_in_set t (by simp)) (h_all_in_set y (by simp))
    rw [← h_z'_property, valuation_map_div z' (h_all_in_set s (by simp)) hQ.1 (h_all_in_set _ (by simp)) h_q3 hs,
      (eval2_vanishing_specialized P₃ c₃ t y (h_all_in_set t (by simp)) (h_all_in_set y (by simp))).2, hQ.2]
  have hwv : w' = (spec canonical_lift_to_function P₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec canonical_lift_to_function Q₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := eval2_vanishing_specialized Q₄ h_dvd_trans t y (h_all_in_set t (by simp)) (h_all_in_set y (by simp))
    rw [← lift_eq_2, valuation_map_div z' (h_all_in_set w (by simp)) hQ.1 (h_all_in_set _ (by simp)) four_term_decomposition hw,
      (eval2_vanishing_specialized P₄ c₄ t y (h_all_in_set t (by simp)) (h_all_in_set y (by simp))).2, hQ.2]
  have ht' : Transcendental F t' :=
    transcendental_from_bivariate_relation (spec canonical_lift_to_function G) (spec canonical_lift_to_function P₃) (spec canonical_lift_to_function Q₃) (map_leading_coeff_nonzero_implies_map_ne_zero canonical_lift_to_function _ hlt) h_extra_49 (integrality_under_hasse_derivative_property ▸ iota_sum_eq_j_pow)
  let φ₀ : F⟮t₁⟯ →+* AlgebraicClosure K :=
    (algebraMap F⟮t'⟯ (AlgebraicClosure K)).comp (alg_equiv_of_transcendentals infimum_related_value.transcendental ht' : F⟮t₁⟯ →+* F⟮t'⟯)
  have hφ₀ : φ₀.comp (adjoin_simple_eval_ring_hom_valuation_adjoin_simple t₁) = (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom :=
    RingHom.ext fun p => by
      simp only [RingHom.comp_apply, φ₀, RingHom.coe_coe, alg_equiv_sends_gen_to_gen]
      exact adjoin_simple_eval_coeq_valuation_adjoin_simple t' p
  have hz₀ : (minpoly F⟮t₁⟯ y₁).eval₂ φ₀ y'' = 0 := minpoly_root_factors_through_G infimum_related_value φ₀ y'' (by rw [eval₂_map, hφ₀]; exact h_extra_49)
  set σ := embedding_difference_extension infimum_related_value φ₀ y'' hz₀
  have sigma_2 : ∀ c : F, σ (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply F F⟮t₁⟯ K, lift_extends_phi]
    simp [φ₀]
  have sigma_tendsto : σ t₁ = t' := by
    have h1 : t₁ = algebraMap F⟮t₁⟯ K (adjoin_simple_eval_ring_hom_valuation_adjoin_simple t₁ X) := by simp [adjoin_simple_eval_ring_hom_valuation_adjoin_simple]
    rw [h1, lift_extends_phi, ← RingHom.comp_apply, hφ₀]
    simp
  have h_y_exists : σ y₁ = y'' := lift_sends_y_to_x infimum_related_value φ₀ y'' hz₀
  have bounded_dependence_6 : σ s₁ = ι s₁ := by
    rw [integrality_under_hasse_derivative_property, s1_iterate_le, map_div₀, map_eval₂ σ sigma_2, map_eval₂ σ sigma_2, sigma_tendsto, h_y_exists]
  have h_sigma_prop_3 : σ w₁ = w' := by
    rw [hwv, h_w1_eq, map_div₀, map_eval₂ σ sigma_2, map_eval₂ σ sigma_2, sigma_tendsto, h_y_exists]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.derivative_map, eval_map, ← spec_commutes_with_derivative canonical_lift_to_function G' h_computable_14, ← h_z'_property, ← lift_eq_2,
      ← (eval2_vanishing_specialized (derivative G') sigma_embedding_s_component s w (h_all_in_set s (by simp)) (h_all_in_set w (by simp))).2]
    have h := eval2_vanishing_specialized (derivative G') sigma_embedding_s_component s w (h_all_in_set s (by simp)) (h_all_in_set w (by simp))
    exact val_ne_zero_x z' h.1 (h_all_in_set _ (by simp)) hd
  · have hcomp : ι.comp (algebraMap F⟮s₁⟯ K) = σ.comp (algebraMap F⟮s₁⟯ K) :=
      RingHom.ext fun c => (ring_hom_agree_on_adjoin_simple σ ι sigma_2 h_finite_dim_3 bounded_dependence_6 c.2).symm
    rw [IsRoot, eval_map, hcomp, ← h_sigma_prop_3, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

end valuation_height_bounds_3.heights_valuations_kahler
