module
public import Proofs.cone_data_evaluation
import Proofs.valuation_normalization

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial height_bound_roth_theorem valuation_normalization_zeta

section Class

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

theorem generator_in_ideal {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hG : G ∈ 𝒞.noetherian_basis) : G ∈ 𝒞.I := by
  have h := Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h]
  exact Submodule.subset_span hG

omit [NumberField L] [NumberField L'] in
theorem cocycle_formula_with_weight (Dc : table_data 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Dc.lift_to_away_den t y = fun v =>
      algebraMap L L' Dc.s ^ Sum.elim (fun _ => 1) 𝒞.wt v * 𝒞.cone_combined_map t y v := by
  funext v
  rcases v with a | j <;> simp [table_data.lift_to_away_den, Cone.cone_eval_map, Cone.cone_combined_map]

omit [NumberField L] [NumberField L'] in
theorem cocycle_ratio_formula (D nonvanishing_product_condition_index_type : table_data 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') (hs : D.s ≠ 0)
    (v : 𝒞.θ ⊕ 𝒞.η) :
    nonvanishing_product_condition_index_type.lift_to_away_den t y v = algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s) ^ 𝒞.action_2 v * D.lift_to_away_den t y v := by
  have hs' : algebraMap L L' D.s ≠ 0 := (map_ne_zero _).mpr hs
  rcases v with a | j <;> simp [table_data.lift_to_away_den, Cone.cone_eval_map, Cone.action_2, div_pow] <;>
    field_simp

theorem minimal_polynomial_derivative_nonzero {K : Type} [Field K] [NumberField K] (θ : K) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ)) ≠ 0 := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)

variable (ζ : height_bound_roth_theorem 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (c : Bool) (Dc : table_data 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

theorem eval_at_minpoly_root_eq_algebra_map (hd : Dc.divisor_data_condition d₀ _ c t y ζ) :
    zeta_aeval_composition ζ Dc.l_prime (poly_from_X_values c) = algebraMap L L' Dc.sc_nnreal :=
  zeta_aeval_linear_combination ζ _ _ _ _ _ (fun k => by
    rw [eval_zeta_on_generator, eval_zeta_on_ratio ζ (c := c) (l := index_d2_inj c k)
      (by simp [matches_bool_inl, index_d2_inj])]) hd.2.2.2.1

theorem eval_at_minpoly_root_on_direct_sum (hd : Dc.divisor_data_condition d₀ _ c t y ζ) (v : 𝒞.θ ⊕ 𝒞.η) :
    zeta_aeval_composition ζ Dc.l_prime (evaluation_pair c v) = Dc.lift_to_away_den t y v := by
  rcases v with a | j
  · exact zeta_aeval_prim_lift ζ c _ _ _ _ _ _ (eval_at_minpoly_root_eq_algebra_map ζ c Dc hd) (fun k => by
      rw [eval_zeta_on_generator, eval_zeta_on_ratio ζ (c := c) (l := inject_theta_fin_d0 c a k)
        (by simp [matches_bool_inl, inject_theta_fin_d0])]) (hd.2.2.2.2.1 a)
  · exact zeta_aeval_linear_combination ζ _ _ _ _ _ (fun k => by
      rw [eval_zeta_on_generator, eval_zeta_on_ratio ζ (c := c) (l := inject_eta_fin_dprime c j k)
        (by simp [matches_bool_inl, inject_eta_fin_dprime])]) (hd.2.2.2.2.2.1 j)

theorem eval_at_minpoly_root_of_special_poly (hd : Dc.divisor_data_condition d₀ _ c t y ζ) :
    zeta_aeval_composition ζ Dc.l_prime (poly_from_X_values_c c) = Dc.G :=
  zeta_aeval_linear_combination ζ _ _ _ _ _ (fun k => by
    rw [eval_zeta_on_generator, eval_zeta_on_ratio ζ (c := c) (l := inject_fin_dprime c k)
      (by simp [matches_bool_inl, inject_fin_dprime])]) hd.2.2.2.2.2.2.1

theorem eval_at_minpoly_root_of_transformed_poly (hd : Dc.divisor_data_condition d₀ _ c t y ζ) (f : 𝒞.Φ) :
    zeta_aeval_composition ζ Dc.l_prime (poly_from_phi c f) = Dc.A f :=
  zeta_aeval_linear_combination ζ _ _ _ _ _ (fun k => by
    rw [eval_zeta_on_generator, eval_zeta_on_ratio ζ (c := c) (l := inject_phi_fin_dprime c f k)
      (by simp [matches_bool_inl, inject_phi_fin_dprime])]) (hd.2.2.2.2.2.2.2 f)

theorem vanishing_of_transformed_poly_coefficient (θ : L')
    (exists_orthogonal_nilpotent_element : minpoly ℚ θ = monic_poly_with_rational_coeffs _ (ζ (den c)) (fun k => ζ (index_d1_inj c k)))
    (h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ (Module.finrank ℚ L'))) (hh : zeta_aeval_composition ζ θ h = 0)
    (k : Fin (Module.finrank ℚ L')) : eval_zeta_ring_hom ζ (extract_coefficients_gaussian_theta_transformations c h k) = 0 := by
  rw [extract_coefficients_gaussian_theta_transformations, monic_coeff_map_commute _ (char_poly_monic_gaussian_theta_transformations c), ideal_map_endo_eq ζ c θ exists_orthogonal_nilpotent_element]
  exact minpoly_root_coefficients_vanish _ _ hh _

theorem norm_equals_zeta_eval_of_monic_poly (θ : L') (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (exists_orthogonal_nilpotent_element : minpoly ℚ θ = monic_poly_with_rational_coeffs _ (ζ (den c)) (fun k => ζ (index_d1_inj c k)))
    (h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ (Module.finrank ℚ L'))) :
    eval_zeta_ring_hom ζ (discriminant_of_polynomial (monic_polynomial_degree_dprime c) (Module.finrank ℚ L') h) =
      Algebra.norm ℚ (zeta_aeval_composition ζ θ h) := by
  rw [resultant_commutes_with_ring_map_gaussian_theta_transformations _ (char_poly_monic_gaussian_theta_transformations c), ideal_map_endo_eq ζ c θ exists_orthogonal_nilpotent_element, norm_eq_weighted_homogeneous_minpoly hθ]
  rfl

theorem derivative_comp_eval_eq_aeval_derivative_minpoly (hd : Dc.divisor_data_condition d₀ _ c t y ζ) :
    zeta_aeval_composition ζ Dc.l_prime ((Polynomial.derivative (monic_polynomial_degree_d0 c)).comp (poly_from_X_values c)) =
      algebraMap L L' (Polynomial.aeval Dc.sc_nnreal (Polynomial.derivative (minpoly ℚ Dc.sc_nnreal))) := by
  rw [zeta_aeval_comp, eval_at_minpoly_root_eq_algebra_map ζ c Dc hd, ← Polynomial.derivative_map,
    minpoly_eq_map_d_zero ζ c Dc.sc_nnreal hd.2.2.1, Polynomial.aeval_algebraMap_apply]

theorem vanishing_under_zeta_of_indexed_poly (g : ℕ) (boolean_component_weight : Dc.moment_condition g t y) (hd : Dc.divisor_data_condition d₀ _ c t y ζ)
    (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0)
    (i : index_type_A 𝒞 (Module.finrank ℚ L')) :
    eval_zeta_ring_hom ζ (gen_family_A g c i) = 0 := by
  have existence_special_eigenvector := eval_at_minpoly_root_on_direct_sum ζ c Dc hd
  rcases i with k | ⟨G, k⟩ | k
  · refine vanishing_of_transformed_poly_coefficient ζ c Dc.l_prime hd.2.1 _ ?_ k
    rw [zeta_aeval_comp, eval_at_minpoly_root_eq_algebra_map ζ c Dc hd, minpoly_eq_map_d_zero ζ c Dc.sc_nnreal hd.2.2.1,
      Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  · refine vanishing_of_transformed_poly_coefficient ζ c Dc.l_prime hd.2.1 _ ?_ k
    rw [zeta_aeval_mv_poly]
    simp only [existence_special_eigenvector]
    rw [cocycle_formula_with_weight]
    exact aeval_weighted_scaling_ideal_vanishing _ _ _ 𝒞.I 𝒞.cohomology_at_zero hI G.1 (generator_in_ideal G.2)
  · refine vanishing_of_transformed_poly_coefficient ζ c Dc.l_prime hd.2.1 _ ?_ k
    simp only [map_sub, map_sum, map_mul, map_pow, zeta_aeval_mv_poly, existence_special_eigenvector,
      eval_at_minpoly_root_of_special_poly ζ c Dc hd, eval_at_minpoly_root_of_transformed_poly ζ c Dc hd]
    rw [boolean_component_weight.2.2.2.2, sub_self]

theorem zeta_image_of_constructed_poly_equals_target (g a : ℕ) (boolean_component_weight : Dc.moment_condition g t y) (hd : Dc.divisor_data_condition d₀ _ c t y ζ) :
    eval_zeta_ring_hom ζ (gen_derivative_power g a c) = Dc.norm_derivative_power g a := by
  rw [gen_derivative_power, norm_equals_zeta_eval_of_monic_poly ζ c Dc.l_prime boolean_component_weight.1 hd.2.1, table_data.norm_derivative_power, map_pow,
    map_pow, map_mul, derivative_comp_eval_eq_aeval_derivative_minpoly ζ c Dc hd, eval_at_minpoly_root_of_special_poly ζ c Dc hd]

theorem nonvanishing_triple_under_zeta (g : ℕ) (boolean_component_weight : Dc.moment_condition g t y) (hd : Dc.divisor_data_condition d₀ _ c t y ζ) :
    eval_zeta_ring_hom ζ (discriminant_of_polynomial (monic_polynomial_degree_dprime c) (Module.finrank ℚ L')
      (Polynomial.derivative (monic_polynomial_degree_dprime c))) ≠ 0 ∧
    eval_zeta_ring_hom ζ (discriminant_of_polynomial (monic_polynomial_degree_dprime c) (Module.finrank ℚ L')
      ((Polynomial.derivative (monic_polynomial_degree_d0 c)).comp (poly_from_X_values c))) ≠ 0 ∧
    eval_zeta_ring_hom ζ (discriminant_of_polynomial (monic_polynomial_degree_dprime c) (Module.finrank ℚ L') (poly_from_X_values_c c)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [norm_equals_zeta_eval_of_monic_poly ζ c Dc.l_prime boolean_component_weight.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff]
  · rw [zeta_aeval_eq_map_aeval, ← Polynomial.derivative_map, ideal_map_endo_eq ζ c Dc.l_prime hd.2.1]
    exact minimal_polynomial_derivative_nonzero _
  · rw [derivative_comp_eval_eq_aeval_derivative_minpoly ζ c Dc hd]
    exact (map_ne_zero _).mpr (minimal_polynomial_derivative_nonzero _)
  · rw [eval_at_minpoly_root_of_special_poly ζ c Dc hd]
    exact boolean_component_weight.2.2.2.1

end Class

section Final

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'] (ζ : height_bound_roth_theorem 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (D nonvanishing_product_condition_index_type : table_data 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

omit [NumberField L] [Algebra L L'] in
theorem zeta_eval_of_eq_target (hx : pair_height_conditions d₀ _ D nonvanishing_product_condition_index_type ζ) :
    zeta_aeval_composition ζ D.l_prime poly_from_fixed_values = nonvanishing_product_condition_index_type.l_prime :=
  zeta_aeval_linear_combination ζ _ _ _ _ _ (fun k => by
    rw [eval_zeta_on_generator, eval_zeta_on_special_ratio ζ (l := inject_fin_dprime_left k)
      (by simp [is_fin_dprime_subcase, inject_fin_dprime_left])])
    hx.2.1

omit [NumberField L] [Algebra L L'] in
theorem zeta_eval_of_eq_source (hx : pair_height_conditions d₀ _ D nonvanishing_product_condition_index_type ζ) :
    zeta_aeval_composition ζ nonvanishing_product_condition_index_type.l_prime poly_from_other_fixed_values = D.l_prime :=
  zeta_aeval_linear_combination ζ _ _ _ _ _ (fun k => by
    rw [eval_zeta_on_generator, eval_zeta_on_special_ratio ζ (l := inject_fin_dprime_right k)
      (by simp [is_fin_dprime_subcase, inject_fin_dprime_right])]) hx.2.2.1

theorem zeta_eval_of_eq_ratio (hd : D.divisor_data_condition d₀ _ true t y ζ)
    (hx : pair_height_conditions d₀ _ D nonvanishing_product_condition_index_type ζ) :
    zeta_aeval_composition ζ D.l_prime poly_eval_true_fixed = algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s) :=
  zeta_aeval_prim_lift ζ true _ _ _ _ _ _ (eval_at_minpoly_root_eq_algebra_map ζ true D hd) (fun k => by
    rw [eval_zeta_on_generator, eval_zeta_on_special_ratio ζ (l := inject_fin_d0 k)
      (by simp [is_fin_dprime_subcase, inject_fin_d0])])
    hx.2.2.2

theorem norm_of_zeta_image_equals_norm_of_ratio (g : ℕ) (boolean_component_weight : D.moment_condition g t y) (hd : D.divisor_data_condition d₀ _ true t y ζ)
    (hx : pair_height_conditions d₀ _ D nonvanishing_product_condition_index_type ζ) :
    eval_zeta_ring_hom ζ gen_base_element = Algebra.norm ℚ (algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s)) := by
  rw [gen_base_element, norm_equals_zeta_eval_of_monic_poly ζ true D.l_prime boolean_component_weight.1 hd.2.1,
    zeta_eval_of_eq_ratio ζ D nonvanishing_product_condition_index_type hd hx]

theorem vanishing_under_zeta_of_dual_indexed_poly (g : ℕ) (boolean_component_weight : D.moment_condition g t y) (hd : D.divisor_data_condition d₀ _ true t y ζ)
    (h_sum_in_span : nonvanishing_product_condition_index_type.divisor_data_condition d₀ _ false t y ζ) (hx : pair_height_conditions d₀ _ D nonvanishing_product_condition_index_type ζ)
    (i : index_type_B 𝒞 (Module.finrank ℚ L')) : eval_zeta_ring_hom ζ (gen_family_B i) = 0 := by
  rcases i with k | k | ⟨v, k⟩
  · refine vanishing_of_transformed_poly_coefficient ζ true D.l_prime hd.2.1 _ ?_ k
    rw [zeta_aeval_comp, zeta_eval_of_eq_target ζ D nonvanishing_product_condition_index_type hx, ideal_map_endo_eq ζ false nonvanishing_product_condition_index_type.l_prime h_sum_in_span.2.1,
      minpoly.aeval]
  · refine vanishing_of_transformed_poly_coefficient ζ true D.l_prime hd.2.1 _ ?_ k
    rw [map_sub, zeta_aeval_comp, zeta_eval_of_eq_target ζ D nonvanishing_product_condition_index_type hx, zeta_aeval_X, ← zeta_aeval_eq_map_aeval,
      zeta_eval_of_eq_source ζ D nonvanishing_product_condition_index_type hx, sub_self]
  · refine vanishing_of_transformed_poly_coefficient ζ true D.l_prime hd.2.1 _ ?_ k
    rw [map_sub, map_mul, map_pow, zeta_aeval_comp, zeta_eval_of_eq_target ζ D nonvanishing_product_condition_index_type hx,
      ← zeta_aeval_eq_map_aeval, eval_at_minpoly_root_on_direct_sum ζ false nonvanishing_product_condition_index_type h_sum_in_span, zeta_eval_of_eq_ratio ζ D nonvanishing_product_condition_index_type hd hx,
      eval_at_minpoly_root_on_direct_sum ζ true D hd, cocycle_ratio_formula D nonvanishing_product_condition_index_type t y boolean_component_weight.2.2.1, sub_self]

end Final

public theorem polynomial_vanishing_nonvanishing_theorem : polynomial_vanishing_nonvanishing := by
  intro 𝒞 g e d a a' K a₀ α L L' _ _ _ _ _ t y D nonvanishing_product_condition_index_type S ζ cone_satisfaction_2 hD h_last_hyp_3 hd h_sum_in_span hx pos_log_bound
  have h₁ : ζ (den true) ≠ 0 := hd.1.ne'
  have h₂ : ζ (den false) ≠ 0 := h_sum_in_span.1.ne'
  have h₃ : ζ inject_unit ≠ 0 := hx.1.ne'
  have h_eval_lift_zero : ∀ E, eval_zeta_ring_hom ζ E = 0 → eval ζ (lift_element_gaussian_theta_transformations E) = 0 := fun E hE => by
    obtain ⟨u, -, he⟩ := eval_leading_coeff_factorization ζ h₁ h₂ h₃ E
    have : ((eval ζ (lift_element_gaussian_theta_transformations E) : ℤ) : ℚ) = 0 := by rw [he]; exact mul_eq_zero_of_right _ hE
    exact_mod_cast this
  have h_eval_nonzero_3 : ∀ E, eval_zeta_ring_hom ζ E ≠ 0 → eval ζ (lift_element_gaussian_theta_transformations E) ≠ 0 := fun E hE h0 => by
    obtain ⟨u, hu, he⟩ := eval_leading_coeff_factorization ζ h₁ h₂ h₃ E
    rw [h0, Int.cast_zero] at he
    exact mul_ne_zero hu hE he.symm
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with ⟨c, i⟩ | i | i
    · cases c
      · exact h_eval_lift_zero _ (vanishing_under_zeta_of_indexed_poly ζ false nonvanishing_product_condition_index_type g h_last_hyp_3 h_sum_in_span cone_satisfaction_2.2.2.1 i)
      · exact h_eval_lift_zero _ (vanishing_under_zeta_of_indexed_poly ζ true D g hD hd cone_satisfaction_2.2.2.1 i)
    · exact h_eval_lift_zero _ (vanishing_under_zeta_of_dual_indexed_poly ζ D nonvanishing_product_condition_index_type g hD hd h_sum_in_span hx i)
    · obtain ⟨hB, -, hX, -, hA, h_bezout, -, -⟩ := pos_log_bound
      fin_cases i
      · have hnum : eval_zeta_ring_hom ζ (element_positive_exponent g e a a') = (ζ (den true) : ℚ) ^ a' *
            D.norm_derivative_power g a * Algebra.norm ℚ (algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s)) ^
              (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat := by
          simp only [element_positive_exponent, map_mul, map_pow, eval_zeta_on_generator, eval_zeta_on_den,
            zeta_image_of_constructed_poly_equals_target ζ true D g a hD hd, norm_of_zeta_image_equals_norm_of_ratio ζ D nonvanishing_product_condition_index_type g hD hd hx]
        have hden : eval_zeta_ring_hom ζ (element_negative_exponent g e a a') = (ζ (den false) : ℚ) ^ a' *
            nonvanishing_product_condition_index_type.norm_derivative_power g a * Algebra.norm ℚ (algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s)) ^
              (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat := by
          simp only [element_negative_exponent, map_mul, map_pow, eval_zeta_on_generator, eval_zeta_on_den,
            zeta_image_of_constructed_poly_equals_target ζ false nonvanishing_product_condition_index_type g a h_last_hyp_3 h_sum_in_span, norm_of_zeta_image_equals_norm_of_ratio ζ D nonvanishing_product_condition_index_type g hD hd hx]
        have h_denom_witness : eval_zeta_ring_hom ζ (element_negative_exponent g e a a') ≠ 0 := by
          rw [hden]
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h₂)) ?_)
            (pow_ne_zero _ ?_)
          · rw [table_data.norm_derivative_power]
            exact pow_ne_zero _ (by
              rw [Ne, Algebra.norm_eq_zero_iff]
              exact mul_ne_zero ((map_ne_zero _).mpr (minimal_polynomial_derivative_nonzero _))
                h_last_hyp_3.2.2.2.1)
          · rw [Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
            exact div_ne_zero h_last_hyp_3.2.2.1 hD.2.2.1
        have h_ratio_in_oval : (ζ (inject_fin_six 0) : ℚ) / ζ (inject_fin_six 1) =
            eval_zeta_ring_hom ζ (element_positive_exponent g e a a') / eval_zeta_ring_hom ζ (element_negative_exponent g e a a') := by
          rw [hX, hnum, hden, ratio_quantity]
        have hB' : (ζ (inject_fin_six 1) : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
        rw [div_eq_div_iff hB' h_denom_witness] at h_ratio_in_oval
        have key : ∀ A B k x z : ℚ, A * x = z * B → A * (k * x) - B * (k * z) = 0 :=
          fun A B k x z h => by linear_combination k * h
        have : ((eval ζ (relation_family g e a a' 0) : ℤ) : ℚ) = 0 := by
          simp only [relation_family, map_sub, map_mul, eval_X, Int.cast_sub, Int.cast_mul]
          rw [eval_product_leading_powers ζ h₁ h₂ h₃, eval_product_leading_powers ζ h₁ h₂ h₃,
            max_comm (max_degree_under_predicate (matches_bool_inl true) (element_positive_exponent g e a a')),
            max_comm (max_degree_under_predicate (matches_bool_inl false) (element_positive_exponent g e a a')),
            max_comm (max_degree_under_predicate is_fin_dprime_subcase (element_positive_exponent g e a a'))]
          exact key _ _ _ _ _ h_ratio_in_oval
        exact_mod_cast this
      · change eval ζ (relation_family g e a a' 1) = 0
        simp only [relation_family, map_sub, map_mul, eval_X, hA, sub_self]
      · change eval ζ (relation_family g e a a' 2) = 0
        simp only [relation_family, map_sub, map_add, map_mul, eval_X, map_one, h_bezout, sub_self]
  · have hT := nonvanishing_triple_under_zeta ζ true D g hD hd
    have hF := nonvanishing_triple_under_zeta ζ false nonvanishing_product_condition_index_type g h_last_hyp_3 h_sum_in_span
    have h_analytic_at : eval_zeta_ring_hom ζ (discriminant_of_polynomial (monic_polynomial_degree_dprime true) (Module.finrank ℚ L')
        (evaluation_pair true (Sum.inl a₀))) ≠ 0 := by
      rw [norm_equals_zeta_eval_of_monic_poly ζ true D.l_prime hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        eval_at_minpoly_root_on_direct_sum ζ true D hd]
      exact (map_ne_zero _).mpr (mul_ne_zero hD.2.2.1 cone_satisfaction_2.2.2.2.2.1)
    have hΔ : eval_zeta_ring_hom ζ (discriminant_of_polynomial (monic_polynomial_degree_dprime true) (Module.finrank ℚ L')
        (aeval (evaluation_pair true) (𝒞.Δ α))) ≠ 0 := by
      rw [norm_equals_zeta_eval_of_monic_poly ζ true D.l_prime hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        zeta_aeval_mv_poly]
      simp only [eval_at_minpoly_root_on_direct_sum ζ true D hd]
      rw [cocycle_formula_with_weight]
      obtain ⟨m, hm⟩ := 𝒞.weighted_homogeneous α
      rw [aeval_weighted_homogeneous_scaling_valuation_normalization_zeta _ _ _ _ hm]
      exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hD.2.2.1)) cone_satisfaction_2.2.2.2.1
    have hR : eval_zeta_ring_hom ζ gen_base_element ≠ 0 := by
      rw [norm_of_zeta_image_equals_norm_of_ratio ζ D nonvanishing_product_condition_index_type g hD hd hx, Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
      exact div_ne_zero h_last_hyp_3.2.2.1 hD.2.2.1
    simp only [discriminant_element, map_mul, Fintype.prod_bool, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (h_eval_nonzero_3 _ hT.1) (h_eval_nonzero_3 _ hT.2.1)) (h_eval_nonzero_3 _ hT.2.2))
        (mul_ne_zero (mul_ne_zero (h_eval_nonzero_3 _ hF.1) (h_eval_nonzero_3 _ hF.2.1)) (h_eval_nonzero_3 _ hF.2.2))))
      (h_eval_nonzero_3 _ h_analytic_at)) (h_eval_nonzero_3 _ hΔ)) (h_eval_nonzero_3 _ hR)

end bounded_height_framework.gaussian_theta_transformations
