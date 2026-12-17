module

public import Proofs.dehomogenization_weighted_sub
public import Proofs.transcendence_cone_existence

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction

open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype bounded_integral_presentation.height_bounds_and_integral_closure lambda_data

public theorem cone_target_map : lambda_data := by
  intro hW G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u Z hw hcard hX cone
  classical
  obtain ⟨⟨⟨h_extra_40, h_intro_var_72, -, -, h_extra_param_2, theta_span_submodule_2, -, -, -, -, -, -⟩, -⟩, -, -, -, -, -⟩ := id hT
  obtain ⟨c0, hc0⟩ := hW E.K L s ρ n ι α β w θ u Z hX cone
  let E' : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i))
    (transcendence_cone_existence.transcendental_algebraic_independence_main_result E L Z hX).1
  set lt : Option ι → L := transcendence_cone_existence.cone_target_map Z w with hlt
  set d := cone.F.natDegree with hd
  have hs : 2 ≤ s := by have := cone.size.1; have := cone.ne_zero.1; have := cone.ne_zero.2.1; omega
  have hds : d ≤ s := cone.size.2.1.1
  have hns : n ≤ s := by have := cone.size.1; omega
  have h_q_6 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have house_pow_le_pow_instance : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_poly_ineq_2 : (s + 2) ^ 3 = s * (s * s) + 6 * (s * s) + 12 * s + 8 := by ring
  have h0 : bounded_dependence_with_constant s E'.y 0 := by
    refine ⟨X none, fun h => ?_, monotone_in_degree_ball_containment_algebraic_dependence (by omega) (coeff_bound_variable_coefficient_bound_shift none), by simp⟩
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    simp at h1
  have hy1 : ∀ i, bounded_dependence_with_constant (G s) E'.y (E'.y i) := (h_extra_40 E' s 0 0 h0 h0).2.2.2.2.1
  have tuple_product_eq : ∀ o, bounded_dependence_with_constant (G s) E'.y (lt o) := by
    rintro (_ | l)
    · exact hy1 none
    · exact height_monotone_height_bounds_and_integral_closure (hG.B_lt_C s).le (approx_lift_to_algebra Z (hw.2.2 l))
  have group_convolution_form : ∀ j, bounded_dependence_with_constant (G (G s)) E'.y (cone_generator_sequence cone j) := by
    intro j
    have gram_schmidt_norm_bound : ∀ q, bounded_height_number_field_conditions (ρ + 3) (weighted_product_term ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q => by
      simp only [weighted_product_term]
      exact monotone_in_degree_ball_containment_algebraic_dependence (by omega)
        (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift _) (coeff_bound_variable_coefficient_bound_shift _)) (pow_ball_containment_algebraic_dependence (coeff_bound_variable_coefficient_bound_shift _) ρ))
          (coeff_bound_variable_coefficient_bound_shift _))
    have log_height_bound_2 : ∀ q, bounded_height_number_field_conditions (s + (ρ + 3)) (C (cone.ℓ j q) * weighted_product_term ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q =>
      coeff_bound_mul_coefficient_bound_shift (height_C_polynomial_l1_norm_height _ (by have := cone.size.2.2.1 j q; have := @Nat.lt_two_pow_self s; omega)) (gram_schmidt_norm_bound q)
    have hsum := ((bounded_poly_closure_properties_holds (Option ι) (β × α × α) (s + (ρ + 3)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ _ fun q _ => log_height_bound_2 q).1
    refine (h_intro_var_72 E' (G s) (Option ι)).1 lt _ tuple_product_eq ⟨_, 1, monotone_in_degree_ball_containment_algebraic_dependence ?_ hsum, ?_, by simp, ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      have hc3 : Fintype.card β * (Fintype.card α * Fintype.card α) ≤ s * (s * s) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      nlinarith [hc3, house_pow_le_pow_instance, h_poly_ineq_2, h_q_6]
    · simpa using height_C_polynomial_l1_norm_height (σ := Option ι) (g := G s) 1 (by simp [Nat.one_le_two_pow])
    · simp [cone_generator_sequence, transcendence_cone_existence.triple_from_pair, weighted_product_term, hlt]
  have hden : aeval lt (rename some cone.den) = algebraMap E.K L (aeval w cone.den) := by
    rw [aeval_rename, show lt ∘ some = algebraMap E.K L ∘ w from rfl, aeval_algebraMap_apply]
  have house_pow_le_pow_house : ∀ i ≤ s, bounded_dependence_with_constant (G (G s)) E'.y (cone.y ^ i) := by
    intro i hi
    have his : i * s ≤ G s := by
      have : i * s ≤ s * s := Nat.mul_le_mul_right s hi
      nlinarith [house_pow_le_pow_instance, h_poly_ineq_2, h_q_6]
    refine (h_intro_var_72 E' (G s) (Option ι)).1 lt _ tuple_product_eq ⟨cone.Y ^ i, (rename some cone.den) ^ i,
      monotone_in_degree_ball_containment_algebraic_dependence his (pow_ball_containment_algebraic_dependence cone.size.2.2.2.1 i), monotone_in_degree_ball_containment_algebraic_dependence his (pow_ball_containment_algebraic_dependence
        ((bounded_poly_closure_properties_holds ι (Option ι) s s cone.den cone.den).2.2.2.2.2.2.2.2.2.1 cone.size.2.2.2.2 some) i), ?_, ?_⟩
    · rw [map_pow, hden]
      exact pow_ne_zero _ ((map_ne_zero _).2 cone.ne_zero.2.2)
    · rw [map_pow, map_pow, hden, ← mul_pow, cone.integral_operator.1]
  set g2 := G (G s) with hg2
  have pfaffian_as_determinant_of_submatrix : s + 2 ≤ g2 := hG.iterate_G_sum_bound 2 s
  have hτ : Fintype.card E'.τ ≤ g2 := by
    change Fintype.card (Option E.τ) ≤ g2
    rw [Fintype.card_option]
    have := hw.1
    omega
  have hFc : E'.smooth_nonvanishing_theta_structure g2 (cone_generator_sequence cone) := ⟨hτ, by rw [Fintype.card_fin]; omega, group_convolution_form⟩
  have h_normalized_ratio : E'.smooth_nonvanishing_theta_structure g2 (fun i : Fin d => cone.y ^ (i : ℕ)) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun i => house_pow_le_pow_house i (by have := i.2; omega)⟩
  have bounded_dependence_4 : ∀ o, bounded_dependence_with_constant g2 E'.y (lt o) := fun o => height_monotone_height_bounds_and_integral_closure (hG.B_lt_C _).le (tuple_product_eq o)
  obtain ⟨F', h_measurable_fn, monic_poly_witness, h_cone_monic⟩ := cone_monic_polynomial_existence cone
  have hmem : ∀ o, lt o ∈ Submodule.span (gen (cone_generator_sequence cone)) (Set.range fun i : Fin d => cone.y ^ (i : ℕ)) :=
    fun o => adjoin_element_in_span_powers_order_integral_closure _ h_measurable_fn monic_poly_witness h_cone_monic (cone.integral_operator.2 o)
  choose a ha hx using fun o =>
    theta_span_submodule_2 E' g2 (Fin (n + 2)) (Fin d) (cone_generator_sequence cone) _ (lt o) hFc h_normalized_ratio (bounded_dependence_4 o) (hmem o)
  have hf_decomp : E'.smooth_nonvanishing_theta_structure (G g2) (cone_generator_sequence cone) := ⟨hFc.1.trans (hG.B_lt_C _).le, hFc.2.1.trans (hG.B_lt_C _).le,
    fun j => height_monotone_height_bounds_and_integral_closure (hG.B_lt_C _).le (hFc.2.2 j)⟩
  choose p q hp hq zero_character_bounded_denominator hpq using fun o j =>
    h_extra_param_2 E' (G g2) (Fin (n + 2)) (cone_generator_sequence cone) (a o j) hf_decomp (ha o j).2 (ha o j).1
  obtain ⟨D₀, d_prop, h_support_4, denominator_bound_3, h_eventually_4, fiber_product_construction⟩ := loc_finite_support (cone_generator_sequence cone) cone.y lt a p q hp hq zero_character_bounded_denominator hpq hx
  have hN : Fintype.card (Option ι) * d + 1 ≤ G^[4] s := by
    have h1 : Fintype.card (Option ι) * d + 1 ≤ G s := by
      rw [Fintype.card_option]
      have := hw.2.1
      have : (Fintype.card ι + 1) * d ≤ (s + 1) * s := Nat.mul_le_mul (by omega) hds
      nlinarith [house_pow_le_pow_instance, h_poly_ineq_2, h_q_6]
    exact h1.trans (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl)
  have h_g4_le_a : G (G g2) = G^[4] s := rfl
  have h_det_norm_lower_bound : (Fintype.card (Option ι) * d + 1) * G (G g2) + d ≤ G^[2000] s := by
    rw [h_g4_le_a]
    exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up (hG.valuation_mul_mono hN le_rfl) (by norm_num : 5 ≤ 6))
      (hds.trans (hG.iterate_G_ge_b 6 s))) (by norm_num)
  set m := D₀.totalDegree with hm
  have h_d_nonempty : homogeneousComponent m D₀ ≠ 0 := top_homogeneous_component_nonzero_algebraic_independence_bounding h_eventually_4
  have h_derivative_extension : (homogeneousComponent m D₀).IsHomogeneous m := homogeneousComponent_isHomogeneous m D₀
  have h_diff_det : (homogeneousComponent m D₀).totalDegree = m := h_derivative_extension.totalDegree h_d_nonempty
  set κ : Fin (n + 2) → E.K := fun j => transcendence_cone_existence.triple_from_pair cone.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
    with hκ
  have bilinear_form_add_left_pointwise_product_bilinear_shift : cone_generator_sequence cone = fun j => Z * algebraMap E.K L (κ j) := funext (cone_gen_coeff_formula cone)
  refine ⟨homogeneousComponent m D₀, fun o => weighted_homogeneous_decomp_weighted_dehomogenization_cone cone.wt (m + o.elim 1 fun _ => 0) (d_prop o),
    monotone_in_degree_ball_containment_algebraic_dependence h_det_norm_lower_bound (height_homogeneous_component h_support_4 m), fun o => ?_, h_d_nonempty, by rw [h_diff_det]; exact h_derivative_extension,
    fun o i => ?_, fun o => ?_⟩
  · have h1 := weighted_decomp_preserves_bound (wt := cone.wt) (j := m + o.elim 1 fun _ => 0) (denominator_bound_3 o)
    exact ⟨h1.1.trans h_det_norm_lower_bound, fun k => monotone_in_degree_ball_containment_algebraic_dependence h_det_norm_lower_bound (h1.2 k)⟩
  · rw [weighted_homogeneous_coeff]
    split_ifs with hi
    · right
      exact ⟨_, by rw [h_diff_det, mul_comm i, Nat.sub_add_cancel hi], homogeneousComponent_isHomogeneous _ _⟩
    · left; rfl
  · have is_homogeneous_5 : lt o = Z ^ (o.elim 1 fun _ => 0) * algebraMap E.K L (o.elim 1 w) := by
      cases o <;> simp [hlt, transcendence_cone_existence.cone_target_map]
    have h1 := fiber_product_construction o
    rw [bilinear_form_add_left_pointwise_product_bilinear_shift, hc0, is_homogeneous_5] at h1
    have h2 := transcendental_weighted_decomp_split hX κ c0 (o.elim 1 w) cone.wt (o.elim 1 fun _ => 0) m D₀ (d_prop o) h1
    rw [ring_hom_from_pq, bilinear_form_add_left_pointwise_product_bilinear_shift, hc0, is_homogeneous_5]
    exact h2

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction
