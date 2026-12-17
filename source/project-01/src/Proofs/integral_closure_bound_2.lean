module

public import Proofs.integral_presentation_rename

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound

open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype bounded_height_framework_2.bounded_integral_presentation height_bounds_and_integral_closure integral_closure_bound_exists

public theorem integral_closure_bound_main_result : integral_closure_bound_exists := by
  intro G hG hT E s F Y κ _ x hτ hκ h_measurable_2 h_norm_bound_4 hF hx
  classical
  obtain ⟨⟨⟨-, h_intro_var_72, -, -, h_extra_param_2, theta_span_submodule_2, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, h_weighted_homog_sum⟩ := hT
  have hbv : (extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF).eval_basis = enumerate_variables E := extend_data_base_eq hτ h_measurable_2 h_norm_bound_4 hF
  have h_selector_def : (extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF).eval_prim = Y := extend_data_point_eq hτ h_measurable_2 h_norm_bound_4 hF
  have hdisc := extend_data_denom_eq hτ h_measurable_2 h_norm_bound_4 hF
  set Res := F.resultant F.derivative F.natDegree (F.natDegree - 1)
  have hms : (F.map (rename_to_fin E)).natDegree ≤ s := Polynomial.natDegree_map_le.trans h_norm_bound_4.1
  have hindep : AlgebraicIndependent ℚ (enumerate_variables E) := E.indep.comp _ (equivFin E.τ).symm.injective
  have h_result_ne_zero : Res ≠ 0 := fun h => (extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF).resultant_nonzero_resultant_integral_basis (by rw [hdisc, h]; exact map_zero _)
  have period_pair_lattice_2 : aeval (enumerate_variables E) (map (algebraMap ℤ ℚ) (rename_to_fin E Res)) = aeval E.y Res := by
    rw [aeval_map_algebraMap, aeval_rename_to_fin_compat]
  have hRK : aeval E.y Res ≠ 0 := by
    rw [← period_pair_lattice_2]
    intro h
    apply h_result_ne_zero
    have h0 : map (algebraMap ℤ ℚ) (rename_to_fin E Res) = 0 := hindep (by rw [h, map_zero])
    have h1 : rename_to_fin E Res = 0 :=
      MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
    rw [← rename_fin_roundtrip Res, h1, map_zero]
  have hg : (s + 1) ≤ G s := hG.B_lt_C s
  have fin : ∀ {k y : ℕ}, k ≤ 39 → y ≤ G^[k] (s + 1) → y ≤ G^[40] s := fun hk hy =>
    hy.trans ((hG.lift_iterate_monotone hk hg).trans (le_of_eq (Function.iterate_succ_apply G 39 s).symm))
  have unit_witt_vector : 1 ≤ G^[1] (s + 1) := (show 1 ≤ (s + 1) by omega).trans (hG.iterate_G_ge_b 1 (s + 1))
  have h2g : 2 * (s + 1) + 1 ≤ G^[2] (s + 1) := by
    have a1 : (s + 1) + (s + 1) ≤ G^[1] (s + 1) := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 0) le_rfl le_rfl
    have a2 : (s + 1) + (s + 1) + 1 ≤ G^[2] (s + 1) := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 1) a1 unit_witt_vector
    omega
  have hg1 : G (2 * (s + 1) + 1) ≤ G^[3] (s + 1) := hG.iterate_bound_apply_g h2g
  have hg2 : G (G (G (2 * (s + 1) + 1))) ≤ G^[5] (s + 1) := hG.iterate_bound_apply_g (hG.iterate_bound_apply_g hg1)
  have h_s_plus_one_le : (s + 1) ≤ G (2 * (s + 1) + 1) := (show (s + 1) ≤ 2 * (s + 1) + 1 by omega).trans (hG.B_lt_C _).le
  have z_sub_x_ne_zero : 8 * (s + 1) ^ 2 ≤ G^[3] (s + 1) := by
    have hsq : (s + 1) ^ 2 ≤ G^[2] (s + 1) := by rw [sq]; exact hG.up (hG.valuation_mul_mono (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.valuation_mul_mono (le_trans (by norm_num) (hG.thousand_le_double_iterate (s + 1)) : 8 ≤ G^[2] (s + 1)) hsq
  have h_gauge_approx_2 : E.smooth_nonvanishing_theta_structure (s + 1) (enumerate_variables E) :=
    ⟨hτ.trans (Nat.le_succ s), by rw [Fintype.card_fin]; exact hτ.trans (Nat.le_succ s),
      fun k => height_monotone_height_bounds_and_integral_closure (show 1 ≤ s + 1 by omega) (bounded_dependence_degree_one_base_case E.y _)⟩
  have hxi : ∀ l, IsIntegral (adjoin_range_bounded_integral_presentation (enumerate_variables E)) (x l) := fun l => by
    have h := (extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF).integral_over_ambient_implies_subfield (hx l).2.1
    rwa [hbv] at h
  obtain ⟨height_bound_implications, tau_le_W, hN1, coeff_bound_2, implies_sum_bounds⟩ := integral_element_height_bound_bounded_integral_presentation hG hInt h_extra_param_2 E (s + 1) (card E.τ) (enumerate_variables E) h_gauge_approx_2 x
    (hκ.trans (Nat.le_succ s)) (fun l => height_monotone_height_bounds_and_integral_closure (Nat.le_succ s) (hx l).2.2)
    (fun l => integral_over_adjoin_range _ (hxi l))
  have hypothesis_name : ∀ l, ∃ c : Fin (F.map (rename_to_fin E)).natDegree → MvPolynomial (Fin (card E.τ)) ℚ,
      aeval E.y Res * x l = ∑ j, aeval (enumerate_variables E) (c j) * Y ^ (j : ℕ) := fun l => by
    obtain ⟨c, hc⟩ := integral_element_representation_variable_rename_integral_element (extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF) ⟨x l, (hx l).1⟩
      ((extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF).integral_over_ambient_implies_subfield (hx l).2.1)
    rw [hbv, h_selector_def, hdisc] at hc
    exact ⟨c, by rw [← period_pair_lattice_2]; exact hc⟩
  choose c hc using hypothesis_name
  have h_im_symm : bounded_dependence_with_constant (2 * s + 1) E.y Y := root_height_from_monic_poly E.y F h_measurable_2 h_norm_bound_4 ((hF F).mpr dvd_rfl)
  have bounded_dependence_2 : ∀ j : Fin (F.map (rename_to_fin E)).natDegree, bounded_dependence_with_constant (G (2 * s + 1)) E.y (Y ^ (j : ℕ)) := fun j => by
    have hq : bounded_rational_expression (2 * s + 1) (fun _ : Unit => Y) (Y ^ (j : ℕ)) := by
      refine ⟨X () ^ (j : ℕ), 1, monotone_in_degree_ball_containment_algebraic_dependence (by have := j.2; omega) (pow_ball_containment_algebraic_dependence (coeff_bound_variable_coefficient_bound_shift ()) _), ?_,
        by simp, by simp⟩
      rw [← C_1]; exact height_C_polynomial_l1_norm_height 1 Nat.one_le_two_pow
    exact (h_intro_var_72 E (2 * s + 1) Unit).1 (fun _ => Y) _ (fun _ => h_im_symm) hq
  have h_iterate_bound_19 : s + 1 ≤ G (2 * s + 1) := (show s + 1 ≤ 2 * s + 1 by omega).trans (hG.B_lt_C _).le
  have hg1 : G (2 * s + 1) ≤ G^[3] (s + 1) := hG.iterate_bound_apply_g (by omega)
  have hθ : E.smooth_nonvanishing_theta_structure (G (2 * s + 1)) (fun j : Fin (F.map (rename_to_fin E)).natDegree => Y ^ (j : ℕ)) :=
    ⟨by omega, by rw [Fintype.card_fin]; omega, bounded_dependence_2⟩
  have hy : E.smooth_nonvanishing_theta_structure (G (2 * s + 1)) E.y :=
    ⟨by omega, by omega, fun i => height_monotone_height_bounds_and_integral_closure (by omega) (bounded_dependence_degree_one_base_case E.y i)⟩
  have hgen : gen (enumerate_variables E) = gen E.y := by
    show IntermediateField.adjoin ℚ (Set.range (E.y ∘ (equivFin E.τ).symm)) = _
    rw [(equivFin E.τ).symm.surjective.range_comp]
  have hmem : ∀ l, x l ∈ Submodule.span (gen E.y) (Set.range fun j : Fin (F.map (rename_to_fin E)).natDegree => Y ^ (j : ℕ)) := fun l => by
    have hx' : x l = ∑ j, (aeval E.y Res)⁻¹ * aeval (enumerate_variables E) (c l j) * Y ^ (j : ℕ) := by
      have h0 : x l = (aeval E.y Res)⁻¹ * (aeval E.y Res * x l) := by
        rw [← mul_assoc, inv_mul_cancel₀ hRK, one_mul]
      rw [h0, hc l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have opaque_X_property_from_group_data : (aeval E.y Res)⁻¹ * aeval (enumerate_variables E) (c l j) ∈ gen E.y := by
      rw [← hgen, ← period_pair_lattice_2]
      exact mul_mem (inv_mem (aeval_in_gen_bounded_integral_presentation _ _)) (aeval_in_gen_bounded_integral_presentation _ _)
    exact Submodule.smul_mem _ (⟨_, opaque_X_property_from_group_data⟩ : gen E.y) (Submodule.subset_span ⟨j, rfl⟩)
  have co_intertwining := fun l => exists_represents_zero_val hG theta_span_submodule_2 h_extra_param_2 E (G (2 * s + 1)) _ Y (x l) hθ hy
    (height_monotone_height_bounds_and_integral_closure (by omega) (hx l).2.2) (hmem l)
  choose a p q hxa hpq using co_intertwining
  have hden : ∀ l j, ∃ primrec_composition_preserves_relation : ℕ, primrec_composition_preserves_relation ≠ 0 ∧ ∃ mv_poly_zero_coeff : MvPolynomial (Fin (card E.τ)) ℤ,
      map (algebraMap ℤ ℚ) mv_poly_zero_coeff = (primrec_composition_preserves_relation : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => clear_denominators_mv_polynomial_height_bounds_and_integral_closure _
  choose primrec_composition_preserves_relation hnc mv_poly_zero_coeff hcz using hden
  have h_aeval_expand : ∀ l j, aeval (enumerate_variables E) (mv_poly_zero_coeff l j) = primrec_composition_preserves_relation l j * aeval (enumerate_variables E) (c l j) := fun l j => by
    rw [← aeval_map_algebraMap ℚ, hcz, map_mul, map_natCast]
  have huniq : ∀ l j, aeval E.y Res * a l j = aeval (enumerate_variables E) (c l j) := by
    intro l
    have h := linear_independence_powers_root (enumerate_variables E) (F.map (rename_to_fin E)) (h_measurable_2.map _) Y (eval2_divisibility_transfer hF)
      (fun j => aeval E.y Res * a l j - aeval (enumerate_variables E) (c l j))
      (fun j => C ((primrec_composition_preserves_relation l j : ℕ) : ℤ) * (rename_to_fin E Res * rename_to_fin E (p l j)) - rename_to_fin E (q l j) * mv_poly_zero_coeff l j)
      (fun j => C ((primrec_composition_preserves_relation l j : ℕ) : ℤ) * rename_to_fin E (q l j))
      (fun j => by
        rw [map_mul, aeval_C, aeval_rename_to_fin_compat]
        exact mul_ne_zero (by simpa using hnc l j) (hpq l j).2.2.2.1)
      (fun j => by
        have e1 : aeval (enumerate_variables E) (C ((primrec_composition_preserves_relation l j : ℕ) : ℤ) * rename_to_fin E (q l j)) = (primrec_composition_preserves_relation l j : E.K) * aeval E.y (q l j) := by
          rw [map_mul, aeval_C, aeval_rename_to_fin_compat]; simp
        have e2 : aeval (enumerate_variables E) (C ((primrec_composition_preserves_relation l j : ℕ) : ℤ) * (rename_to_fin E Res * rename_to_fin E (p l j)) - rename_to_fin E (q l j) * mv_poly_zero_coeff l j) =
            (primrec_composition_preserves_relation l j : E.K) * (aeval E.y Res * aeval E.y (p l j)) -
              aeval E.y (q l j) * ((primrec_composition_preserves_relation l j : E.K) * aeval (enumerate_variables E) (c l j)) := by
          rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_rename_to_fin_compat, aeval_rename_to_fin_compat, aeval_rename_to_fin_compat, h_aeval_expand]
          simp
        rw [e1, e2, ← (hpq l j).2.2.2.2]
        ring)
      (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hc l, show ∑ j, aeval E.y Res * a l j * Y ^ (j : ℕ) = aeval E.y Res * ∑ j, a l j * Y ^ (j : ℕ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, ← hxa l, sub_self])
    exact fun j => sub_eq_zero.mp (h j)
  have hrel : ∀ l j, map (algebraMap ℤ ℚ) (rename_to_fin E (q l j)) * c l j =
      map (algebraMap ℤ ℚ) (rename_to_fin E Res * rename_to_fin E (p l j)) := fun l j => hindep (by
    simp only [map_mul, aeval_map_algebraMap, aeval_rename_to_fin_compat, ← huniq l j, ← (hpq l j).2.2.2.2]
    ring)
  have height_one_integral_cond : ∀ l j, ∃ witness_nat : ℕ, 0 < witness_nat ∧ witness_nat ≤ 2 ^ G (G (G (2 * s + 1))) ∧
      ∃ d : MvPolynomial (Fin (card E.τ)) ℤ, map (algebraMap ℤ ℚ) d = (witness_nat : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => by
      have h_res_eq_zero : rename_to_fin E (q l j) ≠ 0 := fun h => (hpq l j).2.2.2.1 (by rw [← aeval_rename_to_fin_compat, h, map_zero])
      obtain ⟨m0, hm0⟩ := exists_coeff_ne_zero h_res_eq_zero
      obtain ⟨witness_nat, h_witness_44, h_clear_denom_2, d, hd⟩ := exists_bounded_denominator _ _ (c l j) (hrel l j) hm0
      refine ⟨witness_nat, h_witness_44, h_clear_denom_2.trans ?_, d, hd⟩
      exact (Finset.single_le_sum (fun a _ => Nat.zero_le _) (mem_support_iff.mpr hm0)).trans
        (height_rename_height_degree_bounds_2 _ (hpq l j).2.2.1).2
  choose is_constructible_curve h_n_ne_zero h_key_bundle d hd using height_one_integral_cond
  set N2 : ℕ := ∏ t : κ × Fin (F.map (rename_to_fin E)).natDegree, is_constructible_curve t.1 t.2 with hN2
  have h_n2_pos_2 : 0 < N2 := Finset.prod_pos fun t _ => h_n_ne_zero t.1 t.2
  set sign_order_encard_bounds : κ → Fin (F.map (rename_to_fin E)).natDegree → ℕ := fun l j => ∏ t ∈ Finset.univ.erase (l, j), is_constructible_curve t.1 t.2
  have h_factorization_12 : ∀ l j, N2 = is_constructible_curve l j * sign_order_encard_bounds l j := fun l j =>
    (Finset.mul_prod_erase _ (fun t : κ × Fin (F.map (rename_to_fin E)).natDegree => is_constructible_curve t.1 t.2) (Finset.mem_univ (l, j))).symm
  set D : κ → Fin (F.map (rename_to_fin E)).natDegree → MvPolynomial (Fin (card E.τ)) ℤ := fun l j => C ((height_bound_implications * sign_order_encard_bounds l j : ℕ) : ℤ) * d l j with hD
  have h_log_le_linear : ∀ l j, aeval (enumerate_variables E) (d l j) = is_constructible_curve l j * aeval (enumerate_variables E) (c l j) := fun l j =>
    aeval_scale_natural _ (hd l j)
  have prod_ne_zero_3 : ∀ l j, aeval E.y (rename_from_fin E (D l j)) = ((height_bound_implications * N2 : ℕ) : E.K) * aeval (enumerate_variables E) (c l j) := fun l j => by
    have e1 : aeval (enumerate_variables E) (D l j) = ((height_bound_implications * sign_order_encard_bounds l j : ℕ) : E.K) * aeval (enumerate_variables E) (d l j) := by
      simp only [hD]
      rw [map_mul, aeval_C]
      simp
    rw [aeval_rename_from_fin_compat, e1, h_log_le_linear, h_factorization_12 l j]
    push_cast
    ring
  have n_ge_one : height_bound_implications ≤ G^[9] (s + 1) := coeff_bound_2
  have h_key_hypotheses_bound : ∀ l j, is_constructible_curve l j ≤ G^[6] (s + 1) := fun l j =>
    (h_key_bundle l j).trans (hG.two_pow_le_V_pow (hG.iterate_bound_apply_g (hG.iterate_bound_apply_g hg1)))
  have n_d1_card_le_g2 : card (κ × Fin (F.map (rename_to_fin E)).natDegree) ≤ G^[6] (s + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.valuation_mul_mono (i := 0) (show card κ ≤ s + 1 by omega) (show (F.map (rename_to_fin E)).natDegree ≤ s + 1 by omega))
      (by norm_num)
  have h_iterate_pos : 0 < G^[6] (s + 1) := lt_of_lt_of_le (Nat.succ_pos s) (hG.iterate_G_ge_b 6 _)
  have h_iterate_bound_18 : N2 ≤ G^[7] (s + 1) := by
    have h1 : N2 ≤ G^[6] (s + 1) ^ card (κ × Fin (F.map (rename_to_fin E)).natDegree) := by
      rw [hN2]
      have := Finset.prod_le_pow_card Finset.univ (fun t : κ × Fin (F.map (rename_to_fin E)).natDegree => is_constructible_curve t.1 t.2) (G^[6] (s + 1))
        fun t _ => h_key_hypotheses_bound t.1 t.2
      simpa using this
    exact h1.trans ((Nat.pow_le_pow_right h_iterate_pos n_d1_card_le_g2).trans (hG.two_pow_q_le_C le_rfl le_rfl))
  have hN : height_bound_implications * N2 ≤ G^[10] (s + 1) := hG.valuation_mul_mono n_ge_one (hG.up h_iterate_bound_18 (by norm_num))
  have h_exp_bound_11 : height_bound_implications * N2 ≤ 2 ^ G^[10] (s + 1) := hN.trans Nat.lt_two_pow_self.le
  have bounded_height_structure : bounded_height_number_field_conditions (8 * (s + 1) ^ 2) Res := by
    have h := (extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF).resultant_height_bound_resultant_integral_basis
    rw [hdisc] at h
    have h2 := height_rename_height_degree_bounds_2 (equivFin E.τ).symm h
    rwa [show rename (equivFin E.τ).symm (rename_to_fin E Res) = Res from rename_fin_roundtrip Res] at h2
  have h_param_power_bound : ∀ l j, bounded_height_number_field_conditions (G^[14] (s + 1)) (rename_from_fin E (D l j)) := fun l j => by
    have h_not_in_ball : bounded_height_number_field_conditions (G^[5] (s + 1)) (p l j) := monotone_in_degree_ball_containment_algebraic_dependence (hG.iterate_bound_apply_g (hG.iterate_bound_apply_g hg1)) (hpq l j).2.1
    have h_choose_property : bounded_height_number_field_conditions (G^[5] (s + 1)) (q l j) := monotone_in_degree_ball_containment_algebraic_dependence (hG.iterate_bound_apply_g (hG.iterate_bound_apply_g hg1)) (hpq l j).2.2.1
    have term_qcovee : bounded_height_number_field_conditions (G^[12] (s + 1)) (C ((height_bound_implications * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      have h1 : bounded_height_number_field_conditions (G^[10] (s + 1)) (C ((height_bound_implications * N2 : ℕ) : ℤ) : MvPolynomial E.τ ℤ) :=
        height_C_polynomial_l1_norm_height _ (by rw [Int.natAbs_natCast]; exact h_exp_bound_11)
      have h2 := coeff_bound_mul_coefficient_bound_shift h1 (coeff_bound_mul_coefficient_bound_shift bounded_height_structure h_not_in_ball)
      refine monotone_in_degree_ball_containment_algebraic_dependence ?_ h2
      have e1 : 8 * (s + 1) ^ 2 + G^[5] (s + 1) ≤ G^[11] (s + 1) :=
        hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up z_sub_x_ne_zero (by norm_num)) (hG.up le_rfl (by norm_num))
      exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up le_rfl (by norm_num)) e1
    have ratio_le_sum_cross : aeval E.y (q l j) * aeval E.y (rename_from_fin E (D l j)) =
        aeval E.y (C ((height_bound_implications * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      rw [prod_ne_zero_3, map_mul, map_mul, aeval_C, ← huniq l j, ← (hpq l j).2.2.2.2]
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      ring
    have hquot : bounded_rational_expression (G^[12] (s + 1)) E.y (aeval E.y (rename_from_fin E (D l j))) :=
      ⟨_, _, term_qcovee, monotone_in_degree_ball_containment_algebraic_dependence (hG.up le_rfl (by norm_num)) h_choose_property, (hpq l j).2.2.2.1, ratio_le_sum_cross⟩
    have log_height_upper_bound_height_bounds_and_monotonicity := (h_intro_var_72 E (G^[12] (s + 1)) E.τ).1 E.y _
      (fun i => height_monotone_height_bounds_and_integral_closure ((show 1 ≤ s + 1 by omega).trans (hG.iterate_G_ge_b 12 _)) (bounded_dependence_degree_one_base_case E.y i)) hquot
    have hb := h_weighted_homog_sum E (G (G^[12] (s + 1))) (rename_from_fin E (D l j))
      (hτ.trans ((Nat.le_succ s).trans ((hG.iterate_G_ge_b 12 _).trans (hG.B_lt_C _).le))) log_height_upper_bound_height_bounds_and_monotonicity
    rwa [← Function.iterate_succ_apply' G 12, ← Function.iterate_succ_apply' G 13] at hb
  refine ⟨height_bound_implications * N2, fun l => ∑ j, Polynomial.C (rename_from_fin E (D l j)) * Polynomial.X ^ (j : ℕ),
    fun l => ((tau_le_W l).scaleRoots (C (N2 : ℤ))).map (rename_from_fin E), Nat.mul_pos hN1 h_n2_pos_2, fin (k := 10) (by norm_num) hN,
    h_result_ne_zero, fun l => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact poly_mv_height_mono (fin (k := 14) (by norm_num) le_rfl) (height_sum_polynomial _ (h_param_power_bound l)
      (hms.trans ((Nat.le_succ s).trans (hG.iterate_G_ge_b 14 _))))
  · have hn : ∀ k ≤ (tau_le_W l).natDegree, N2 ^ k ≤ 2 ^ G^[10] (s + 1) := fun k hk =>
      ((Nat.pow_le_pow_right h_n2_pos_2 (hk.trans (implies_sum_bounds l).2.1.1)).trans
        ((Nat.pow_le_pow_left (h_iterate_bound_18.trans (hG.up le_rfl (by norm_num))) _).trans
          (hG.two_pow_q_le_C le_rfl le_rfl))).trans Nat.lt_two_pow_self.le
    have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient := height_scale_roots_bound (tau_le_W l) N2 (implies_sum_bounds l).2.1 hn
    have hle : G^[9] (s + 1) + G^[10] (s + 1) ≤ G^[40] s :=
      fin (k := 11) (by norm_num) (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up le_rfl (by norm_num)) le_rfl)
    exact poly_mv_height_mono hle (degree_bound_preserved_under_rename_polynomial _ aeval_homogeneous_scalar_mul_polynomial_kernel_quotient)
  · exact ((Polynomial.monic_scaleRoots_iff _).mpr (implies_sum_bounds l).1).map _
  · simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, prod_ne_zero_3]
    rw [mul_assoc, hc l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [eval2_rename_from_fin_compat]
    have h := Polynomial.scaleRoots_eval₂_eq_zero (aeval (enumerate_variables E)).toRingHom (s := C (N2 : ℤ)) (implies_sum_bounds l).2.2
    have e : ((height_bound_implications * N2 : ℕ) : E.K) * x l = (aeval (enumerate_variables E)).toRingHom (C (N2 : ℤ)) * ((height_bound_implications : E.K) * x l) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show (algebraMap ℤ E.K) (N2 : ℤ) = (N2 : E.K) by simp]
      push_cast
      ring
    rw [e]
    exact h

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound
