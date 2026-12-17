import Proofs.transcendental_derivation_data
import Proofs.minpoly_derivative_membership
import Proofs.degree_drop_by_two
import Proofs.valuation_poly_approximation

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

private theorem transcendental_valuation_approximation_3 {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] [valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic Ω] {t : Ω}
    (ht : Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic t) (v : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (boolean_component_weight : 0 ≤ v.to_fin_conversion t) :
    ∃ T : Ω, v.1 T = exp (-1) ∧ ∀ P : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω, 0 ≤ P.to_fin_conversion t → 0 ≤ P.to_fin_conversion T := by
  classical
  set E : valuation_derivation_degree.V.valuation_finsupp_type algebraic_closure_Q_galois_stabilizer_arithmetic Ω := (2 * valuation_derivation_degree.V.genus algebraic_closure_Q_galois_stabilizer_arithmetic Ω + 1) • (valuation_derivation_degree.V.monomial_weight algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻ with h_etale_chart_2
  have h_e_eq_zero : ∀ P : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω, 0 ≤ P.to_fin_conversion t → E P = 0 := fun P hP => by
    have h1 : (valuation_derivation_degree.V.monomial_weight algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻ P = (valuation_derivation_degree.V.monomial_weight algebraic_closure_Q_galois_stabilizer_arithmetic t P)⁻ := rfl
    rw [h_etale_chart_2, Finsupp.smul_apply, h1, valuation_derivation_degree.V.valuation_of_element, negPart_eq_zero.2 hP, smul_zero]
  have hE : 2 * (valuation_derivation_degree.V.genus algebraic_closure_Q_galois_stabilizer_arithmetic Ω : ℤ) + 1 ≤ E.degree := by
    have h1 := valuation_derivation_degree.V.transcendental_negative_degree (k := algebraic_closure_Q_galois_stabilizer_arithmetic) ht
    have : FiniteDimensional algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ Ω := valuation_derivation_degree.V.transcendental_finite_dimensional_valuation_derivation_degree ht
    have h2 : 0 < finrank algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ Ω := finrank_pos
    rw [h_etale_chart_2, map_nsmul, h1, nsmul_eq_mul]
    push_cast
    nlinarith
  have h2 := multivariate_polynomial_homogeneous.valuation_trace_derivations.degree_drop_by_two hE v v
  have h3 := (valuation_derivation_degree.V.degree_change_by_polynomial E v).2
  have hnle : ¬ valuation_derivation_degree.V.bounded_element_submodule (E - valuation_derivation_degree.V.embed_pair_at_index v) ≤ valuation_derivation_degree.V.bounded_element_submodule (E - valuation_derivation_degree.V.embed_pair_at_index v - valuation_derivation_degree.V.embed_pair_at_index v) := fun h => by
    have := Submodule.finrank_mono h
    simp only [valuation_derivation_degree.V.bounded_dimension] at h2 h3
    omega
  obtain ⟨T, hT, hT'⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨T, ?_, fun P hP => ?_⟩
  · rw [valuation_derivation_degree.V.valuation_equals_exp_of_membership_split hT hT', Finsupp.sub_apply, h_e_eq_zero v boolean_component_weight, Finsupp.single_eq_same]
    rfl
  · have h_11 : T ∈ valuation_derivation_degree.V.bounded_element_submodule E :=
      valuation_derivation_degree.V.valuation_set_monotone_valuation_derivation_degree (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hT
    have := valuation_derivation_degree.V.mem_bounded_iff_valuation_bound.1 h_11 P
    rw [h_e_eq_zero P hP, WithZero.exp_zero] at this
    exact (valuation_derivation_degree.V.place_type_measure_minkowski_constructions.nonneg_int_valuation_when_val_le_one P T).2 this

theorem main_approximation_property_holds_house_gauss_norm_bounds : pi_transcendence_via_valuation := by
  intro K _ _ δ Λ M i Ω _ _ color_branch_selection y v b e hgen over_field e2_intertwining
  classical
  have : valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic Ω := ⟨⟨color_branch_selection.t, color_branch_selection.transcendental, color_branch_selection.finite⟩⟩
  have : FiniteDimensional algebraic_closure_Q_galois_stabilizer_arithmetic⟮color_branch_selection.t⟯ Ω := color_branch_selection.finite
  have ht : multivariate_polynomial_homogeneous.valuation_trace_derivations.transcendental_separable_char_p_frobenius_coefficients algebraic_closure_Q_galois_stabilizer_arithmetic color_branch_selection.t := ⟨color_branch_selection.transcendental, inferInstance⟩
  let w : valuation_derivation_degree.V.place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω := v
  set ψ : 𝓞 K →+* algebraic_closure_Q_galois_stabilizer_arithmetic := i.comp (algebraMap (𝓞 K) K) with hψ
  set ev : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X] →+* Ω := eval₂RingHom (aeval color_branch_selection.t).toRingHom y with homogeneous_form_eval_diophantine_approximation_main_2
  have h_deg : (aeval color_branch_selection.t).toRingHom.comp (mapRingHom ψ) =
      eval₂RingHom (((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i).comp (algebraMap (𝓞 K) K)) color_branch_selection.t := by
    refine RingHom.ext fun q => ?_
    simp [aeval_def, eval₂_map, hψ, RingHom.comp_assoc]
  have complex_sign_to_zmod2 : ∀ P, tensor_table_evaluate ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) color_branch_selection.t y P = ev (P.map (mapRingHom ψ)) := by
    intro P
    rw [homogeneous_form_eval_diophantine_approximation_main_2, coe_eval₂RingHom, eval₂_map, h_deg]
    rfl
  set epsilon_choice_satisfies_compatible : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X] := M.g.map (mapRingHom ψ) with hgk
  set matrix_block_diagonal_support : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X] := M.B.map (mapRingHom ψ) with hb_cast_k
  set h_theta_series : algebraic_closure_Q_galois_stabilizer_arithmetic[X] := M.Δ.map ψ with h_map
  set omega_def : Ω := aeval color_branch_selection.t h_theta_series with eventually_good
  have hgm : epsilon_choice_satisfies_compatible.Monic := M.monic.map _
  have hN : epsilon_choice_satisfies_compatible.natDegree = M.g.natDegree := M.monic.natDegree_map _
  have hg0 : ev epsilon_choice_satisfies_compatible = 0 := by rw [← complex_sign_to_zmod2]; exact hgen.1
  have h_ratfunc_eval_pair : ∀ q : algebraic_closure_Q_galois_stabilizer_arithmetic[X], ev (C q) = aeval color_branch_selection.t q := fun q => by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, coe_eval₂RingHom, eval₂_C]; rfl
  have tensor_eval_eq : tensor_table_evaluate ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) color_branch_selection.t y (.C M.Δ) = omega_def := by
    rw [complex_sign_to_zmod2, Polynomial.map_C, h_ratfunc_eval_pair]; rfl
  have h_bezout : omega_def = ev matrix_block_diagonal_support * ev (derivative epsilon_choice_satisfies_compatible) := by
    obtain ⟨Q, hQ⟩ := M.bezout_identity_for_norm_derivative
    have := congrArg (fun P => ev (P.map (mapRingHom ψ))) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul] at this
    rw [← hgk, hg0, zero_mul, ← derivative_map, ← hgk, ← hb_cast_k, h_ratfunc_eval_pair, sub_eq_zero] at this
    rw [this]
    rfl
  have h_psi_injective_2 : Function.Injective ψ := i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have h_map_ne_zero : h_theta_series ≠ 0 := (Polynomial.map_ne_zero_iff h_psi_injective_2).2 M.ne_zero
  have h_ne_zero_x : omega_def ≠ 0 := fun h => color_branch_selection.transcendental ⟨h_theta_series, h_map_ne_zero, h⟩
  have h_decomp_2 : IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {color_branch_selection.t}) y := by
    let ρ : algebraic_closure_Q_galois_stabilizer_arithmetic[X] →+* Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {color_branch_selection.t} :=
      (aeval (⟨color_branch_selection.t, Algebra.self_mem_adjoin_singleton algebraic_closure_Q_galois_stabilizer_arithmetic color_branch_selection.t⟩ :
          Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {color_branch_selection.t})).toRingHom
    refine ⟨epsilon_choice_satisfies_compatible.map ρ, hgm.map ρ, ?_⟩
    have hρ : (algebraMap (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {color_branch_selection.t}) Ω).comp ρ = (aeval color_branch_selection.t).toRingHom :=
      RingHom.ext fun q => by simp [ρ, aeval_subalgebra_coe]
    rw [eval₂_map, hρ]
    exact hg0
  have hy := (multivariate_polynomial_homogeneous.valuation_trace_derivations.integral_element_iff_polynomial_nonneg ht y).1 h_decomp_2
  have hvt : w.1 color_branch_selection.t ≤ 1 := by
    have h1 : w.1 (color_branch_selection.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) ≤ 1 := by
      rw [show w.1 _ = v.1 _ from rfl, over_field.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    simpa using w.1.map_add_le h1 (valuation_derivation_degree.V.valuation_unit_bound_valuation_derivation_degree w b)
  have hvy : w.1 y ≤ 1 := (valuation_derivation_degree.V.place_type_measure_minkowski_constructions.nonneg_int_valuation_when_val_le_one w y).1 (hy w ((valuation_derivation_degree.V.place_type_measure_minkowski_constructions.nonneg_int_valuation_when_val_le_one w _).2 hvt))
  obtain ⟨T, h_moller_condition, h_last_3⟩ := transcendental_valuation_approximation_3 color_branch_selection.transcendental w
      ((valuation_derivation_degree.V.place_type_measure_minkowski_constructions.nonneg_int_valuation_when_val_le_one w _).2 hvt)
  let L := algebraic_closure_Q_galois_stabilizer_arithmetic⟮color_branch_selection.t⟯
  let threshold_natural : algebraic_closure_Q_galois_stabilizer_arithmetic[X] →+* L := (aeval (AdjoinSimple.gen algebraic_closure_Q_galois_stabilizer_arithmetic color_branch_selection.t)).toRingHom
  have hcomp : (algebraMap L Ω).comp threshold_natural = (aeval color_branch_selection.t).toRingHom := RingHom.ext fun q => by
    simp [threshold_natural, ← aeval_algebraMap_apply]
  set gt : L[X] := epsilon_choice_satisfies_compatible.map threshold_natural with hgt
  have h_aeval_zero_2 : aeval y gt = 0 := by rw [aeval_def, hgt, eval₂_map, hcomp]; exact hg0
  have hyL : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have subfield_membership : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective algebraic_closure_Q_galois_stabilizer_arithmetic
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen.2.1
  have exists_orthogonal_nilpotent_element : minpoly L y = gt := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyL) (hgm.map threshold_natural)
      (minpoly.dvd L y h_aeval_zero_2) ?_).symm
    rw [hgm.natDegree_map, hN, ← hgen.2.2, ← IntermediateField.adjoin.finrank hyL, subfield_membership,
      IntermediateField.finrank_top']
    exact le_rfl
  have hgy : aeval y (derivative (minpoly L y)) = ev (derivative epsilon_choice_satisfies_compatible) := by
    rw [exists_orthogonal_nilpotent_element, hgt, derivative_map, aeval_def, eval₂_map, hcomp]
    rfl
  have hE := multivariate_polynomial_homogeneous.valuation_trace_derivations.derivative_minpoly_adjoin_membership ht hy hgen.2.1 T h_last_3
  rw [hgy] at hE
  have hrep : ∀ f ∈ Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {color_branch_selection.t, y}, ∃ F : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X], ev F = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Polynomial.C X, by rw [h_ratfunc_eval_pair, aeval_X]⟩
      · exact ⟨X, by rw [homogeneous_form_eval_diophantine_approximation_main_2, coe_eval₂RingHom, eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C (Polynomial.C r), by rw [h_ratfunc_eval_pair, aeval_C]⟩
    | add a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F + G, map_add _ _ _⟩
    | mul a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F * G, map_mul _ _ _⟩
  obtain ⟨ackermann_13, hF0⟩ := hrep _ hE
  have hP : omega_def * T = ev (matrix_block_diagonal_support * ackermann_13) := by rw [map_mul, hF0, h_bezout]; ring
  have eval_bound_one : ∀ F : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X], w.1 (ev F) ≤ 1 := fun F => by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (valuation_derivation_degree.V.valuation_polynomial_eval_bound_valuation_derivation_degree w hvt _) (pow_le_one' hvy _)
  have hmem : ∀ F : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X], ev F ∈ Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {color_branch_selection.t, y} := fun F => by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton algebraic_closure_Q_galois_stabilizer_arithmetic color_branch_selection.t)
    · exact Algebra.subset_adjoin (by simp)
  have add_order_eq_n : w.to_fin_conversion (color_branch_selection.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) = e := by
    rw [valuation_derivation_degree.V.valuation_component_from_exp_value (n := -(e : ℤ)) over_field.2, neg_neg]
  have h_bound_14 : w.to_fin_conversion T = 1 := by rw [valuation_derivation_degree.V.valuation_component_from_exp_value h_moller_condition, neg_neg]
  have valuation_subring_integral_2 : T ≠ 0 := fun h => by simp [h, valuation_derivation_degree.V.place_type_measure_minkowski_constructions.to_fin_conversion] at h_bound_14
  have iterate_sum_bound : h_theta_series.eval b = 0 := by
    by_contra corollary_Q
    set h_structure := multivariate_polynomial_homogeneous.valuation_trace_derivations.dual_derivation algebraic_closure_Q_galois_stabilizer_arithmetic w.u with hDz
    have abs_disc_ge_one : w.1 omega_def = 1 := by
      have h_frobenius_defect_eq := modByMonic_add_div h_theta_series (X - Polynomial.C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at h_frobenius_defect_eq
      have hsplit : omega_def = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (h_theta_series.eval b) +
          (color_branch_selection.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * aeval color_branch_selection.t (h_theta_series /ₘ (X - Polynomial.C b)) := by
        conv_lhs => rw [eventually_good, ← h_frobenius_defect_eq]
        simp
      have h1 : w.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (h_theta_series.eval b)) = 1 := w.2.2 _ corollary_Q
      rw [hsplit, Valuation.map_add_eq_of_lt_left, h1]
      rw [h1, map_mul, show w.1 _ = v.1 _ from rfl, over_field.2]
      refine (mul_le_of_le_one_right' (valuation_derivation_degree.V.valuation_polynomial_eval_bound_valuation_derivation_degree w hvt _)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h_diff_det : w.1 (h_structure color_branch_selection.t) < 1 := by
      have h0 : color_branch_selection.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b ≠ 0 := fun h => by
        have := over_field.2
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      have := multivariate_polynomial_homogeneous.valuation_trace_derivations.valuation_shift_bound_char_p_frobenius_coefficients w h0
      rw [map_sub, Derivation.map_algebraMap, sub_zero, add_order_eq_n] at this
      refine this.trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h_bound_16 : ∀ q : algebraic_closure_Q_galois_stabilizer_arithmetic[X], w.1 (h_structure (aeval color_branch_selection.t q)) < 1 := fun q => by
      rw [Derivation.map_aeval, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (valuation_derivation_degree.V.valuation_polynomial_eval_bound_valuation_derivation_degree w hvt _)).trans_lt h_diff_det
    have h_d_eq_eval : w.1 (h_structure y) < 1 := by
      have hd := multivariate_polynomial_homogeneous.valuation_trace_derivations.derivation_aeval_identity h_structure gt y
      rw [h_aeval_zero_2, map_zero, zero_sub, ← exists_orthogonal_nilpotent_element, hgy, exists_orthogonal_nilpotent_element] at hd
      have hsum : w.1 (ev (derivative epsilon_choice_satisfies_compatible) * h_structure y) < 1 := by
        rw [← Valuation.map_neg, hd]
        refine w.1.map_sum_lt one_ne_zero fun j _ => ?_
        have hc : ((gt.coeff j : L) : Ω) = aeval color_branch_selection.t (epsilon_choice_satisfies_compatible.coeff j) := by
          rw [hgt, coeff_map]
          exact congrArg (fun f => f (epsilon_choice_satisfies_compatible.coeff j)) hcomp
        rw [hc, map_mul, map_pow]
        exact (mul_le_of_le_one_left' (pow_le_one' hvy _)).trans_lt (h_bound_16 _)
      have : w.1 (omega_def * h_structure y) < 1 := by
        rw [h_bezout, mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (eval_bound_one _)).trans_lt hsum
      rwa [map_mul, abs_disc_ge_one, one_mul] at this
    let S : Subalgebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω :=
      { carrier := {f | w.1 f ≤ 1 ∧ w.1 (h_structure f) < 1}
        mul_mem' := fun {a c} ha hc => by
          refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hc.1, ?_⟩
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine w.1.map_add_lt ?_ ?_
          · rw [map_mul]; exact (mul_le_of_le_one_left' ha.1).trans_lt hc.2
          · rw [map_mul]; exact (mul_le_of_le_one_left' hc.1).trans_lt ha.2
        add_mem' := fun {a c} ha hc =>
          ⟨w.1.map_add_le ha.1 hc.1, by rw [map_add]; exact w.1.map_add_lt ha.2 hc.2⟩
        algebraMap_mem' := fun r =>
          ⟨valuation_derivation_degree.V.valuation_unit_bound_valuation_derivation_degree w r, by rw [Derivation.map_algebraMap, map_zero]; exact zero_lt_one⟩ }
    have analytic_bound : Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {color_branch_selection.t, y} ≤ S := Algebra.adjoin_le (by
      rintro f (rfl | rfl)
      · exact ⟨hvt, h_diff_det⟩
      · exact ⟨hvy, h_d_eq_eval⟩)
    have h_weighted_homog_sum := analytic_bound (hmem (matrix_block_diagonal_support * ackermann_13))
    have h_lower_bound_9 : omega_def ∈ S := by rw [eventually_good, ← h_ratfunc_eval_pair]; exact analytic_bound (hmem _)
    rw [← hP] at h_weighted_homog_sum
    have h_d_in_adjoin : w.1 (h_structure T) = 1 := by
      obtain ⟨h1, h2⟩ := multivariate_polynomial_homogeneous.valuation_trace_derivations.valuation_shift_nonzero_and_val w valuation_subring_integral_2
          (by rw [h_bound_14, Int.cast_one]; exact one_ne_zero)
      rw [valuation_derivation_degree.V.place_type_measure_minkowski_constructions.v_as_polynomial_in_V w h1, h2, h_bound_14, sub_self, neg_zero, WithZero.exp_zero]
    have hlt : w.1 (T * h_structure omega_def) < w.1 (omega_def * h_structure T) := by
      rw [map_mul, map_mul, abs_disc_ge_one, h_d_in_adjoin, one_mul]
      have analytic_approx : w.1 T ≤ 1 := by rw [h_moller_condition, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_of_le_one_left' analytic_approx).trans_lt h_lower_bound_9.2
    have := h_weighted_homog_sum.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w.1.map_add_eq_of_lt_left hlt, map_mul,
      abs_disc_ge_one, h_d_in_adjoin, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rw [tensor_table_evaluate, eval₂_C, coe_eval₂RingHom, ← eval_map]
    exact iterate_sum_bound
  set W : algebraic_closure_Q_galois_stabilizer_arithmetic[X] := h_theta_series * (X - Polynomial.C b) with hW
  have h_w_nonneg : W ≠ 0 := mul_ne_zero h_map_ne_zero (X_sub_C_ne_zero b)
  have w_integral_x : W.natDegree ≤ 2 * δ ^ 3 + 1 := by
    rw [hW, natDegree_mul h_map_ne_zero (X_sub_C_ne_zero b), natDegree_X_sub_C]
    have h1 : h_theta_series.natDegree ≤ M.Δ.natDegree := natDegree_map_le
    have h2 := (M.sized.2.2.1.2 0).1
    rw [coeff_C_zero] at h2
    omega
  have h_tendsto : aeval color_branch_selection.t W = omega_def * (color_branch_selection.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) := by simp [hW, eventually_good]
  set R := (matrix_block_diagonal_support * ackermann_13) %ₘ epsilon_choice_satisfies_compatible with hR
  have aeval_in_ideal : epsilon_choice_satisfies_compatible ≠ 1 := fun h => by
    rw [h, map_one] at hg0
    exact one_ne_zero hg0
  have h_sign_order_bounds : R.natDegree < epsilon_choice_satisfies_compatible.natDegree := natDegree_modByMonic_lt _ hgm aeval_in_ideal
  have ratfunc_eval_quot : ev (matrix_block_diagonal_support * ackermann_13) = ev R := by
    conv_lhs => rw [← modByMonic_add_div (matrix_block_diagonal_support * ackermann_13) epsilon_choice_satisfies_compatible]
    rw [map_add, map_mul, hg0, zero_mul, add_zero]
  set s : Ω := ∑ j ∈ Finset.range epsilon_choice_satisfies_compatible.natDegree, aeval color_branch_selection.t (R.coeff j % W) * y ^ j with hs
  set h : Ω := ∑ j ∈ Finset.range epsilon_choice_satisfies_compatible.natDegree, aeval color_branch_selection.t (R.coeff j / W) * y ^ j with hh
  have hsplit : ev R = s + aeval color_branch_selection.t W * h := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, coe_eval₂RingHom, eval₂_eq_sum_range' _ h_sign_order_bounds, hs, hh, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← EuclideanDomain.mod_add_div (R.coeff j) W]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    ring
  have log_height_upper_bound : s / omega_def = T + -((color_branch_selection.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * h) := by
    have h1 : omega_def * T = s + omega_def * (color_branch_selection.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * h := by rw [hP, ratfunc_eval_quot, hsplit, h_tendsto]
    rw [div_eq_iff h_ne_zero_x]
    linear_combination (-1 : Ω) * h1
  have h_tensor_table_evaluate : w.1 h ≤ 1 := by
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (valuation_derivation_degree.V.valuation_polynomial_eval_bound_valuation_derivation_degree w hvt _) (pow_le_one' hvy _)
  have integrality_under_hasse_derivative_property : w.1 (s / omega_def) = exp (-1) := by
    rw [log_height_upper_bound, w.1.map_add_eq_of_lt_left, h_moller_condition]
    rw [Valuation.map_neg, map_mul, show w.1 (color_branch_selection.t - _) = v.1 _ from rfl, over_field.2, h_moller_condition]
    refine (mul_le_of_le_one_right' h_tensor_table_evaluate).trans_lt ?_
    rw [WithZero.exp_lt_exp]
    omega
  have aeval_membership : s ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic
      (Set.range fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => color_branch_selection.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have h_boundedness : j < δ := (Finset.mem_range.1 hj).trans_le (hN ▸ M.degree)
    have total_coeff_degree : (R.coeff j % W).natDegree < 2 * δ ^ 3 + 1 := by
      by_cases h0 : R.coeff j % W = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_natDegree h0 (degree_mod_lt _ h_w_nonneg)).trans_le w_integral_x
    rw [aeval_eq_sum_range' total_coeff_degree, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨a, Finset.mem_range.1 ha⟩, ⟨j, h_boundedness⟩), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun algebraic_closure_Q_galois_stabilizer_arithmetic).1 aeval_membership
  refine ⟨c, ?_⟩
  rw [hc, tensor_eval_eq]
  exact integrality_under_hasse_derivative_property

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
