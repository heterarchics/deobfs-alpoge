import Proofs.height_valuation_construction

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

namespace valuation_height_bounds_6

variable {F : Type} [Field F] [NumberField F]

theorem flat_spectrum_bound {r : ℕ} (f : combinatorial_data_structure r) {m δ y u w h_gamma_bound_8 flat_spectrum_var : ℕ} (h_good_regime : tendsto_cubic_bound f m δ y) (o : Fin 6 → ℝ)
    (ho : o = ![((u + m : ℕ) : ℝ), (u : ℝ), (w : ℝ), ((f.e * y : ℕ) : ℝ), (h_gamma_bound_8 : ℝ), ((δ + 1 : ℕ) : ℝ)])
    (habc : 2 * u + m ≤ flat_spectrum_var) (h_pos_7 : 1 ≤ flat_spectrum_var) (h_delta_bound_7 : 3 * δ ≤ flat_spectrum_var)
    (hL : if f.shift then u + 1 ≤ w ∧ w ≤ u + δ + 1 ∧ h_gamma_bound_8 + u = δ + w
      else w = u + m ∧ h_gamma_bound_8 + f.k * y = δ + 1 + m) :
    f.weight_constraint o (o 0 + o 1 - lift_scale_factor f m δ y) ∧ ∑ s, o s ≤ 6 * (flat_spectrum_var : ℝ) + 3 * (lift_scale_factor f m δ y : ℝ) := by
  subst ho
  obtain ⟨-, h_vanishing_6, -, h_approx_cond_2⟩ := h_good_regime
  unfold lift_scale_factor
  cases hs : f.shift
  · simp only [hs, Bool.false_eq_true, if_false] at h_approx_cond_2 hL ⊢
    obtain ⟨rfl, hE⟩ := hL
    obtain ⟨Q, hQ⟩ : ∃ Q, f.k * y = Q := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, f.e * y = P := ⟨_, rfl⟩
    have hrel : (f.k : ℝ) * P = f.e * Q := by rw [← hP, ← hQ]; push_cast; ring
    rw [hQ] at h_approx_cond_2 hE ⊢
    rw [hP] at h_vanishing_6 ⊢
    have hPl : (P : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h_applied_3 : (h_gamma_bound_8 : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast (by omega : h_gamma_bound_8 ≤ max P (δ + 1 + m - Q))
    have hd : ((δ : ℝ) + 1) ≤ P := by exact_mod_cast h_vanishing_6
    have h_k_exists : (h_gamma_bound_8 : ℝ) + Q = δ + 1 + m := by exact_mod_cast hE
    have h_abc_apply : (2 * u + m : ℝ) ≤ flat_spectrum_var := by exact_mod_cast habc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp [hs]
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination -(f.e : ℝ) * h_k_exists - hrel
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast at hPl h_applied_3 ⊢
      refine ⟨by linarith, by linarith, by linarith, by simp [hs]⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      push_cast at hPl h_applied_3 ⊢
      linarith
  · simp only [hs, if_true] at h_approx_cond_2 hL ⊢
    obtain ⟨rfl, he, hk, rfl⟩ := h_approx_cond_2
    obtain ⟨hw1, exists_lift_with_decomposition, hE⟩ := hL
    have w_j_eq_val : (u : ℝ) + 1 ≤ w := by exact_mod_cast hw1
    have h_pullback_base : (w : ℝ) ≤ u + δ + 1 := by exact_mod_cast exists_lift_with_decomposition
    have h_k_exists : (h_gamma_bound_8 : ℝ) + u = δ + w := by exact_mod_cast hE
    have h_abc_apply : (2 * u : ℝ) ≤ flat_spectrum_var := by exact_mod_cast (by omega : 2 * u ≤ flat_spectrum_var)
    have hfin : (3 * u + 2 * δ + 4 : ℝ) ≤ 6 * flat_spectrum_var := by exact_mod_cast (by omega : 3 * u + 2 * δ + 4 ≤ 6 * flat_spectrum_var)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      exact ⟨by simp, by linarith, by simp [hs]⟩
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he, hk]
      push_cast
      linear_combination -((δ : ℝ) + 1) * h_k_exists
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he]
      push_cast
      refine ⟨by linarith, by linarith, by linarith, fun _ => by linarith⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      rw [he]
      push_cast
      linarith

end valuation_height_bounds_6

open valuation_height_bounds_6 in
theorem flat_prop_chain_implication : valuation_height_bounds_6 := by
  intro hR hT hL hP F _ _ x θ a b r f S m y hB hf hS
  obtain ⟨π, A, n, E, L, hπ, hn, hE, l_pos, hessian_def, h_poly_coeff_nonneg, hrel, log_house_bound_11, weight_function_algebraic_independence_transformed_family, snoc_extend, sc_from_ack_two, antisymmetric_bilinear_form, threshold_bound_height_bound_thue_siegel, lift_to_zmod_p_pow, fn, spec_inclusion_localization, add_order_eq_n⟩ :=
    main_construction_all_elements hR hT hL hP hB hf hS
  obtain ⟨h_last_bound, generator_difference, h_approx_prop_2, h_approx_property, hsum⟩ := approximation_properties_of_triple hB f.build_frame
  have hθ := theta_nonneg_flat_degree_bounds hB
  have hw : f.masked_perturbed_ratio_flat_main_constructions = ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7] := by
    rcases f with f | f
    · rfl
    · simp at hf
  refine ⟨![π ^ f.e, E, n, 1, A], ?_⟩
  have hfst : aeval (flat_vector_construction a b ![π ^ f.e, E, n, 1, A]) f.fst_3 = ![a, b, a + b] f.build_frame := by
    unfold combinatorial_data_structure.fst_3; generalize f.build_frame = j; fin_cases j <;> simp [flat_vector_construction]
  have hsnd : aeval (flat_vector_construction a b ![π ^ f.e, E, n, 1, A]) f.snd = ![b, a, a] f.build_frame := by
    unfold combinatorial_data_structure.snd; generalize f.build_frame = j; fin_cases j <;> simp [flat_vector_construction]
  have tuple_product_eq : ∀ i, aeval (flat_vector_construction a b ![π ^ f.e, E, n, 1, A]) (f.var_inr i) = ![π ^ f.e, E, n, 1, A] i :=
    fun i => by simp [combinatorial_data_structure.var_inr, flat_vector_construction]
  have hunit : aeval (flat_vector_construction a b ![π ^ f.e, E, n, 1, A]) f.stdBasis_x = 1 := by
    unfold combinatorial_data_structure.stdBasis_x; split_ifs <;> simp [tuple_product_eq]
  have htop : aeval (flat_vector_construction a b ![π ^ f.e, E, n, 1, A]) f.top = L := by
    unfold combinatorial_data_structure.top; rw [hessian_def]; split_ifs <;> simp [tuple_product_eq, hfst, hsnd]
  have group_convolution_form : ∀ s, aeval (flat_vector_construction a b ![π ^ f.e, E, n, 1, A]) (f.submodule_2 s) =
      ![![a, b, a + b] f.build_frame, ![b, a, a] f.build_frame, L, π ^ f.e, E, n] s := by
    intro s; fin_cases s <;> simp [combinatorial_data_structure.submodule_2, hfst, hsnd, htop, tuple_product_eq]
  have sY : log_house (π ^ f.e) ≤ ((7 * f.e : ℕ) : ℝ) * θ := by
    calc log_house (π ^ f.e) ≤ f.e * log_house π := valuation_power_subadditive _ _
      _ ≤ f.e * (7 * θ) := by gcongr
      _ = _ := by push_cast; ring
  refine ⟨⟨⟨by simp, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hw]
    fin_cases i
    · exact ⟨threshold_bound_height_bound_thue_siegel, sY⟩
    · exact ⟨lift_to_zmod_p_pow, weight_function_algebraic_independence_transformed_family⟩
    · exact ⟨fn, snoc_extend⟩
    · refine ⟨by simpa using (hR (𝓞 F) 2).1 1, ?_⟩
      simpa [valuation_of_one_is_zero_valuation_height_bounds_9] using (by linarith : (0 : ℝ) ≤ 7 * θ)
    · exact ⟨spec_inclusion_localization, by simpa using sc_from_ack_two⟩
  · simp only [combinatorial_data_structure.constraint_vector, map_sub, map_pow, map_mul, tuple_product_eq, htop, hunit, hsnd]
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [sub_eq_zero, hrel]
    ring
  · intro s
    rw [group_convolution_form]
    fin_cases s
    · exact ⟨h_last_bound, by simpa [combinatorial_data_structure.weight_tuple] using h_approx_prop_2⟩
    · exact ⟨generator_difference, by simpa [combinatorial_data_structure.weight_tuple] using h_approx_property⟩
    · exact ⟨l_pos, by simpa [combinatorial_data_structure.weight_tuple] using antisymmetric_bilinear_form⟩
    · refine ⟨pow_ne_zero _ hπ, ?_⟩
      simp only [combinatorial_data_structure.weight_tuple, hw]
      simpa using sY
    · refine ⟨hE, ?_⟩
      simp only [combinatorial_data_structure.weight_tuple, hw]
      simpa using weight_function_algebraic_independence_transformed_family
    · refine ⟨hn, ?_⟩
      simp only [combinatorial_data_structure.weight_tuple, hw]
      simpa using snoc_extend
  · intro v frame_derivative_formula
    obtain ⟨boolean_weight_witness, hm, h_good_regime⟩ := hS v frame_derivative_formula
    obtain ⟨h_val_lt_one, norm_sq_le_bound, h_fderiv_dot⟩ := add_order_eq_n v frame_derivative_formula
    have hpo : flat_height_one_spectrum_eval f a b ![π ^ f.e, E, n, 1, A] v =
        ![((to_fin_conversion v (![b, a, a] f.build_frame) + m v : ℕ) : ℝ), (to_fin_conversion v (![b, a, a] f.build_frame) : ℝ), (to_fin_conversion v L : ℝ),
          ((f.e * y v : ℕ) : ℝ), (to_fin_conversion v E : ℝ), ((different_multiplicity v + 1 : ℕ) : ℝ)] := by
      funext s
      unfold flat_height_one_spectrum_eval
      rw [group_convolution_form]
      fin_cases s <;> simp [hm, valuation_nat_pow_scales v hπ, h_val_lt_one, norm_sq_le_bound]
    have h_derivation_prop_3 : to_fin_conversion v n + to_fin_conversion v L = f.k * to_fin_conversion v π + (to_fin_conversion v E + to_fin_conversion v (![b, a, a] f.build_frame)) := by
      have := congrArg (to_fin_conversion v) hrel
      rwa [height_one_valuation_mul v hn l_pos, height_one_valuation_mul v (pow_ne_zero _ hπ) (mul_ne_zero hE generator_difference), valuation_nat_pow_scales v hπ,
        height_one_valuation_mul v hE generator_difference] at this
    have h_pos_7 : 1 ≤ to_fin_conversion v (a * b * (a + b)) := (mem_ideal_pow_iff_le_val v hB.eq.2 1).1 (by rwa [pow_one])
    refine flat_spectrum_bound f h_good_regime _ hpo ?_ h_pos_7 (height_one_spectrum_bound_triple_product hB v) ?_
    · have := hsum v
      rw [hm] at this
      omega
    · obtain ⟨-, -, -, h_approx_cond_2⟩ := h_good_regime
      cases hs : f.shift
      · simp only [hs, Bool.false_eq_true, if_false] at hessian_def h_approx_cond_2 ⊢
        subst hessian_def
        rw [hm, h_val_lt_one, norm_sq_le_bound] at h_derivation_prop_3
        refine ⟨hm, ?_⟩
        generalize f.k * y v = Q at h_derivation_prop_3 ⊢
        omega
      · simp only [hs, if_true] at h_approx_cond_2 ⊢
        obtain ⟨-, -, hk, hy⟩ := h_approx_cond_2
        rw [h_val_lt_one, norm_sq_le_bound, hk, hy] at h_derivation_prop_3
        obtain ⟨h1, h2⟩ := h_fderiv_dot hs
        exact ⟨h1, h2, by omega⟩

end bounded_height_framework.Flat.paired_orthogonality
