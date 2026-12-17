import Mathlib
import Proofs.transcendence_approximation
import Proofs.hecke_matrix_bounds
import Proofs.galois_coordinate_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial abc_analytic_foundation ideal_geometry_conjectures bounded_height_finiteness ideal_geometry_conjectures.Z.hecke_matrix_bounds
open ideal_geometry_conjectures.Z (tuple_relation_property_singleton CoefficientData extend_polynomials_to_complex)

namespace transcendence_approximation_main.algebraic_degree_galois_bounds

noncomputable section

theorem algebraic_degree_bound_from_coefficients {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have p_ne_zero : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', p_ne_zero, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := abc_analytic_foundation.C.polynomial_erase_product.norm_le_total_norm K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') p_ne_zero

theorem galois_embedding_existence_algebraic_degree_galois_bounds {n : ℕ} (K0 : IntermediateField ℚ ℂ) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0))
    (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n) (ε epsilon_2 : ℝ)
    (h_meromorphic_entries : ∀ T' : ℝ, 1 ≤ T' → ∀ pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ),
      (∀ z ∈ pure_shimura_bounds_composite_structure, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          ideal_geometry_conjectures.morse_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z) →
      epsilon_2 * T' ^ ε < (pure_shimura_bounds_composite_structure.card : ℝ) → ∃ p ∈ pure_shimura_bounds_composite_structure, local_parametrization_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization p)
    (y0_in_domain_X : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range y0_in_domain_X)))
    (h_approx_cond_3 : CoefficientData T main_structure_valuation_subgroup_factorization a y0_in_domain_X) (h_q_2 : ∀ F ∈ quadratic_form_bound_span, MvPolynomial.aeval y0_in_domain_X F = 0)
    (close_to_one_condition : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, abc_analytic_foundation.j_related_by_hecke (close_to_one_condition i) (y0_in_domain_X (a i)) (y0_in_domain_X i)) (denominator_bound : ∀ i ∈ main_structure_valuation_subgroup_factorization, 2 ≤ close_to_one_condition i)
    (hNX : ∀ i, (close_to_one_condition i : ℝ) ≤ X)
    (hineq : epsilon_2 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range y0_in_domain_X)) : ℝ)) :
    ∃ (σ : ℂ →ₐ[K0] ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) ∧ local_parametrization_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization p ∧
      ideal_geometry_conjectures.componentwise_lift p = fun i => σ (y0_in_domain_X i) := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range y0_in_domain_X) with hessian_def
  have h_residual_in_adjoin : ∀ i, y0_in_domain_X i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let flatten_fin_sum_index : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨y0_in_domain_X i, h_residual_in_adjoin i⟩
  have ring_hom_ext_via_adic_hausdorff : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, flatten_fin_sum_index ι = fun i => σ (y0_in_domain_X i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := abc_analytic_foundation.C.g_at_zero_equals_zero_from_conjunction_dup.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨y0_in_domain_X i, h_residual_in_adjoin i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => j_function_surjective_hecke_matrix_bounds w
  choose zeta_eval_triple h_zeta_eval h_zeta_eval_2 zeta_eval_triple_2 h_zeta_triple using hlift
  let shifted_complex_vec : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => zeta_eval_triple (y i)
  have eval2_eq_upper_half : ∀ y, ideal_geometry_conjectures.componentwise_lift (shifted_complex_vec y) = y := fun y => funext fun i => h_zeta_triple (y i)
  let pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => shifted_complex_vec (flatten_fin_sum_index ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => shifted_complex_vec (flatten_fin_sum_index ι)) := by
    intro ι ι' h
    have h1 : flatten_fin_sum_index ι = flatten_fin_sum_index ι' := by
      have h2 := congrArg ideal_geometry_conjectures.componentwise_lift h
      simp only [eval2_eq_upper_half] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) hessian_def ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (pure_shimura_bounds_composite_structure.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have h_matrix_exists : ∀ z ∈ pure_shimura_bounds_composite_structure, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        ideal_geometry_conjectures.morse_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := ring_hom_ext_via_adic_hausdorff ι
    have h_hecke_related : ∀ i, abc_analytic_foundation.j_related_by_hecke (close_to_one_condition i) (flatten_fin_sum_index ι (a i)) (flatten_fin_sum_index ι i) := by
      intro i
      rw [hσ]
      exact ((ideal_geometry_conjectures.Z.complex_endomorphism_extension.ring_endomorphism_preserves_relations_result σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, abc_analytic_foundation.J.unit_coefficient_in_valuation_ring g ∧ g.det = (close_to_one_condition i : ℤ) ∧
        abc_analytic_foundation.mobius_fixed_point g (shifted_complex_vec (flatten_fin_sum_index ι) (a i)) (shifted_complex_vec (flatten_fin_sum_index ι) i) := by
      intro i
      have h1 : abc_analytic_foundation.j_related_by_hecke (close_to_one_condition i) (abc_analytic_foundation.upper_half_part (shifted_complex_vec (flatten_fin_sum_index ι) (a i))) (abc_analytic_foundation.upper_half_part (shifted_complex_vec (flatten_fin_sum_index ι) i)) := by
        rw [← j_function_agreement (h_zeta_eval _), ← j_function_agreement (h_zeta_eval _)]
        show abc_analytic_foundation.j_related_by_hecke (close_to_one_condition i) (ideal_geometry_conjectures.upper_half_part (zeta_eval_triple (flatten_fin_sum_index ι (a i)))) (ideal_geometry_conjectures.upper_half_part (zeta_eval_triple (flatten_fin_sum_index ι i)))
        rw [h_zeta_triple, h_zeta_triple]
        exact h_hecke_related i
      exact abc_analytic_foundation.J.smith_normal_form_main_result_c (close_to_one_condition i) _ _ (h_zeta_eval _) (h_zeta_eval _) h1
    choose h_nat_sum_eq integer_primitive h_g_d_bound h_vec_mul_zero_2 using hg
    have h_det_eq_one : ∀ i, ((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)).det = (close_to_one_condition i : ℝ) := by
      intro i
      have h := h_g_d_bound i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((h_nat_sum_eq i 0 0 * h_nat_sum_eq i 1 1 - h_nat_sum_eq i 0 1 * h_nat_sum_eq i 1 0 : ℤ)) : ℝ) = ((close_to_one_condition i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * shifted_complex_vec (flatten_fin_sum_index ι) (a i) +
        ((((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        shifted_complex_vec (flatten_fin_sum_index ι) i * (((((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * shifted_complex_vec (flatten_fin_sum_index ι) (a i) +
          ((((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (h_vec_mul_zero_2 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (h_nat_sum_eq i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨h_nat_sum_eq i r s, rfl⟩, ?_⟩,
      ?_, fun i => ⟨h_zeta_eval_2 _, zeta_eval_triple_2 _, h_zeta_eval _, ?_, heqR i, fun hi => ⟨h_approx_cond_3.2.1 i hi, ?_⟩⟩⟩
    · have hb := integer_matrix_entry_bound_complex ((h_nat_sum_eq i).map (Int.cast : ℤ → ℝ)) (shifted_complex_vec (flatten_fin_sum_index ι) (a i)) (shifted_complex_vec (flatten_fin_sum_index ι) i)
        (fun r s => ⟨h_nat_sum_eq i r s, rfl⟩) (by rw [h_det_eq_one]; exact_mod_cast (by
          have := (h_vec_mul_zero_2 i).1; rw [h_g_d_bound i] at this; exact_mod_cast this))
        (h_zeta_eval_2 _) (fundamental_domain_imag_lower_bound_hecke_matrix_bounds (h_zeta_eval _) (h_zeta_eval_2 _) (zeta_eval_triple_2 _)) (h_zeta_eval_2 _)
        (fundamental_domain_imag_lower_bound_hecke_matrix_bounds (h_zeta_eval _) (h_zeta_eval_2 _) (zeta_eval_triple_2 _)) (heqR i) r s
      rw [h_det_eq_one] at hb
      have valuation_bound_submodule_2 : (0 : ℝ) ≤ close_to_one_condition i := Nat.cast_nonneg _
      have hsq : (close_to_one_condition i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ valuation_bound_submodule_2 (hNX i) 2
      linarith
    · exact common_zero_in_algebraic_closure quadratic_form_bound_span _ (by
        rw [eval2_eq_upper_half, hσ]
        intro F hF
        rw [aeval_conjugation_by_inverse, h_q_2 F hF, map_zero])
    · rw [h_det_eq_one]
      have := (h_vec_mul_zero_2 i).1
      rw [h_g_d_bound i] at this
      exact_mod_cast this
    · have hai := h_approx_cond_3.2.1 i hi
      have hM := h_vec_mul_zero_2 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (h_nat_sum_eq i).det := by rw [h_g_d_bound i]; exact_mod_cast denominator_bound i hi
      have := sl2_matrix_nonzero_lower_entry (h_nat_sum_eq i) (shifted_complex_vec (flatten_fin_sum_index ι) i) (h_zeta_eval _) (integer_primitive i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have analytic_approx_3 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : epsilon_2 * (10 * X ^ 2) ^ ε < (pure_shimura_bounds_composite_structure.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨p, hp, hacc⟩ := h_meromorphic_entries _ analytic_approx_3 pure_shimura_bounds_composite_structure h_matrix_exists hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hp
  obtain ⟨σ, hσ⟩ := ring_hom_ext_via_adic_hausdorff ι
  refine ⟨σ, p, fun i => ?_, hacc, ?_⟩
  · rw [← hι]; exact h_zeta_eval _
  · rw [← hι, eval2_eq_upper_half, hσ]

theorem power_bound_by_sqrt (M : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hM : 0 ≤ M) :
    (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 2 * Real.sqrt M := by
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h_nonneg_expression : (κ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e1 : (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) =
      (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) * Real.sqrt M := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← pow_mul, ← Real.rpow_natCast M (κ * 2),
      ← Real.rpow_mul hM, Real.sqrt_eq_rpow,
      show ((κ * 2 : ℕ) : ℝ) * (1 / ((4 * κ : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp; ring]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 10 ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith))
    _ ≤ 16 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem bound_c_power_product_lt_d (A D c d : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hA : 1 ≤ A) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (hd : 8 * A * D * c ^ 2 < d) :
    c * (10 * ((2 * A * (D * d)) ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) < d := by
  have z_sub_x_ne_zero : 0 ≤ 8 * A * D * c ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg c)
  have moller_character_formula : 0 < d := lt_of_le_of_lt z_sub_x_ne_zero hd
  have hM : 0 ≤ 2 * A * (D * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by linarith) moller_character_formula.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (power_bound_by_sqrt _ κ hκ hM) hc) ?_
  have hs := Real.sq_sqrt hM
  have h2 : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 < d ^ 2 := by
    have e : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 = 4 * c ^ 2 * (2 * A * (D * d)) := by
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]; nlinarith [mul_lt_mul_of_pos_right hd moller_character_formula]
  exact lt_of_pow_lt_pow_left₀ 2 moller_character_formula.le h2

theorem opaque_prop_from_opaque_hyp (h_exp_bounds_2 : bounded_height_finiteness.iterated_exponential_bounds) : subharmonic_constancy := by
  intro A B ν n δ D r K x quadratic_form_bound_span hH hFG hδ halg exists_integer_valued_element_sharing_kernel hrn h_q_2
  classical
  obtain ⟨scaling_factor_existence, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have mem_iff_zero_ht : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  obtain ⟨⟨T, main_structure_valuation_subgroup_factorization, a⟩, h_decomposition_8, h_approx_cond_3⟩ := transcendence_degree_decomposition x r exists_integer_valued_element_sharing_kernel
  have h_symplectic_invariance : T.card ≤ r := h_decomposition_8
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      obtain ⟨i, rfl⟩ := hy; exact (halg i).isIntegral
  have moller_column_decomposition : 0 < Module.finrank K (IntermediateField.adjoin K (Set.range x)) := Module.finrank_pos
  have hD1 : 0 < D := lt_of_lt_of_le Module.finrank_pos hrank
  set d := Module.finrank K (IntermediateField.adjoin K (Set.range x)) with hd
  have total_coeff_degree : ∀ i, IsAlgebraic (abc_analytic_foundation.C.equivariance_data t) (x i) ∧ (minpoly (abc_analytic_foundation.C.equivariance_data t) (x i)).natDegree ≤ D * d := by
    intro i
    have hxi : x i ∈ IntermediateField.adjoin K (Set.range x) :=
      IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    have hint : IsIntegral K (x i) := (halg i).isIntegral
    obtain ⟨h1, h2⟩ := algebraic_degree_bound_from_coefficients K₀ (x i) ((minpoly K (x i)).map (algebraMap K ℂ))
      (Polynomial.map_ne_zero (minpoly.ne_zero hint))
      (fun j => by rw [Polynomial.coeff_map]; exact mem_iff_zero_ht _ ((minpoly K (x i)).coeff j).2)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K (x i))
    refine ⟨h1, h2.trans (Nat.mul_le_mul hrank ?_)⟩
    have e : minpoly K (x i) =
        minpoly K (⟨x i, hxi⟩ : IntermediateField.adjoin K (Set.range x)) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K (Set.range x)) ℂ).injective ⟨x i, hxi⟩
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective, e]
    haveI : Module.Free K (IntermediateField.adjoin K (Set.range x)) := Module.Free.of_divisionRing _ _
    exact minpoly.natDegree_le _
  have hL := h_exp_bounds_2 (A : ℝ) B (by exact_mod_cast hH.one) hH.abc scaling_factor_existence t ht (D * d)
  have h_component_weight_2 := h_approx_cond_3
  obtain ⟨h_bound_27, h_mid_2, -, hoff⟩ := h_component_weight_2
  have hN : ∀ i, ∃ N : ℕ, abc_analytic_foundation.j_related_by_hecke N (x (a i)) (x i) ∧ (i ∈ main_structure_valuation_subgroup_factorization → 2 ≤ N) ∧
      (N : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ entropy_bound_function B := by
    intro i
    by_cases hi : i ∈ main_structure_valuation_subgroup_factorization
    · have hai : a i = i := h_mid_2 i hi
      obtain ⟨N, hN2, h_sc_reaches, mem_adjoin_inverse_eval⟩ := (hL.2 (x i) (total_coeff_degree i).1 (total_coeff_degree i).2 ((h_bound_27 i).1 hi)).2
      exact ⟨N, by rw [hai]; exact mem_adjoin_inverse_eval, fun _ => hN2, h_sc_reaches⟩
    · obtain ⟨-, hac, N, term_hjesdr⟩ := hoff i hi
      have h_not_j_invariant_2 : ¬ abc_analytic_foundation.j_invariant_of_algebraic_tau (x (a i)) := fun h => hac ((h_bound_27 (a i)).2 h)
      exact ⟨N, term_hjesdr, fun h => absurd h hi,
        hL.1 _ _ N (total_coeff_degree (a i)).1 (total_coeff_degree i).1 (total_coeff_degree (a i)).2 (total_coeff_degree i).2 h_not_j_invariant_2 term_hjesdr⟩
  choose close_to_one_condition h_denom_clear h_denominator_clear denom_clear_cond using hN
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hH.one
  have h_d_ge_one : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have from_membership : 1 ≤ entropy_bound_function B := Nat.one_le_iff_ne_zero.2 (by unfold bounded_height_finiteness.entropy_bound_function; positivity)
  have h_norm_bound_14 : (1 : ℝ) ≤ ((D * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hM1 : (1 : ℝ) ≤ 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) := by nlinarith
  by_cases h_j_bound_2 : (d : ℝ) ≤ 8 * (A : ℝ) * (D : ℝ) * ((ν δ : ℕ) : ℝ) ^ 2
  · left
    refine ⟨a i0, i0, close_to_one_condition i0, ?_, h_denom_clear i0, fun h => ?_⟩
    · have h1 : 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) ≤ (((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h_j_bound_2
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith) : (0 : ℝ) ≤ 2 * A * D)
        push_cast; nlinarith [this]
      have h2 : (close_to_one_condition i0 : ℝ) ≤ (((4 * A * D * ν δ) ^ (2 * entropy_bound_function B) : ℕ) : ℝ) := by
        calc (close_to_one_condition i0 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ entropy_bound_function B := denom_clear_cond i0
          _ ≤ ((((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2) ^ entropy_bound_function B := pow_le_pow_left₀ (by linarith) h1 _
          _ = (((4 * A * D * ν δ) ^ (2 * entropy_bound_function B) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; ring
      exact_mod_cast h2
    · by_cases hi : i0 ∈ main_structure_valuation_subgroup_factorization
      · exact h_denominator_clear i0 hi
      · exact absurd (by rw [← h]; exact (hoff i0 hi).1) kernel_preservation_bounded_height_polynomials_and_eigenform_existence
  · right
    push_neg at h_j_bound_2
    have total_degree_le_2 : ∀ G ∈ extend_polynomials_to_complex quadratic_form_bound_span, G.totalDegree ≤ δ := by
      intro G hG
      simp only [ideal_geometry_conjectures.Z.extend_polynomials_to_complex, Finset.mem_image] at hG
      obtain ⟨germ_at_zero, h_min_spec, rfl⟩ := hG
      have h1 : (MvPolynomial.map (algebraMap K ℂ) germ_at_zero).totalDegree ≤ germ_at_zero.totalDegree := by
        simp only [MvPolynomial.totalDegree]
        exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
      exact h1.trans (h_q_2 germ_at_zero h_min_spec).1
    have h_meromorphic_entries : ∀ T' : ℝ, 1 ≤ T' → ∀ pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ),
        (∀ z ∈ pure_shimura_bounds_composite_structure, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
            ideal_geometry_conjectures.morse_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z) →
        (ν δ : ℝ) * T' ^ ((1 : ℝ) / ((4 * entropy_bound_function B : ℕ) : ℝ)) < (pure_shimura_bounds_composite_structure.card : ℝ) →
          ∃ p ∈ pure_shimura_bounds_composite_structure, local_parametrization_condition (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization p :=
      fun T' hT' pure_shimura_bounds_composite_structure pure_shimura_hypothesis hlt => hH.nat_poly_bound_growth_bound_predicates n le_rfl δ (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization T' pure_shimura_bounds_composite_structure total_degree_le_2 hT' pure_shimura_hypothesis hlt
    have hX : (1 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ entropy_bound_function B := one_le_pow₀ hM1
    have hineq : (ν δ : ℝ) * (10 * ((2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ entropy_bound_function B) ^ 2) ^
        ((1 : ℝ) / ((4 * entropy_bound_function B : ℕ) : ℝ)) < (d : ℝ) := by
      have := bound_c_power_product_lt_d (A : ℝ) (D : ℝ) (ν δ : ℝ) (d : ℝ) (entropy_bound_function B) from_membership hA1 h_d_ge_one (Nat.cast_nonneg _) h_j_bound_2
      rw [Nat.cast_mul]; exact this
    obtain ⟨σ, p, h_sigma_11, hacc, h_nonneg⟩ := galois_embedding_existence_algebraic_degree_galois_bounds K quadratic_form_bound_span T main_structure_valuation_subgroup_factorization a _ _ h_meromorphic_entries x hfd h_approx_cond_3
      (fun F hF => (h_q_2 F hF).2) close_to_one_condition _ hX h_denom_clear h_denominator_clear denom_clear_cond hineq
    exact ⟨σ, T, main_structure_valuation_subgroup_factorization, a, p, h_symplectic_invariance, h_approx_cond_3, h_sigma_11, hacc, h_nonneg⟩

end

end transcendence_approximation_main.algebraic_degree_galois_bounds

namespace transcendence_approximation_main

theorem opaque_implication_chain_transcendence_approximation_main : bounded_height_finiteness.matrix_entry_bound_bounded_height_finiteness → bounded_height_finiteness.iterated_exponential_bounds → subharmonic_constancy := fun _ h => transcendence_approximation_main.algebraic_degree_galois_bounds.opaque_prop_from_opaque_hyp h

end transcendence_approximation_main
