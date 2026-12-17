import Proofs.valuation_additive_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
  {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω)

def auxiliary_data_structure_house_gauss_norm_bounds.sandwich_submodule (c : Fin (2 * δ ^ 3 + 1) × Fin δ → algebraic_closure_Q_galois_stabilizer_arithmetic) : Ω :=
  C.map_complement_finset (tensor_table_evaluate ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
    ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
      tensor_table_evaluate ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y (.C M.Δ))

private theorem valuation_scalar_mul_le (v : theory_with_continuous_lub Ω) (a : algebraic_closure_Q_galois_stabilizer_arithmetic) (x : Ω) : v.1 (a • x) ≤ v.1 x := by
  rw [Algebra.smul_def, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.2.2 a ha, one_mul]

private theorem valuation_le_one_on_polynomial_eval (v : theory_with_continuous_lub Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : algebraic_closure_Q_galois_stabilizer_arithmetic[X]) :
    v.1 (aeval x P) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => (valuation_scalar_mul_le v _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' hx k

private theorem over_element_t_in_unit_ball {v : theory_with_continuous_lub Ω} {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ} (boolean_component_weight : C.Over v b e) :
    v.1 C.t ≤ 1 := by
  have h : C.t = (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) + algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b := by ring
  rw [h]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [boolean_component_weight.2, exp_le_one_iff]
    omega
  · have := valuation_scalar_mul_le v b (1 : Ω)
    rwa [← Algebra.algebraMap_eq_smul_one, map_one] at this

private theorem over_aeval_exponential {v : theory_with_continuous_lub Ω} {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ} (boolean_component_weight : C.Over v b e)
    {P : algebraic_closure_Q_galois_stabilizer_arithmetic[X]} (hP : P ≠ 0) :
    ∃ m ≤ P.natDegree, v.1 (aeval C.t P) = exp (-(e * m : ℕ) : ℤ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP b
  set m := P.rootMultiplicity b with hm
  have hQb : Q.eval b ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have hS' : aeval C.t Q = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (Q.eval b) +
      (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * aeval C.t S := by
    have := congrArg (aeval C.t) hS
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hlt : v.1 ((C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * aeval C.t S) < v.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (Q.eval b)) := by
    rw [v.2.2 _ hQb, map_mul, boolean_component_weight.2]
    calc exp (-e : ℤ) * v.1 (aeval C.t S) ≤ exp (-e : ℤ) * 1 :=
          mul_le_mul_right (valuation_le_one_on_polynomial_eval v (over_element_t_in_unit_ball C boolean_component_weight) S) _
      _ < 1 := by
          rw [mul_one, exp_lt_one_iff]
          have := boolean_component_weight.1
          omega
  have h_matrix_eq_3 : v.1 (aeval C.t Q) = 1 := by
    rw [hS', Valuation.map_add_eq_of_lt_left _ hlt, v.2.2 _ hQb]
  refine ⟨m, ?_, ?_⟩
  · have hd := natDegree_le_of_dvd ⟨Q, hPQ⟩ hP
    simpa using hd
  · rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, boolean_component_weight.2, h_matrix_eq_3, mul_one,
        ← exp_nsmul]
    congr 1
    push_cast
    ring

omit [NumberField K] in
private theorem constant_polynomial_eval_eq (P : (𝓞 K)[X]) (t z : Ω) :
    tensor_table_evaluate ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) t z (Polynomial.C P) =
        aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [tensor_table_evaluate, aeval_def, eval₂_map, RingHom.comp_assoc]

private theorem delta_vanishing_implies_R_vanishing {b : algebraic_closure_Q_galois_stabilizer_arithmetic} (hb : tensor_table_evaluate i b 0 (Polynomial.C M.Δ) = 0) :
    (M.R.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
  obtain ⟨n, hn⟩ := M.zeros
  have h := Polynomial.map_dvd i hn
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map] at h
  have hΔ : (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    simpa [tensor_table_evaluate, eval_map] using hb
  obtain ⟨q, hq⟩ := h
  have := congrArg (eval b) hq
  rw [eval_pow, eval_mul, hΔ, zero_mul] at this
  rcases Nat.eq_zero_or_pos n with rfl | quadratic_form_real_part_nonnegativity
  · simp at this
  · exact (pow_eq_zero_iff quadratic_form_real_part_nonnegativity.ne').mp this

private theorem discriminant_vanishing_derivative_nonzero {b : algebraic_closure_Q_galois_stabilizer_arithmetic} (hb : tensor_table_evaluate i b 0 (Polynomial.C M.Δ) = 0) :
    (derivative (M.R.map (i.comp (algebraMap (𝓞 K) K)))).eval b ≠ 0 := by
  have hs := M.separable.map (f := i)
  rw [Polynomial.map_map] at hs
  exact hs.eval₂_derivative_ne_zero (RingHom.id _) (delta_vanishing_implies_R_vanishing M i hb)

private theorem parametrized_element_additive (c c' : Fin (2 * δ ^ 3 + 1) × Fin δ → algebraic_closure_Q_galois_stabilizer_arithmetic) :
    M.sandwich_submodule i C y (c + c') = M.sandwich_submodule i C y c + M.sandwich_submodule i C y c' := by
  simp only [auxiliary_data_structure_house_gauss_norm_bounds.sandwich_submodule, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_div]
  exact C.additive_derivation_valuation_bounds_5 _ _ _ _ _

private theorem parametrized_element_homogeneous (a : algebraic_closure_Q_galois_stabilizer_arithmetic) (c : Fin (2 * δ ^ 3 + 1) × Fin δ → algebraic_closure_Q_galois_stabilizer_arithmetic) :
    M.sandwich_submodule i C y (a • c) = a • M.sandwich_submodule i C y c := by
  simp only [auxiliary_data_structure_house_gauss_norm_bounds.sandwich_submodule, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_div_assoc]
  exact C.operator_smul_linearity _ _ _ _ _

private theorem constructed_element_valuation_bound (h_intro_var_15 : valuation_finiteness_statement_height_bound_transcendence) (hPK : valuation_polynomial_bound_house_gauss_norm_bounds) (hU : pi_transcendence_via_valuation)
    (hg : M.good_hypothesis i C y) {v : theory_with_continuous_lub Ω} {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ} (boolean_component_weight : C.Over v b e) (he : 2 ≤ e)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → algebraic_closure_Q_galois_stabilizer_arithmetic) : v.1 (M.sandwich_submodule i C y c) ≤ 1 := by
  obtain ⟨hb, -⟩ := hU K δ Λ M i Ω C y v b e hg boolean_component_weight he
  have ht := over_element_t_in_unit_ball C boolean_component_weight
  have hy := C.integral_element_valuation_le_one_valuation_ratio_properties ht (M.integral_element_adjoin i C y hg)
  have e_le_delta : e ≤ δ := ((h_intro_var_15 Ω C).2.1 v b e boolean_component_weight).trans (M.degree_bounded_by_delta i C y hg).2
  unfold auxiliary_data_structure_house_gauss_norm_bounds.sandwich_submodule
  rw [constant_polynomial_eval_eq i M.R, constant_polynomial_eval_eq i M.Δ]
  refine (hPK Ω C v b e δ (2 * δ ^ 4) _ _ boolean_component_weight e_le_delta (delta_vanishing_implies_R_vanishing M i hb)
      (discriminant_vanishing_derivative_nonzero M i hb)).1 ?_
  have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have h_ne_zero_right : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr M.ne_zero
  obtain ⟨m, hm, complex_sign_to_zmod2⟩ := over_aeval_exponential C boolean_component_weight h_ne_zero_right
  have total_coeff_degree : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    have := (M.sized.2.2.1.2 0).1
    rwa [coeff_C_zero] at this
  have hem : e * m ≤ 2 * δ ^ 4 := by
    calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul e_le_delta (hm.trans (natDegree_map_le.trans total_coeff_degree))
      _ = 2 * δ ^ 4 := by ring
  have hS : v.1 (∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ,
      c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≤ 1 := by
    refine Valuation.map_sum_le _ fun p _ => (valuation_scalar_mul_le v _ _).trans ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' ht _) (pow_le_one' hy _)
  rw [map_div₀, complex_sign_to_zmod2, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc _ ≤ 1 * exp ((e * m : ℕ) : ℤ) := mul_le_mul_left hS _
    _ ≤ exp ((2 * δ ^ 4 : ℕ) : ℤ) := by
      rw [one_mul, exp_le_exp]
      exact_mod_cast hem

theorem auxiliary_data_structure_house_gauss_norm_bounds.existence_proper_submodule_valuation (h_intro_var_15 : valuation_finiteness_statement_height_bound_transcendence) (log_ratio_nonneg : valuation_derivative_bound_house_gauss_norm_bounds_2) (hPK : valuation_polynomial_bound_house_gauss_norm_bounds)
    (hU : pi_transcendence_via_valuation) (hg : M.good_hypothesis i C y) {v : theory_with_continuous_lub Ω} {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ} (boolean_component_weight : C.Over v b e)
    (he : 2 ≤ e) :
    ∃ W : Submodule algebraic_closure_Q_galois_stabilizer_arithmetic (Fin (2 * δ ^ 3 + 1) × Fin δ → algebraic_closure_Q_galois_stabilizer_arithmetic), W ≠ ⊤ ∧
      ∀ c ∉ W, v.1 (C.d (M.sandwich_submodule i C y c)) = exp (e - 1 : ℤ) := by
  obtain ⟨hb, c₀, hc₀⟩ := hU K δ Λ M i Ω C y v b e hg boolean_component_weight he
  have e_le_delta : e ≤ δ := ((h_intro_var_15 Ω C).2.1 v b e boolean_component_weight).trans (M.degree_bounded_by_delta i C y hg).2
  let W : Submodule algebraic_closure_Q_galois_stabilizer_arithmetic (Fin (2 * δ ^ 3 + 1) × Fin δ → algebraic_closure_Q_galois_stabilizer_arithmetic) :=
    { carrier := {c | v.1 (C.d (M.sandwich_submodule i C y c)) < exp (e - 1 : ℤ)}
      add_mem' := fun {c c'} hc hc' => by
        show v.1 (C.d (M.sandwich_submodule i C y (c + c'))) < _
        rw [parametrized_element_additive, map_add]
        exact Valuation.map_add_lt _ hc hc'
      zero_mem' := by
        have h0 := parametrized_element_homogeneous M i C y 0 0
        simp only [zero_smul] at h0
        show v.1 (C.d (M.sandwich_submodule i C y 0)) < _
        rw [h0, map_zero, map_zero]
        exact exp_pos
      smul_mem' := fun a c hc => by
        show v.1 (C.d (M.sandwich_submodule i C y (a • c))) < _
        rw [parametrized_element_homogeneous, Derivation.map_smul]
        exact (valuation_scalar_mul_le v a _).trans_lt hc }
  have hk₀ : v.1 (M.sandwich_submodule i C y c₀) = exp (-1 : ℤ) := by
    unfold auxiliary_data_structure_house_gauss_norm_bounds.sandwich_submodule
    rw [constant_polynomial_eval_eq i M.R]
    refine ((hPK Ω C v b e δ (2 * δ ^ 4) _ _ boolean_component_weight e_le_delta (delta_vanishing_implies_R_vanishing M i hb)
      (discriminant_vanishing_derivative_nonzero M i hb)).2 ?_).trans hc₀
    rw [hc₀, exp_le_one_iff]
    norm_num
  have c0_not_in_w : c₀ ∉ W := by
    intro h
    have h' : v.1 (C.d (M.sandwich_submodule i C y c₀)) < exp (e - 1 : ℤ) := h
    rw [C.derivative_valuation_exact_valuation_over_element log_ratio_nonneg boolean_component_weight hk₀] at h'
    exact lt_irrefl _ h'
  refine ⟨W, fun h => c0_not_in_w (h ▸ Submodule.mem_top), fun c hc => ?_⟩
  exact le_antisymm (C.derivative_valuation_upper_bound_valuation_over_element log_ratio_nonneg boolean_component_weight
      (constructed_element_valuation_bound M i C y h_intro_var_15 hPK hU hg boolean_component_weight he c))
    (not_lt.mp fun h => hc h)

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
