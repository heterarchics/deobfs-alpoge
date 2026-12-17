import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

variable {R : Type} [CommRing R] {g : ℕ}

private theorem nilpotent_ideal_in_jacobson_radical {I : Ideal R} (hI : I ^ 2 = ⊥) :
    I ≤ Ideal.jacobson ⊥ := by
  intro x hx
  apply Ideal.radical_le_jacobson
  refine ⟨2, ?_⟩
  rw [← hI, pow_two, pow_two]
  exact Ideal.mul_mem_mul hx hx

private theorem coefficient_extraction_from_basis {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (v : Fin (2 * g) → R)
    (frame_derivative_formula : ∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → v h = 0) (k : Fin (2 * g)) (hk : k.1 ∉ C.cardinality_delta_norm_bounds) :
    (∑ h, v h • C.f h).coeff (-(k.1 : ℤ)) = v k := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [hC.valuation_subring_span_decomposition k hk k hk]
  · intro h _ kernel_nonzero
    by_cases hh : h.1 ∈ C.cardinality_delta_norm_bounds
    · rw [frame_derivative_formula h hh, zero_mul]
    · have h_coeff_integrality : (k : ℕ) ≠ h := fun e => kernel_nonzero (Fin.ext e.symm)
      simp [hC.valuation_subring_span_decomposition h hh k hk, h_coeff_integrality]
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem linear_independence_of_basis_family {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (v : Fin (2 * g) → R)
    (frame_derivative_formula : ∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → v h = 0) (hsum : ∑ h, v h • C.f h = 0) : v = 0 := by
  funext k
  by_cases hk : k.1 ∈ C.cardinality_delta_norm_bounds
  · exact frame_derivative_formula k hk
  · rw [← coefficient_extraction_from_basis hC v frame_derivative_formula k hk, hsum]
    rfl

private theorem coordinate_difference_formula (C : step_function_structure_matrix_step_filtration_foundations R g) (b b' : Fin (2 * g) → R) :
    C.snd_via_image b' = C.snd_via_image b + ∑ h, (b' h - b h) • C.f h := by
  simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem invertible_matrix_nullspace_trivial {T : Type} [Fintype T] [DecidableEq T]
    {M : Matrix T T R} (hM : IsUnit M.det) {v : T → R} (frame_derivative_formula : M.mulVec v = 0) : v = 0 := by
  have h := congrArg (fun w => M⁻¹.mulVec w) frame_derivative_formula
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

theorem transcendental_fiber_finiteness : cond_a_implies_b_d_e := by
  intro hS sl_condition hN R _ g C C' C'' S I b b' hg h_j_bound_5 hC hI hbb' h_sum_extend h_extra_bound_5
  obtain ⟨⟨corollary_Q, orbit_separation_bound, h_minimality_cond, Φ, hΦ, chosen_prop⟩, h_result_16, h_extra_66⟩ := h_sum_extend
  obtain ⟨⟨h_basis_prop, h_c_exists_2, h_triple_component, Ψ, hΨ, h_psi_prop⟩, h_main_result_3, -⟩ := h_extra_bound_5
  have h_intro_var_5 : graded_automorphism 1 (Φ.symm.trans Ψ) := by
    have h1 := (((hS.jacobian_groupoid_props R).2 1).2 Φ hΦ.1).1
    have h2 := (((hS.jacobian_groupoid_props R).2 1⁻¹).2 Φ.symm h1).2.1 1 Ψ hΨ.1
    simpa using h2
  have hiso : C'.matroid_isomorphism C'' 1 (Φ.symm.trans Ψ) := by
    refine ⟨h_intro_var_5, ?_⟩
    have hcomp : ((Φ.symm.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩).comp
        (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) :=
      AlgHom.ext fun y => by simp
    rw [← hΦ.2, ← hΨ.2, Subalgebra.map_map, hcomp]
  have root_in_l := sl_condition R g C' hg h_j_bound_5 orbit_separation_bound
  obtain ⟨b'', second_component_3, h_isomorphism⟩ := root_in_l.2 C'' (Φ.symm.trans Ψ) h_c_exists_2 hiso h_main_result_3.1
  rw [h_triple_component] at second_component_3
  have bilinear_form_neg_left : C'.snd_via_image b'' = Φ (C.snd_via_image b') := by
    have h1 : Ψ (Φ.symm (C'.snd_via_image b'')) = Ψ (C.snd_via_image b') := by
      rw [h_psi_prop]
      simpa using h_isomorphism
    rw [← Ψ.injective h1, AlgEquiv.apply_symm_apply]
  have hdiff : ∑ h, b'' h • C'.f h = Φ (∑ h, (b' h - b h) • C.f h) := by
    have e1 : C'.snd_via_image b'' = single (-(2 * g : ℕ) : ℤ) 1 + ∑ h, b'' h • C'.f h := by
      rw [step_function_structure_matrix_step_filtration_foundations.snd_via_image, h_result_16.1]
    rw [e1, coordinate_difference_formula C b b', map_add, chosen_prop] at bilinear_form_neg_left
    exact add_left_cancel bilinear_form_neg_left
  have b_double_prime_zero : ∀ h : Fin (2 * g), h.1 ∈ C'.cardinality_delta_norm_bounds → b'' h = 0 := second_component_3.1
  have b_in_ideal : ∀ h, b'' h ∈ I := by
    intro k
    by_cases hk : k.1 ∈ C'.cardinality_delta_norm_bounds
    · rw [b_double_prime_zero k hk]
      exact I.zero_mem
    · rw [← coefficient_extraction_from_basis orbit_separation_bound b'' b_double_prime_zero k hk, hdiff, map_sum, HahnSeries.coeff_sum]
      refine I.sum_mem fun h _ => ?_
      rw [alg_equiv_smul, HahnSeries.coeff_smul, smul_eq_mul]
      refine I.mul_mem_right _ ?_
      rw [← neg_sub]
      exact I.neg_mem (hbb' h)
  obtain ⟨C''', h_c''', -, h_linear_map_2⟩ :=
    hN R g C' I b'' hg h_j_bound_5 orbit_separation_bound h_result_16.1 (nilpotent_ideal_in_jacobson_radical hI) b_in_ideal b_double_prime_zero
  rw [h_minimality_cond] at h_c'''
  have c_eq_c : C''' = C'' := (root_in_l.1 S b'' C'' second_component_3).2.1 C''' h_c'''
  subst c_eq_c
  have h_forall_b_y : ∀ k : Fin (2 * g), k.1 ∉ C'.cardinality_delta_norm_bounds → ∑ h', b'' h' * C'.swap_properties C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - k.1))) = 0 := by
    intro k hk
    have hk'' : k.1 ∉ C'''.cardinality_delta_norm_bounds := by rwa [h_triple_component, ← h_minimality_cond]
    have hmem := h_linear_map_2 k.1 k.2
    rw [hI] at hmem
    have e1 : C'''.denominator_2 k.1 = 0 := h_main_result_3.2 k.1 k.2 hk''
    have e2 : C'.denominator_2 k.1 = 0 := h_result_16.2 k.1 k.2 hk
    rw [e1, e2, sub_self, mul_zero, zero_sub, Ideal.mem_bot, neg_eq_zero] at hmem
    exact hmem
  have frame_derivative_formula : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C'.cardinality_delta_norm_bounds} => C'.swap_properties C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - h.1)))).mulVec (fun h => b'' h.1) = 0 := by
    funext k
    rw [Pi.zero_apply, ← h_forall_b_y k.1 k.2, Matrix.mulVec, dotProduct,
      ← Fintype.sum_subtype_add_sum_subtype (fun h : Fin (2 * g) => h.1 ∉ C'.cardinality_delta_norm_bounds)]
    have hz : ∀ h : {h : Fin (2 * g) // ¬ h.1 ∉ C'.cardinality_delta_norm_bounds}, b'' h.1 = 0 :=
      fun h => b_double_prime_zero h.1 (not_not.mp h.2)
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.of_apply, mul_comm]
  have house_zero_eq_zero_house_function_and_theta_polynomials := invertible_matrix_nullspace_trivial h_extra_66 frame_derivative_formula
  have h_b_elem : b'' = 0 := by
    funext k
    by_cases hk : k.1 ∈ C'.cardinality_delta_norm_bounds
    · exact b_double_prime_zero k hk
    · exact congrFun house_zero_eq_zero_house_function_and_theta_polynomials ⟨k, hk⟩
  have hsum : ∑ h, (b' h - b h) • C.f h = 0 := by
    apply Φ.injective
    rw [← hdiff, map_zero, h_b_elem]
    simp
  have hvb := linear_independence_of_basis_family hC (fun h => b' h - b h)
    (fun h hh => by simp [corollary_Q h hh, h_basis_prop h hh]) hsum
  funext k
  exact (sub_eq_zero.mp (congrFun hvb k)).symm

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
