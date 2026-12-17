module

public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open MvPolynomial

namespace zmod_cast_value

theorem ev_entry_is_power (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (f : lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) : ev (σ f) z = ev f (half_module σ z) := by
  have h : (aeval ![z.1, z.2]).comp (σ : lie_adjoint_and_bilinear_forms →ₐ[ℚ] lie_adjoint_and_bilinear_forms) =
      aeval ![ev (σ (X 0)) z, ev (σ (X 1)) z] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ev]
  have := congrArg (fun φ : lie_adjoint_and_bilinear_forms →ₐ[ℚ] ℚ => φ f) h
  simpa [ev, half_module] using this

theorem respects_composition (σ τ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) :
    half_module (σ.trans τ) z = half_module σ (half_module τ z) := by
  change (ev (τ (σ (X 0))) z, ev (τ (σ (X 1))) z) =
    (ev (σ (X 0)) (half_module τ z), ev (σ (X 1)) (half_module τ z))
  rw [ev_entry_is_power τ (σ (X 0)) z, ev_entry_is_power τ (σ (X 1)) z]

theorem symm_left_inverse (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) : half_module σ.symm (half_module σ z) = z := by
  change (ev (σ.symm (X 0)) (half_module σ z), ev (σ.symm (X 1)) (half_module σ z)) = z
  rw [← ev_entry_is_power, ← ev_entry_is_power]
  simp [ev]

theorem symm_right_inverse (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) : half_module σ (half_module σ.symm z) = z := by
  simpa using symm_left_inverse σ.symm z

theorem equiv_fixes_constants (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (c : ℚ) : σ (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact σ.commutes c

theorem constant_coeff_zero_under_sigma (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (h0 : half_module σ 0 = 0) (i : Fin 2) :
    constantCoeff (σ (X i)) = 0 := by
  have hz : (![(0 : ℚ), 0] : Fin 2 → ℚ) = 0 := by
    funext j
    fin_cases j <;> rfl
  fin_cases i
  · have := congrArg Prod.fst h0
    simpa [half_module, ev, hz, eval_zero] using this
  · have := congrArg Prod.snd h0
    simpa [half_module, ev, hz, eval_zero] using this

theorem denominator_bound_for_vanishing_poly (p : lie_adjoint_and_bilinear_forms) (hp : constantCoeff p = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 →
      ∃ w : ℤ, M ∣ w ∧ ev p ((z.1 : ℚ), (z.2 : ℚ)) = w := by
  set D : ℤ := ∏ m ∈ p.support, ((p.coeff m).den : ℤ)
  have hD0 : 0 < D := Finset.prod_pos fun m _ => by exact_mod_cast (p.coeff m).pos
  refine ⟨M * D, mul_pos hM hD0, fun z h1 h2 => ?_⟩
  set evaluate_over_D : Fin 2 → ℤ := ![z.1, z.2]
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ i, M * D ∣ evaluate_over_D i := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
  set Z : (Fin 2 →₀ ℕ) → ℤ := fun m => ∏ i, evaluate_over_D i ^ m i
  have hc0 : p.coeff 0 = 0 := by
    rw [← hp, constantCoeff_eq]
  have morphism_evaluation_at_points : ∀ m ∈ p.support, ((p.coeff m).den : ℤ) * M ∣ Z m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hm) hc0
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa using Finsupp.ne_iff.mp hm0
    have hden : ((p.coeff m).den : ℤ) * M ∣ M * D := by
      rw [mul_comm]
      exact mul_dvd_mul_left M (Finset.dvd_prod_of_mem _ hm)
    exact hden.trans ((evaluation_degree_bound_weighted_homogeneity_evaluation_integral i).trans ((dvd_pow_self (evaluate_over_D i) hi).trans
      (Finset.dvd_prod_of_mem (fun j => evaluate_over_D j ^ m j) (Finset.mem_univ i))))
  refine ⟨∑ m ∈ p.support, (p.coeff m).num * (Z m / (p.coeff m).den),
    Finset.dvd_sum fun m hm => ?_, ?_⟩
  · exact Dvd.dvd.mul_left (Int.dvd_div_of_mul_dvd (morphism_evaluation_at_points m hm)) _
  · have hcast : ![(z.1 : ℚ), (z.2 : ℚ)] = fun i => (evaluate_over_D i : ℚ) := by
      funext i
      fin_cases i <;> simp [evaluate_over_D]
    rw [ev, hcast, eval_eq', Int.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Int.cast_mul, Int.cast_div ((dvd_mul_right _ _).trans (morphism_evaluation_at_points m hm))
      (by exact_mod_cast (p.coeff m).den_nz)]
    simp only [Z, Int.cast_prod, Int.cast_pow]
    conv_lhs => rw [← Rat.num_div_den (p.coeff m)]
    push_cast
    ring

theorem closure_system_sublattice (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (h0 : half_module σ 0 = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
      half_module σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ)) := by
  obtain ⟨A, hA, hA'⟩ := denominator_bound_for_vanishing_poly (σ (X 0)) (constant_coeff_zero_under_sigma σ h0 0) M hM
  obtain ⟨B, hB, hB'⟩ := denominator_bound_for_vanishing_poly (σ (X 1)) (constant_coeff_zero_under_sigma σ h0 1) M hM
  refine ⟨A * B, mul_pos hA hB, fun z h1 h2 => ?_⟩
  obtain ⟨a, ha, idempotent_commutes_with_a⟩ := hA' z ((dvd_mul_right A B).trans h1) ((dvd_mul_right A B).trans h2)
  obtain ⟨b, hb, matrix_dim⟩ := hB' z ((dvd_mul_left B A).trans h1) ((dvd_mul_left B A).trans h2)
  exact ⟨(a, b), ha, hb, Prod.ext idempotent_commutes_with_a matrix_dim⟩

theorem property_preserved_under_sigma_preimage (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (h0 : half_module σ 0 = 0) (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ))
    (h : equiv_structure f S) : equiv_structure (σ f) (half_module σ ⁻¹' S) := by
  obtain ⟨M, b, hM, hb⟩ := h
  obtain ⟨M', hM', hL⟩ := closure_system_sublattice σ h0 M hM
  refine ⟨M', b, hM', fun z hz h1 h2 => ?_⟩
  obtain ⟨w, hw1, exists_lift_with_decomposition, hw⟩ := hL z h1 h2
  have w_in_s : ((w.1 : ℚ), (w.2 : ℚ)) ∈ S := by
    rw [← hw]
    exact hz
  calc b ≤ val f w := hb w w_in_s hw1 exists_lift_with_decomposition
    _ = val (σ f) z := by rw [val, val, ev_entry_is_power, hw]

theorem property_reflects_under_sigma_algebra_equiv_point_transformation_2 (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (f : lie_adjoint_and_bilinear_forms) (h : degenerate_or_pell_form (σ f)) : degenerate_or_pell_form f := by
  have hf : f = σ.symm (σ f) := (σ.symm_apply_apply f).symm
  rcases h with ⟨P, Q, hP, h⟩ | ⟨u, v, Δ, c, e, hΔ, h⟩
  · refine Or.inl ⟨P, σ.symm Q, hP, ?_⟩
    conv_lhs => rw [hf]
    rw [h, Polynomial.aeval_algHom_apply]
  · refine Or.inr ⟨σ.symm u, σ.symm v, Δ, c, e, hΔ, ?_⟩
    conv_lhs => rw [hf]
    rw [h]
    simp [equiv_fixes_constants]

theorem property_reflects_under_sigma_algebra_equiv_point_transformation_3 (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (h0 : half_module σ 0 = 0) (f : lie_adjoint_and_bilinear_forms) (h : quadratic_in_one_variable_form (σ f)) :
    quadratic_in_one_variable_form f := by
  obtain ⟨τ, c, b, g, hτ, h⟩ := h
  refine ⟨σ.trans τ, c, b, g, ?_, ?_⟩
  · rw [respects_composition, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact h

theorem property_reflects_under_sigma_algebra_equiv_point_transformation_4 (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (h0 : half_module σ 0 = 0) (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ))
    (h : asymptotic_ray_in_set (σ f) (half_module σ ⁻¹' S)) : asymptotic_ray_in_set f S := by
  obtain ⟨τ, c₀, hτ, total_coeff_degree, hS⟩ := h
  refine ⟨σ.trans τ, c₀, ?_, ?_, fun c hc => ?_⟩
  · rw [respects_composition, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact total_coeff_degree
  · obtain ⟨t₀, ht⟩ := hS c hc
    exact ⟨t₀, fun t h_norm_sq_nonneg => by
      rw [respects_composition]
      exact ht t h_norm_sq_nonneg⟩

theorem property_reflects_under_sigma_algebra_equiv_point_transformation_5 (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (h0 : half_module σ 0 = 0) (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ))
    (h : schneider_transcendence_height (σ f) (half_module σ ⁻¹' S)) : schneider_transcendence_height f S := by
  rcases h with h | h | ⟨hq, hb⟩
  · exact Or.inl (property_reflects_under_sigma_algebra_equiv_point_transformation_4 σ h0 f S h)
  · exact Or.inr (Or.inl (property_reflects_under_sigma_algebra_equiv_point_transformation_2 σ f h))
  · exact Or.inr (Or.inr ⟨property_reflects_under_sigma_algebra_equiv_point_transformation_3 σ h0 f hq, fun hB => hb (property_preserved_under_sigma_preimage σ h0 f S hB)⟩)

theorem property_pushes_forward_under_sigma (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ))
    (hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, half_module σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (h : bounded_value_set_cardinality (σ f) S) : bounded_value_set_cardinality f (half_module σ '' S) := by
  obtain ⟨H, δ, C, hH, hδ, hC⟩ := h
  choose g hg using hint
  have hinv : ∀ z : ℤ × ℤ,
      (((g z).1 : ℚ), ((g z).2 : ℚ)) = half_module σ.symm ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    rw [← hg z, symm_left_inverse]
  have hinj : Function.Injective g := by
    intro z z' e
    have := hg z
    rw [e, hg z'] at this
    exact Prod.ext (by simpa using (congrArg Prod.fst this).symm)
      (by simpa using (congrArg Prod.snd this).symm)
  have h_apply_8 : σ.symm H ≠ 0 := fun e => hH (by simpa using congrArg σ e)
  refine ⟨σ.symm H, δ, C, h_apply_8, hδ, fun N hN T hT => ?_⟩
  rw [← Finset.card_image_of_injective T hinj]
  refine hC N hN _ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨s, hs, hs'⟩, h_mem_8, h_kappa_in_set⟩ := hT z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, ← hs', symm_left_inverse]
    exact hs
  · rw [val, hinv, ← ev_entry_is_power]
    exact h_mem_8
  · rw [val, ev_entry_is_power, hg z]
    exact h_kappa_in_set

end zmod_cast_value

theorem algebraic_equivariance_properties_hold : algebraic_equivariance_properties := by
  intro σ f S h0
  exact ⟨zmod_cast_value.ev_entry_is_power σ f,
    Function.bijective_iff_has_inverse.mpr
      ⟨half_module σ.symm, zmod_cast_value.symm_left_inverse σ, zmod_cast_value.symm_right_inverse σ⟩,
    zmod_cast_value.closure_system_sublattice σ h0, zmod_cast_value.property_reflects_under_sigma_algebra_equiv_point_transformation_2 σ f, zmod_cast_value.property_reflects_under_sigma_algebra_equiv_point_transformation_3 σ h0 f,
    zmod_cast_value.property_reflects_under_sigma_algebra_equiv_point_transformation_5 σ h0 f S, zmod_cast_value.property_pushes_forward_under_sigma σ f S⟩

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
