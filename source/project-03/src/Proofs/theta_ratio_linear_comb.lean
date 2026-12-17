import Proofs.empty_placeholder
import Proofs.modular_symbol_congruence
import Proofs.analytic_continuation_algebraicity

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T vanishing_ideal_cone_geometry lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion Matrix Filter Topology bounded_height_framework.gaussian_theta_transformations AlgebraicGeometry

theorem theta_ratio_linear_combination_property_proof : theta_ratio_linear_combination_property := by
  intro M hM z_sub_x_ne_zero K _ A σ Ω U t u N s ⟨x, hN, ker⟩ L _ _ _ ι i y hi hy unit_product_from_list c
  obtain ⟨e, he⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, ∀ z, e (ι z) = i z := by
    let _ := i.toAlgebra
    let _ := ι.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : IsScalarTower ℚ L algebraic_closure_Q_galois_stabilizer_arithmetic := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have : Algebra.IsAlgebraic L algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) L
    exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[L] ℂ).commutes⟩
  obtain rfl : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ :=
    hi ▸ RingHom.ext fun z => (congrArg e (ι.commutes z)).symm.trans (he _)
  let B : proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : schematization_data (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : symmetric_positive_definite_imaginary Ω := s
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  let j : V (Fin A.dim) →+ low_rank_decomposition_circuit_complexity_encoding_3 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ affine_transform Ω a) := by rw [← hP]; rfl
  have principal (l) : j (energy_vector l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, matrix_column_identity_galois_lattice_torsion Ω (Sum.elim l.1 l.2)⟩)
  have tr : periodicity_data_structure B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← matrix_column_identity_galois_lattice_torsion, ← hP] at q
    exact mem_lattice_iff_exists_index.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_exists_index.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  have ne := theta_function_nonvanishing_matrix_quadratic_forms s (zero_cocycle hM)
  have diff := differentiability_of_complex_matrix_function (M := M) s
  obtain ⟨n, a, O, f, h_valuation_subring_5, h⟩ := ratio_of_differentiable_functions_is_algebraic x i ((diff c).comp T.symm.differentiable)
    ((diff (zero_cocycle hM)).comp T.symm.differentiable)
    (fun q => ne (funext fun z => by simpa using congrFun q (T z))) fun τ z hτ q => by
      rcases eq_or_ne A.dim 0 with g₀ | g₀
      · obtain rfl : c = zero_cocycle hM := by ext k <;> exact absurd k.2 (by omega)
        rcases eq_or_ne (((theta_series_with_shift_gaussian_theta_transformations_3 M Ω · (zero_cocycle hM)) ∘ T.symm) z) 0 with o | o
        exacts [by rw [o, div_zero, map_zero], by rw [div_self o, map_one]]
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := by
        rw [show z = ι (algebraMap K L ⟨z, m⟩) from (ι.commutes ⟨z, m⟩).symm, he, hτ]
      have fixed (Q) (o : (4 * M ^ 2) • Q = 0) : tau_power_action B hσ Q = Q := by
        obtain ⟨γ, hγ⟩ := ring_aut_extends_to_group_action e hσ
        obtain ⟨Q, rfl⟩ := torsion_element_lifts_kz_exponential_property (conclusion_implies_final vanishing_ideal_cone_geometry.summand_weight) rfl (by positivity) o
        exact ((is_fourier_type.module_map_composition_commutes rfl _ _ (ring_aut_fixes_composite_map hσ) Q).trans (is_fourier_type.module_map_composition_commutes (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (show γ • Q = Q from unit_product_from_list (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
            (fun z => e.injective ((hγ _).symm.trans (by rw [he, hτ]))) Q
            (map_injective_for_fields B e rfl (((tree_truncation_data.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨r, hr⟩ := exists_x_mapping_to_I g₀ s hM.ne' (.trans (by decide) z_sub_x_ne_zero) hy
      obtain ⟨phase, k⟩ := main_congruence_result_matrix_quadratic_forms tr principal hM.ne' z_sub_x_ne_zero (galois_fixes_eighth_root g₀ tr principal hσ (hr ▸ hτ r) fun Q o =>
        fixed Q (z_sub_x_ne_zero.elim fun k q => by rw [q, show 4 * (8 * k) ^ 2 = 256 * k ^ 2 by ring, mul_nsmul, o, nsmul_zero])) fixed
      obtain ⟨z, rfl⟩ := T.surjective z
      obtain ⟨b, hb⟩ := P.surjective ((M : ℂ)⁻¹ • z)
      rw [hP] at hb
      obtain ⟨d, hd⟩ := k b b (kz_exponential_property.tree_truncation_data.ext (by rw [hj, hb]; exact q))
      obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := theta_function_proportional_to_lattice_sum (M := M) s ((M : ℝ) • b)
      have v (c) : theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c = κ * bilinear_form_evaluation_matrix_quadratic_forms c * one_point_coords M Ω b c := by
        rw [ring_automorphism_lifting.K.one_point_coords, ← theta_shift_identity_matrix_quadratic_forms_2 s, ← hκ, omega_form_smul, hb, Complex.ofReal_natCast, smul_inv_smul₀ M₀]
      have d₀ : d ≠ 0 := fun o => (module_property_of_basis_function s (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) hM.ne').2
        (affine_transform Ω b) (funext fun c => by simpa [o] using congrFun hd c)
      simp only [Function.comp, T.symm_apply_apply, v, s.gaussian_power_formula, Pi.smul_apply, smul_eq_mul, mul_assoc,
        mul_div_mul_left _ _ infinite_place_coefficient_data, mul_left_comm (bilinear_form_evaluation_matrix_quadratic_forms _), mul_div_mul_left _ _ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _), map_div₀, map_mul,
        phase, congrFun hd, mul_div_mul_left _ _ d₀]
  refine ⟨n, a, fun k => (A.toOver.left.germToFunctionField O).hom (f k), fun V₀ o ⟨z₀, m⟩ =>
    ⟨fun k z => ev (tree_truncation_data.additive_spec_hom_left_component (A := B) (u (T z))) O (f k),
      V₀ ∩ {z | theta_series_with_shift_gaussian_theta_transformations_3 M Ω z (zero_cocycle hM) ≠ 0} ∩
      T ⁻¹' {w | ⊤ ≤ tree_truncation_data.additive_spec_hom_left_component (A := B) (u w) ⁻¹ᵁ O}, fun _ q => q.1.1, ?_, ?_,
      fun k => ⟨O, h_valuation_subring_5, f k, rfl, fun z q => ⟨q.2, rfl⟩⟩,
      fun z q => ?_⟩⟩
  · exact (o.inter (isOpen_ne_fun (diff _).continuous continuous_const)).inter ((x.gaussians_is_gaussian O 0).1.preimage T.continuous)
  · obtain ⟨z, q⟩ : ∃ z, z ∈ V₀ ∧ theta_series_with_shift_gaussian_theta_transformations_3 M Ω z (zero_cocycle hM) ≠ 0 := by
      by_contra! q
      exact ne ((analytic_continuation_bounds.differentiable_implies_analytic_analytic_continuation_bounds isOpen_univ (diff _).differentiableOn).eq_of_eventuallyEq analyticOnNhd_const
        (eventually_of_mem (o.mem_nhds m) q))
    obtain ⟨w, p, q⟩ := ((limit_top_le_preimage_opens x (h_valuation_subring_5.elim fun v => ⟨v.1, v.2⟩) (T z)).and_eventually
      (((o.inter (isOpen_ne_fun (diff (zero_cocycle hM)).continuous
        (continuous_const (y := 0)))).preimage T.symm.continuous).mem_nhds
        (by rw [Set.mem_preimage, T.symm_apply_apply]; exact q))).exists
    exact ⟨T.symm w, q, by rw [Set.mem_preimage, T.apply_symm_apply]; exact p⟩
  · have := h (T z) q.2
    simp only [Function.comp, T.symm_apply_apply] at this
    rw [normalized_theta_ratio_gaussian_theta_transformations, this, mul_div_cancel_left₀ _ q.1.2]
    rfl

end matrix_quadratic_forms
