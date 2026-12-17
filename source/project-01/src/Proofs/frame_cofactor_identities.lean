module
public import Proofs.frame_derivation_coefficients
public import Proofs.aeval_scaling_identities
public import Proofs.cone_poly_representation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.lift_preserves_bounded_module

open MvPolynomial bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.graded_localization_algebra Matrix Complex

variable {g M : ℕ}

theorem inverse_in_valuation_ring_frame_derivation_cofactor_identities (T : ConeData g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r) :
    (T.c : complex_extension_type g)⁻¹ ∈ adjoin_inverse_eval (complex_extension_type g) (T.mk_n_pair N o) := by
  obtain ⟨q, hq⟩ := hc
  have zero_character_bounded_denominator : (q : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 fun h => by simp [h] at hq; omega
  have h_alg_map_in_e : (T.c : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 T.quadratic_constant_positive.ne'
  have hch := T.ch_image_nonzero o
  have e : (T.c : complex_extension_type g)⁻¹ = (q : complex_extension_type g) *
      algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.ch o)) *
        (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.mk_n_pair N o))⁻¹ := by
    rw [T.scaled_generator_alg_map, hq]
    push_cast
    field_simp
  rw [e]
  exact mul_mem (mul_mem (Subalgebra.natCast_mem _ q) (Subalgebra.algebraMap_mem _ _))
    (Algebra.subset_adjoin (Set.mem_singleton _))

theorem algebra_map_range_membership (T : ConeData g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r)
    (f : Frame g M) :
    alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f) ∈ (algebraMap (T.localization_away_type N o) (complex_extension_type g)).range := by
  have h_alg_map_in_e : (T.c : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 T.quadratic_constant_positive.ne'
  refine ⟨⟨(T.c : complex_extension_type g)⁻¹, inverse_in_valuation_ring_frame_derivation_cofactor_identities T hN hc o⟩ *
    algebraMap T.cone.quotient_ring_2 (T.localization_away_type N o) (T.cone.int_to_zmod_map (T.cone.W (T.phi_equiv_frame.symm f))), ?_⟩
  rw [map_mul, T.alg_map_composition]
  show (T.c : complex_extension_type g)⁻¹ * algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.cone.W (T.phi_equiv_frame.symm f))) = _
  rw [T.alg_map_poly_eq_eval, T.cone_image_eq, Equiv.apply_symm_apply, algebra_map_nat_mul_eq_smul, ← mul_assoc,
    inv_mul_cancel₀ h_alg_map_in_e, one_mul]

theorem cone_algebra_map_evaluation (T : ConeData g M) (a : T.cone.θ) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (X (.inl a))) = alg_hom_to_extension g (theta_series_with_characteristic M (T.theta_equiv a)) := by
  simpa using simultaneous_vanishing_lift.ConeData.aeval_X_generator_image T (T.theta_equiv a)

theorem cone_dual_algebra_map_evaluation (T : ConeData g M) (φ : T.cone.Φ) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.cone.W φ)) =
      T.c * alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M (T.phi_equiv_frame φ)) := by
  rw [T.alg_map_poly_eq_eval, T.cone_image_eq, algebra_map_nat_mul_eq_smul]

theorem frame_additive_linearity {ι : Type} [Fintype ι] (f : Frame g M) (i : extended_domain_as_option g) (w : ι → extended_domain_as_option g → complex_extension_type g) :
    cofactor_expansion_gaussian_theta_transformations f i (∑ c, w c) = ∑ c, cofactor_expansion_gaussian_theta_transformations f i (w c) := by
  simp only [as_sum_of_coefficients, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem quotient_eval_commutes (T : ConeData g M) (R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M →
    even_indexed_pair_type g M → derivation_rank_kernel_structure g M → MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : even_indexed_pair_type g M)
    (c : T.cone.θ) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (Ideal.Quotient.mk T.cone.I ((construct_cone_data T R U).R a e e' c)) =
      aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (algebraMap ℂ (complex_extension_type g) (root_of_unity_exponential M))
        fun b => alg_hom_to_extension g (theta_series_with_characteristic M b)) (R (T.theta_equiv a) e e' (T.theta_equiv c)) := by
  show ((algebraMap T.cone.quotient_ring_2 (complex_extension_type g)).comp (Ideal.Quotient.mk T.cone.I)) (aeval _ _) = _
  erw [ring_hom_commutes_aeval_hensel_witt_truncation]
  congr 2
  funext o
  cases o with
  | none =>
    show algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map T.root) = _
    rw [T.alg_map_poly_eq_eval_alt, T.rho_root_eq, ring_hom_commutes_complex_algebra_map]
    rfl
  | some b =>
    show algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (X (.inl (T.theta_equiv.symm b)))) = _
    rw [cone_algebra_map_evaluation, Equiv.apply_symm_apply]
    rfl

theorem main_existence_theorem_frame_derivation_cofactor_identities (T : ConeData g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} (hN : 0 < N) (hN2 : 2 * T.N₀ ∣ N)
    (hc : T.c ∣ N) {s : ℕ} {R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M → even_indexed_pair_type g M →
      derivation_rank_kernel_structure g M → MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ} (hR : weighted_homogeneous_identity s R)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (c₀ : derivation_rank_kernel_structure g M) (φ : T.cone.Φ)
    (i : extended_domain_as_option g) :
    ∃ (v : Matrix (Fin g) (Fin g) (complex_extension_type g)) (d : derivation_rank_kernel_structure g M → Derivation ℤ (complex_extension_type g) (complex_extension_type g)),
      (∀ c j, d c (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (X (.inl (T.theta_equiv.symm (T.phi_equiv_frame φ j)))))) =
        if i = j then algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.cone.W φ)) else 0) ∧
      (∀ o c a, d c (algebra_map_coefficient M a / algebra_map_coefficient M c) ∈
        fin2_decompose (adjoin_inverse_eval (complex_extension_type g) (T.mk_n_pair N o)) (algebra_map_coefficient M) c) ∧
      (∀ c z, d c z = d c₀ z - ∑ j, ∑ l, v j l *
        (derivation_for_index l (algebra_map_coefficient M c / algebra_map_coefficient M c₀) /
          (algebra_map_coefficient M c / algebra_map_coefficient M c₀) * derivation_for_index j z)) ∧
      (∀ o (e e' : derivation_rank_kernel_structure g M), evaluation_via_monomial_map M e ⬝ᵥ v *ᵥ evaluation_via_monomial_map M e' ∈
        adjoin_inverse_eval (complex_extension_type g) (T.mk_n_pair N o)) ∧
      ∀ a (e e' : even_indexed_pair_type g M), 2 ^ g * algebraMap T.cone.quotient_ring_2 (complex_extension_type g)
          (Ideal.Quotient.mk T.cone.I (X (.inl a))) ^ 2 * (evaluation_via_monomial_map M e.1 ⬝ᵥ v *ᵥ evaluation_via_monomial_map M e'.1) =
        ∑ c, algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (Ideal.Quotient.mk T.cone.I ((construct_cone_data T R U).R a e e' c)) *
          d c₀ (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (Ideal.Quotient.mk T.cone.I (X (.inl c)))) := by
  set f := T.phi_equiv_frame φ
  have B := fun o => (T.exists_bilinear_form_with_prescribed_minors (M := M) hN hN2 o).choose
  have hW := fun o => algebra_map_range_membership T hN hc o
  let d : derivation_rank_kernel_structure g M → Derivation ℤ (complex_extension_type g) (complex_extension_type g) :=
    fun c => (T.c : ℤ) • (frame_derivation f i c).restrictScalars ℤ
  have hd : ∀ c z, d c z = (T.c : complex_extension_type g) * frame_derivation f i c z := by
    intro c z
    show (T.c : ℤ) • frame_derivation f i c z = _
    rw [zsmul_eq_mul, Int.cast_natCast]
  have ratio_le_sum_cross : ∀ e e' : derivation_rank_kernel_structure g M, evaluation_via_monomial_map M e ⬝ᵥ ((T.c : complex_extension_type g) • embed_matrix_block f i) *ᵥ
      evaluation_via_monomial_map M e' = (T.c : complex_extension_type g) * cofactor_expansion_gaussian_theta_transformations f i (period_factor g • pair_sum_function M e e') := by
    intro e e'
    rw [Matrix.smul_mulVec, dotProduct_smul, adjacency_bilinear_evaluation_identity, smul_eq_mul]
  refine ⟨(T.c : complex_extension_type g) • embed_matrix_block f i, d, fun c j => ?_, fun o c a => ?_, fun c z => ?_, fun o e e' => ?_,
    fun a e e' => ?_⟩
  · rw [hd, cone_algebra_map_evaluation, Equiv.apply_symm_apply, derivation_on_frame_column, cone_dual_algebra_map_evaluation]
    split_ifs
    · rfl
    · simp
  · rw [hd]
    exact mul_mem (Subalgebra.natCast_mem _ _) (derivation_quotient_in_module_frame_derivation_cofactor_identities hM h2 (B o) (hW o) f i c a)
  · rw [hd, hd, frame_function_shift_identity f i c c₀ z, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [ratio_le_sum_cross]
    obtain ⟨b, hb⟩ := preserves_algebra_range (hW o) f i ((B o).pair_sum_in_span hM h2 e e')
    rw [← hb]
    exact mul_mem (Subalgebra.natCast_mem _ _) b.2
  · have key := scalar_action_sum_identity hR (T.theta_equiv a) e e'
    rw [ratio_le_sum_cross]
    simp only [quotient_eval_commutes, hd, cone_algebra_map_evaluation, derivation_on_module_element]
    calc (2 : complex_extension_type g) ^ g * alg_hom_to_extension g (theta_series_with_characteristic M (T.theta_equiv a)) ^ 2 *
          ((T.c : complex_extension_type g) * cofactor_expansion_gaussian_theta_transformations f i (period_factor g • pair_sum_function M e.1 e'.1))
        = (T.c : complex_extension_type g) * cofactor_expansion_gaussian_theta_transformations f i
            (((2 : complex_extension_type g) ^ g * alg_hom_to_extension g (theta_series_with_characteristic M (T.theta_equiv a)) ^ 2) •
              (period_factor g • pair_sum_function M e.1 e'.1)) := by
          simp only [cofactor_smul_in_second_arg]
          ring
      _ = ∑ c', aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (algebraMap ℂ (complex_extension_type g) (root_of_unity_exponential M))
            fun b => alg_hom_to_extension g (theta_series_with_characteristic M b)) (R (T.theta_equiv a) e e' c') *
              ((T.c : complex_extension_type g) * cofactor_expansion_gaussian_theta_transformations f i (eval_single_index_map_def M c')) := by
          rw [key, frame_additive_linearity, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [cofactor_smul_in_second_arg]
          ring
      _ = _ := (Equiv.sum_comp T.theta_equiv fun c' => aeval (fun o : Option (derivation_rank_kernel_structure g M) =>
            o.elim (algebraMap ℂ (complex_extension_type g) (root_of_unity_exponential M)) fun b => alg_hom_to_extension g (theta_series_with_characteristic M b))
              (R (T.theta_equiv a) e e' c') * ((T.c : complex_extension_type g) * cofactor_expansion_gaussian_theta_transformations f i (eval_single_index_map_def M c'))).symm

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.lift_preserves_bounded_module
