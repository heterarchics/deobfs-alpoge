import Proofs.adjugate_det_spectral

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core
open Matrix almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence

theorem scaling_preserves_theta_functoriality (lv : F.theta_abelian_variety_heights) (fn : homomorphism_compatibility) (poly_size_bound : central_element_commutation_transfer_structure_congruence) : compatibility_condition_spectral_decomposition_core := fun D D₁ C C₁ f ι Ω σ y u v b m m' N q => by
  refine ⟨?_, poly_size_bound _ _ _ _ _ _ m' Ω b.exists_commute N q⟩
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := fn _ _ C C₁ σ _ _ _ _ _ _ b.hom m m'
  obtain ⟨w, -, triple_product_of_t_minus_one_is_zero, c, -⟩ := C.wf _ _ _ _ m
  obtain ⟨w', -, v3, c', -⟩ := C₁.wf _ _ _ _ m'
  obtain ⟨u', i, j⟩ := C.inv _ _ _ _ m
  rw [equiv_iff_rational_matrix_eq c c'] at k_leq_R_bound
  obtain ⟨B, rfl⟩ := integral_lift_via_coprime_denominator ((approx_sequence.mul c' (.const ι)).mul (C.wf _ _ _ _ i).2.2.2.1) (β := β) (by
    rw [approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, k_leq_R_bound, Matrix.mul_assoc, ← approx_to_adic_matrix_mul, adjoint_map_commutes fun N p => commutativity_of_invertible_product (j N p), one_in_subgroup, Matrix.mul_one])
  rw [← of_real_implies_complex, ← of_real_implies_complex, ← approx_to_adic_matrix_mul, ← approx_to_adic_matrix_mul, ← zmod_matrix_equiv_iff (approx_sequence.mul c' (.const ι)) ((approx_sequence.const B).mul c)] at k_leq_R_bound
  suffices B = ι from this ▸ k_leq_R_bound N q
  let Ψ := fun X : algebraic_structure_data_centralizer_adjoin_approximation D₁.n D.n ℤ => ∑ k : Fin f.natDegree, (Ω ^ (k : ℕ) * X).mulVecLin ∘ₗ
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin f.natDegree => vec_2 D.n ℤ) k
  have ψ : ∀ X a, Ψ X a = ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ X *ᵥ a k := fun X a => by simp [Ψ]
  let E := LinearEquiv.ofBijective (Ψ ι) ((funext (ψ ι) : ⇑(Ψ ι) = _) ▸ b.bas)
  obtain ⟨g, hg⟩ : ∃ g : sq_matrix D₁.n ℤ, ∀ a, g *ᵥ Ψ ι a = Ψ B a :=
    ⟨LinearMap.toMatrix' (Ψ B ∘ₗ E.symm), fun a => (LinearMap.toMatrix'_mulVec _ _).trans (congrArg (Ψ B) (E.symm_apply_apply a))⟩
  have g1 : ∀ (r : ℕ) a, g *ᵥ Ω ^ r *ᵥ ι *ᵥ a = Ω ^ r *ᵥ B *ᵥ a := fun r a => by
    have e := (Polynomial.aeval_modByMonic_eq_self_of_root (p := .X ^ r) b.rel.2).symm
    rw [← Polynomial.sum_modByMonic_coeff b.rel.1 Polynomial.degree_le_natDegree, map_pow, Polynomial.aeval_X, map_sum] at e
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def] at e
    simpa only [ψ, e, sum_mulVec, smul_mulVec, mulVec_smul] using hg fun k => (Polynomial.X ^ r %ₘ f).coeff k • a
  have o : ∀ (r : ℕ) x z, ad D₁.L ℤ x *ᵥ Ω ^ r *ᵥ z = Ω ^ r *ᵥ ad D₁.L ℤ x *ᵥ z := fun r x z => by
    rw [mulVec_mulVec, mulVec_mulVec, (Commute.pow_left (b.exists_commute x) r).eq]
  have h0 : ∀ {X : algebraic_structure_data_centralizer_adjoin_approximation D₁.n D.n ℤ}, D.Hom D₁ (map_int_to_rat X) → ∀ (r t : ℕ) a c, ad D₁.L ℤ (Ω ^ r *ᵥ X *ᵥ a) *ᵥ Ω ^ t *ᵥ X *ᵥ c =
      Ω ^ (t + r) *ᵥ X *ᵥ ad D.L ℤ a *ᵥ c := fun {X} h r t a c => by
    have : X * ad D.L ℤ a = ad D₁.L ℤ (X *ᵥ a) * X := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
      simp only [Matrix.map_mul, map_ad_map, ring_hom_map_matVec_mul]; exact h.1 (Int.castRingHom ℚ ∘ a))
    rw [o, L.ad_antisymmetric_simultaneous_diagonalization_lie, o, L.ad_antisymmetric_simultaneous_diagonalization_lie (X *ᵥ c), mulVec_neg, mulVec_neg, mulVec_neg, neg_neg, mulVec_mulVec c,
      ← this, ← mulVec_mulVec, pow_add, ← mulVec_mulVec]
  have g2 : L.parabolic_automorphism_structure D₁.L g := fun x => ext_iff_mulVec.2 fun z => by
    obtain ⟨a, rfl⟩ := b.bas.2 x
    obtain ⟨c, rfl⟩ := b.bas.2 z
    simp only [← mulVec_mulVec, L.ad_eq_linear_map, map_sum, mulVec_sum, sum_mulVec, g1]
    simp only [← L.ad_eq_linear_map, h0 b.hom, h0 bound_iterated, g1]
  have eta2_over_eta3_cubed : congruent_mod_n 3 g 1 := fun i j => by
    obtain ⟨a, e⟩ := b.bas.2 (Pi.single j 1)
    have t : congruent_mod_n 3 B ι := by
      have := relation_M_transitive (relation_M_symmetric (approx_cong_mul congruent_mod_N_refl triple_product_of_t_minus_one_is_zero)) (relation_M_transitive (relation_M_symmetric (k_leq_R_bound 3 three_pos)) (approx_cong_mul v3 congruent_mod_N_refl))
      rwa [Matrix.mul_one, Matrix.one_mul] at this
    rw [show (g - 1) i j = ((g - 1) *ᵥ Pi.single j 1) i by simp, ← e, mulVec_sum, Finset.sum_apply]
    refine Finset.dvd_sum fun k _ => ?_
    rw [sub_mulVec, one_mulVec, g1, mulVec_mulVec, mulVec_mulVec]
    exact approx_cong_vec_mul (approx_cong_mul congruent_mod_N_refl t) _ i
  have analytic_zeta_polynomial_dependence_result : g * ι = B := ext_iff_mulVec.2 fun a => by simpa using g1 0 a
  have integer_null_vector_existence_result : map_to_real_x (map_int_to_rat g) *ᵥ map_to_real_x (map_int_to_rat ι) *ᵥ y = map_to_real_x (map_int_to_rat ι) *ᵥ y := by
    rw [mulVec_mulVec, ← rat_det_mul, ← mul_integral_extension_automorphism_2, analytic_zeta_polynomial_dependence_result]
    exact card_le_two_pow_T.symm
  obtain ⟨γ, t, rfl⟩ := (field_property_spectral_decomposition_core lv D₁).1 g ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
    have := congrArg det (congruent_mod_N_iff_map_zmod.1 eta2_over_eta3_cubed)
    rw [← Int.cast_det, Int.cast_eq_zero] at z
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact absurd this (by decide)), ad_intertwining_map (Int.castRingHom ℚ) g2⟩ _ w' (integer_null_vector_existence_result.symm ▸ w')
  rw [← analytic_zeta_polynomial_dependence_result, (field_property_spectral_decomposition_core lv D₁).2 γ (((lv D₁ 3).1 γ).2 ⟨gamma_in_level3_implies_L_property lv t, eta2_over_eta3_cubed⟩) _ w' (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ ▸ integer_null_vector_existence_result), Units.val_one, Matrix.one_mul]

end almost_complex_lattice_automorphic.spectral_decomposition_core
