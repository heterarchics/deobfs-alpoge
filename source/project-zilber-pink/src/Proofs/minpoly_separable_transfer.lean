import Proofs.spectral_valuation_idempotents
import Proofs.lie_algebra_join_invariance

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.lie_adjugation_intertwining.R almost_complex_lattice_automorphic.weight_decomposition_proximity Polynomial
open Algebra (adjoin)
open lie_adjugation_intertwining (is_symplectic_form closure_transfer_across_spans)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

theorem inst_mem_setOf {n : ℕ} {M e : sq_matrix n ℂ} (d : cyclic_vector_property_cartan_subalgebra_spectral M) (i : e * e = e) (c : Commute M e) : (minpoly ℂ (M * e)).Separable := by
  have d' : cyclic_vector_property_cartan_subalgebra_spectral (M * e) := fun W h => d W fun μ v k => sub_add_cancel v (e *ᵥ v) ▸ add_mem
    (h 0 _ (by rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, zero_smul]))
    (h μ _ (by rw [← mulVec_mulVec, mulVec_mulVec v, i, commuting_matrices_apply_commutatively c, k, mulVec_smul]))
  refine ((separable_prod_X_sub_C_iff' (f := id) (s := (M * e).finite_spectrum.toFinset)).2 fun _ _ _ _ h => h).of_dvd
    (minpoly.dvd ℂ _ (d'.ext fun μ v k => ?_))
  rw [aeval_eigenvalue_map _ _ μ v k, zero_mulVec, smul_eq_zero, or_iff_not_imp_right]
  exact fun z => (eval_prod _ _ _).trans (Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, z, k⟩)) (by simp))

theorem M_of (field_descent_valuation_3 : F.field_descent_valuation) : valuation_integrality_spectral.step_2_commutator_property := by
  intro D U y e 𝔱 B a f d sc_inv_lam_pow_c fa ⟨ker, ⟨f1, _, _, f2, _⟩, d0, _, d1⟩ le
  have σ := from_simple_lie_algebra_realization field_descent_valuation_3 sc_inv_lam_pow_c
  replace fa := eigenvalue_equiv_extended_module.1 fa
  have N := bracket_span_closure (L := D.L) (V := 𝔱) fun t m => extend_scalar_action_membership (W := U) fun b k => by
    obtain ⟨u, p, c, q, rfl⟩ := Submodule.mem_sup.1 (le m)
    rw [ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie c, mem_iff_ad_zero.1 q b k, neg_zero, add_zero]
    exact (preserved_by_extension_simple_lie_algebra_realization_2 sc_inv_lam_pow_c.1).2.1 u p b (U_subset_extended_module k)
  have sum_selected_in_T := set_Q_membership ((ker _).1.2 (ad_self_zero _))
  have khatri_rao_transpose : ∀ x, x ∈ cons_bit 𝔱 ↔ ad D.L ℂ (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat a)) *ᵥ x = 0 := fun x => ⟨map_le_map_mulVecLin (V := ⊥) (fun b m => (ad_product_commutes_with_embedding _ b).symm.trans
    ((congrArg _ ((ker b).1.1 m)).trans (map_zero _))) x, fun k => lie_algebra_galois_descent.2 fun φ => (ker _).1.2 (jac_times_prod φ k)⟩
  have transition_matrix_e7_padic_matrix_and_dense_action : ∀ t ∈ cons_bit 𝔱, ad D.L ℂ t ∈ adjoin ℂ {ad D.L ℂ (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat a))} := (span_le_iff (S := (adjoin ℂ
    {ad D.L ℂ (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat a))}).toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ))).2 fun t m => by
      change ad D.L ℂ _ ∈ adjoin ℂ _
      rw [ad_rational_lift, ad_rational_lift]
      exact Algebra.adjoin_le (S := ((adjoin ℂ {(ad D.L ℚ (cast_vec_int_to_rat a)).map (algebraMap ℚ ℂ)}).restrictScalars ℚ).comap
        (Algebra.ofId ℚ ℂ).mapMatrix) (Set.singleton_subset_iff.2 (Algebra.self_mem_adjoin_singleton ℂ _)) ((ker t).2 m)
  have l_fixes_vector_c : aeval (ad D.L ℂ (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat a))) (f.map (algebraMap ℤ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, show ad D.L ℂ (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat a)) = (Algebra.ofId ℤ ℂ).mapMatrix (ad D.L ℤ a) by
      ext i j; simp [ad, rational_to_complex_matrix_embedding, cast_vec_int_to_rat, Matrix.sum_apply, -zsmul_eq_mul]; simp only [zsmul_eq_mul], aeval_algHom_apply, f2, map_zero]
  have property_B_monotone_in_R := fun τ : ℂ ≃+* ℂ => sigma_fixes_rational_matrices τ (cast_vec_int_to_rat a)
  generalize rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat a) = A at sum_selected_in_T khatri_rao_transpose transition_matrix_e7_padic_matrix_and_dense_action l_fixes_vector_c property_B_monotone_in_R
  have dg := separable_minpoly_implies_diagonalizable (Separable.of_dvd (by
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 d1
    refine ⟨C (d : ℂ)⁻¹ * u.map (algebraMap ℤ ℂ), C (d : ℂ)⁻¹ * v.map (algebraMap ℤ ℂ), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, k,
      Polynomial.map_natCast, ← map_natCast C, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), map_one]) (minpoly.dvd ℂ _ l_fixes_vector_c))
  have ad_orthogonality : ∀ s ∈ cons_bit 𝔱, ∀ t ∈ cons_bit 𝔱, ad D.L ℂ s *ᵥ t = 0 := fun s p t q => adjoin_preserves_annihilation D.mem (transition_matrix_e7_padic_matrix_and_dense_action s p) ((khatri_rao_transpose t).1 q)
  obtain ⟨R⟩ := nonempty_invariant_subspace_claim _ D.L ℂ _ ⟨_, D.mem⟩ ad_orthogonality fun x m => (khatri_rao_transpose x).2 (by
    obtain ⟨M, -, k⟩ := dg.action_preserves_membership 0
    simp only [zero_smul, sub_zero] at k
    rw [← k x, ad_antisymmetric_simultaneous_diagonalization_lie A x, mulVec_neg, (khatri_rao_transpose _).1 (mem_ad_stabilizer_iff.1 m A sum_selected_in_T), neg_zero, mulVec_zero])
  have c : ∀ t ∈ cons_bit 𝔱, ad D.L ℂ t * e = e * ad D.L ℂ t := fun t m => ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (fa.special_perm_commutes_with_product σ (N t m) x).symm
  have eT : ∀ b, b ∈ etale_and_subring e 𝔱 ↔ e *ᵥ b = b ∧ b ∈ cons_bit 𝔱 := fun b =>
    ⟨by rintro ⟨t, m, rfl⟩; exact ⟨fa.exp_decay_factor t, e_maps_T_to_T R c m⟩, fun k => ⟨b, k.2, k.1⟩⟩
  have z : ∀ x ∈ etale_and_subring e 𝔱, (∀ i, e *ᵥ R.z i = R.z i → R.α i x = 0) → x = 0 := fun x m h => by
    obtain ⟨p, q⟩ := (eT x).1 m
    have : ad D.L ℂ x * e = 0 := matrix_eq_of_agree_on_basis R (fun t o => by rw [← mulVec_mulVec, ad_orthogonality x q _ (e_maps_T_to_T R c o), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain k | k := idempotent_eacts_on_z_as_zero_or_one R fa.id c i
      · rw [k, ((R.span_covers_top x q).2 i).1, h i k, zero_smul]
      · rw [k, mulVec_zero]
    exact fa.bracket_orthogonal_fixed_implies_zero σ p fun b k => ad_orthogonal_symmetric (by rw [← k, mulVec_mulVec, this, zero_mulVec])
  refine ⟨⟨R⟩, ⟨fun b => (eT b).trans (and_congr_right fun k => ⟨fun m s p => ad_orthogonality s ((eT s).1 p).2 b m, fun h => (khatri_rao_transpose b).2
    ((fa.multiplicative_action_instance σ (N A sum_selected_in_T) k).trans (h _ ⟨A, sum_selected_in_T, rfl⟩))⟩), fun s m => inst_mem_setOf (dg.of_exists_and_bound (transition_matrix_e7_padic_matrix_and_dense_action s ((eT s).1 m).2)) fa.id (c s ((eT s).1 m).2)⟩,
    fun b m => ((eT b).1 m).2, le_antisymm (fun b m => ⟨b, complex_span_inf.ge ⟨((eT b).1 m).2, ((eT b).1 m).1 ▸ fa.le b⟩, ((eT b).1 m).1⟩)
      (Submodule.map_mono (complex_span_inf.trans_le inf_le_left)), ?_⟩
  intro F
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun x m =>
    IsIntegral.tower_top (R := ℤ) ⟨f, f1, aeval_eq_zero_of_mem_rootSet m⟩
  have w : ∀ τ : ℂ ≃+* ℂ, is_vanishing_on_set F τ (.refl ℂ) → ∀ i, ∃ t : ℂ, τ ∘ R.z i = t • R.z i := fun τ h i => eigenvector_is_scalar_z R i fun s m => by
    have k := ((R.span_covers_top A sum_selected_in_T).2 i).1
    obtain ⟨ψ, p⟩ := adjoin_element_has_eigenvalue_map_exists (transition_matrix_e7_padic_matrix_and_dense_action s m)
    rw [p (R.α i A) _ (by
      rw [← property_B_monotone_in_R τ, ← sigma_commutes_with_ad_product, k, tensor_product_smul_compat, property_B_monotone_in_R, h _ (IntermediateField.subset_adjoin ℚ _ (f1.mem_rootSet.2 (by
        have := aeval_eigenvalue_map _ (f.map (algebraMap ℤ ℂ)) _ _ k
        rw [l_fixes_vector_c, zero_mulVec, eq_comm, smul_eq_zero] at this
        exact (eval_map_algebraMap f _).symm.trans (this.resolve_right (z_i_nonzero R i)))))]; rfl),
      smul_left_injective ℂ (z_i_nonzero R i) ((p _ _ k).symm.trans ((R.span_covers_top s m).2 i).1)]
  have g : ∀ τ : ℂ ≃+* ℂ, is_vanishing_on_set F τ (.refl ℂ) → e = e.map τ := fun τ h => by_contra fun q => by
    have k : ∀ i, e *ᵥ R.z i = 0 := fun i => (idempotent_eacts_on_z_as_zero_or_one R fa.id c i).resolve_left fun k => sigma_preserves_nonzero_lie_subalgebra_classification τ (z_i_nonzero R i) (by
      obtain ⟨t, p⟩ := w τ h i
      rw [← zero_mulVec (τ ∘ R.z i), ← fa.multidim_character_sum σ (fa.map τ fun _ _ => span_closed_under_sigma _) q, ← mulVec_mulVec, ← col_mulVec_multiplicative, k, p, mulVec_smul, k])
    obtain ⟨x, x1, c0_prime_bound⟩ := fa.ex
    refine c0_prime_bound (z x ((eT x).2 ⟨x1, (mem_T_iff_all_pi_zero R x).2 fun i => ?_⟩) fun i o => (z_i_nonzero R i (o.symm.trans (k i))).elim)
    rw [← x1, mulVec_mulVec, matrix_eq_of_agree_on_basis R (M := R.π i * e) (N := 0) (fun t o => by
      rw [← mulVec_mulVec, pi_k_annihilates_T R i (e_maps_T_to_T R c o), zero_mulVec]) (fun j => by
        rw [← mulVec_mulVec, k, mulVec_zero, zero_mulVec]), zero_mulVec]
  refine ⟨fun i j => analytic_matrix_implicit_function.fixed_by_all_equiv_implies_in_field fun τ h => (congrFun₂ (g τ h) i j).symm, fun ν ⟨m, q⟩ l => analytic_matrix_implicit_function.fixed_by_all_equiv_implies_in_field fun τ h => ?_⟩
  obtain ⟨p, o⟩ := (eT ν).1 m
  refine congrFun (sub_eq_zero.1 (z (τ ∘ ν - ν) (sub_mem ((eT _).2 ⟨by rw [g τ h, ← col_mulVec_multiplicative, p], span_closed_under_sigma τ o⟩) m) fun i k => ?_)) l
  obtain ⟨r, u⟩ := q _ (spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨_, z_i_nonzero R i, by rw [← mulVec_mulVec, k, ((R.span_covers_top ν o).2 i).1]⟩)
  obtain ⟨t, s⟩ := w τ h i
  rw [map_sub, sub_eq_zero]
  refine smul_left_injective ℂ (sigma_preserves_nonzero_lie_subalgebra_classification τ (z_i_nonzero R i)) (show _ • _ = _ • _ from ?_)
  rw [u, ← map_ratCast τ, ← u, ← tensor_product_smul_compat, ← ((R.span_covers_top ν o).2 i).1, sigma_commutes_with_ad_product, s, mulVec_smul, ((R.span_covers_top _ (span_closed_under_sigma τ o)).2 i).1, smul_comm]

end almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
