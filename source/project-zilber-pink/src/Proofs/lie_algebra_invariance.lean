import Proofs.matrix_solution_lift
import Proofs.lie_field_embedding

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_pseudoinverse_matrix_approx
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix tower_exp_and_integral_bounds IntermediateField Module
open almost_complex_lattice_automorphic.Top.U hiding theta_function_properties_trace_identities_and_valuation_bounds
open almost_complex_lattice_automorphic.W (integrality_conditions_main irreducibility_and_nonzero)
variable {F G : Sc} {R n m : ℕ} {D H : data_bundle_almost_complex_lattice_automorphic}

theorem product_property_transfer (h : separable_property F G) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (field_descent_valuation_3 : almost_complex_lattice_automorphic.F.field_descent_valuation) (sp : transfer_structure_congruence.step_2_commutator_property) (li : bounded_coefficient_growth F) (at_5 : separable_element F) (nat_literal_bound : bounded_fiber_count_basis_existence_decomposition F) (sub : integral_basis_change F) :
    universal_U_decomposition G := fun D c 𝔱 U R b r => by
  have g := h.1
  have s := (property_iff.1 b.1).1.mono (r_le_f_r g R)
  have u := (nat_literal_bound.1 D c 𝔱 R b).1 U r
  obtain ⟨H, φ, inj, hom, la, z⟩ := Top.special_element_embedding.existence_of_integer_embedding le_H_plus_one_times_pi sp r.1.1 ((field_descent_valuation_3 D U c).2 r.1).2.1
  have iq := Top.special_element_embedding.mulvec_injective_trivial_kernel inj
  have e : U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (Top.special_element_embedding.submodule_eq_image_of_mul_vec la).trans (Submodule.map_top _)
  have hq := Top.special_element_embedding.ad_int_to_ring_transfer_special_element_embedding hom ℚ
  rw [← Top.special_element_embedding.algebra_map_int_to_real] at z
  obtain ⟨H', β, β', ψ, bound_iterated, -, -, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold⟩ := sub D H _ (φ.map Int.cast) c s (rank_in_subset iq) hq (e ▸ u) (b.2.2.2.mono (r_le_f_r g R)) z
  rw [← e] at h_bound_le_threshold
  have i : Function.Injective (ψ.map (Int.cast : ℤ → ℚ)).mulVec := fun x y q => by
    rw [p_adic_quotient_comp, ← mulVec_mulVec, ← mulVec_mulVec] at q
    simpa [card_le_two_pow_T] using congrArg (β' *ᵥ ·) (LinearMap.ker_eq_bot.1 iq q)
  have w : ψ.map (Int.cast : ℤ → ℝ) = map_to_real_x (φ.map Int.cast) * map_to_real_x β := by rw [← rat_det_mul, ← p_adic_quotient_comp]; exact (Top.special_element_embedding.algebra_map_int_to_real ψ).symm
  have Λ := valuation_frobenius_approximation.nilpotent_commutator_results.comap_mulvec_preserves_structure le_H_plus_one_times_pi field_descent_valuation_3 sp b.2.1 r (φ := ψ) (fun x y q => transfer_structure_congruence.embedding_injective_transfer_structure_congruence (i ((transfer_structure_congruence.embedding_mul_vec ψ x).symm.trans
      ((congrArg cast_vec_int_to_rat q).trans (transfer_structure_congruence.embedding_mul_vec ψ y))))) (fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int (by
    have a := fun {n} (L : structure_alt_jac n) x => show (ad L ℤ x).map (Int.castRingHom ℚ) = ad L ℚ _ from zmod_two.map_ad_map (c := L.c) _ x
    simp only [Matrix.map_mul, a, map_submodule_by_linear]
    rw [show ψ.map (Int.castRingHom ℚ) = _ from p_adic_quotient_comp, Matrix.mul_assoc, bound_iterated.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]))
    h_bound_le_threshold (by rw [w, ← mulVec_mulVec, ← Matrix.mul_assoc, show map_to_real_x β *ᵥ _ = _ from block_matrix_assembly]; exact (congrArg (· * map_to_real_x β) z).trans (Matrix.zero_mul _))
  obtain ⟨s1, s2⟩ := property_iff.1 le_two_pow_T
  refine ⟨H', _, ψ, _, Λ, diag_bound_mono (h.iterate_le_g_r R 2) le_two_pow_T, bounded_sum_inductive.mono (h.iterate_le_g_r R 3) fun x q => ?_, poly_struct_invariance.mono (h.iterate_le_g_r R 2), fun k => denominator_monotone (height_sub_basis_existence_decomposition g (f_preserves_bound g s1.1)
    (b.2.2.2.mono (up g R 0 3) k) (matrix_vec_mult_preserves_integer_entries g s1.1 ((Fintype.card_fin _).trans_le s1.2.1) (poly_struct_invariance.map (Int.castRingHom ℝ)) s2 k)) (h.iterate_le_g_r R 4)⟩
  obtain ⟨y, one_le_y_x, y2⟩ := (Submodule.span_le (p := Submodule.map (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin (Submodule.span ℚ
    {x ∈ 𝔱.comap (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin | vector_weight_support (F (F (F R))) x}))).2 (fun v a => by
      obtain ⟨y, one_le_y_x, rfl⟩ := Λ.tor.ge a.1
      exact ⟨y, Submodule.subset_span ⟨one_le_y_x, relation_B_unique li s1.1 s1.2.1 i (poly_struct_invariance.map (Int.castRingHom ℚ)) a.2⟩, rfl⟩)
    (((at_5 D _ U 𝔱 s).2.2.2 u).1 (b.2.2.1.mono (r_le_f_r g R)) (Λ.tor.le ⟨x, q, rfl⟩))
  exact i y2 ▸ one_le_y_x

end fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_pseudoinverse_matrix_approx
