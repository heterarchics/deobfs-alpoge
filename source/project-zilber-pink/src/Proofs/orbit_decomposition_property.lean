import Proofs.orbit_decomposition_hypotheses
import Proofs.lie_algebra_derived_set

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.lie_subalgebra_derived_set_decompositions
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A

theorem orbit_decomposition_property_holds : H.orbit_decomposition_property_main_hypothesis_properties := fun D U y h => by
  obtain ⟨m, L', φ, ψ, hm, -, mU, combined_map_normalized_theta_component, psi_natAdd_succ_eq, combined_map_second_block, -⟩ := sublattice_embedding_existence (E := ⊥) (lie_sub_of_sub (derived_set_satisfies_predicate h).2.1)
  have inj : Function.Injective (complex_exponential_at_rational φ).mulVec := Function.LeftInverse.injective combined_map_normalized_theta_component
  have q : map_to_real_x (φ.map (Int.cast : ℤ → ℚ)) = delta_to_real_matrix φ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ir : Function.Injective (delta_to_real_matrix φ).mulVec := fun x y e => real_embed_injective (inj ((int_matrix_mul_real_compat_complex φ x).symm.trans ((congrArg unit_conjugate e).trans (int_matrix_mul_real_compat_complex φ y))))
  have hr : ∀ x, delta_to_real_matrix φ * ad L' ℝ x = ad D.L ℝ (delta_to_real_matrix φ *ᵥ x) * delta_to_real_matrix φ := fun x => ext_iff_mulVec.2 fun y => real_embed_injective (by
    simp only [← mulVec_mulVec, real_embed_preserves_ad, int_matrix_mul_real_compat_complex, hm])
  have uniform_exponent_for_power_equality_in_number_fields : ∀ x, x ∈ real_span_lie (D.shift_deriv U) ↔ ∃ u, delta_to_real_matrix φ *ᵥ u = x := fun x => ⟨fun a => (exp_action_on_X ((combined_map_second_block matrix_conjugate _).trans (congrArg ψ (s_fixes_real x)))).imp fun y e =>
    real_embed_injective (by rw [int_matrix_mul_real_compat_complex, e, psi_natAdd_succ_eq _ (maps_into_submodule.2 a)]), fun ⟨y, e⟩ => maps_into_submodule.1 (by rw [← e, int_matrix_mul_real_compat_complex]; exact mU _)⟩
  have l := real_span_mono.2 (derived_set_subset_original h)
  obtain ⟨b, i, j⟩ := decomposition_via_derived_set h h.2.2
  obtain ⟨J', rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields b).1 i
  obtain ⟨p, e⟩ := matrix_lie_algebra_image_characterization (J' := J') h.1 ir hr (ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mem_span_iff_ad_zero.1 (real_span_inf.le j).2 _ (l ((uniform_exponent_for_power_equality_in_number_fields _).2 ⟨v, rfl⟩)), neg_zero, zero_mulVec])
    (fun x a => ir ((faithfulness_of_adjoint_on_derived_set h ((uniform_exponent_for_power_equality_in_number_fields _).2 ⟨x, rfl⟩) fun w c => by
      obtain ⟨w, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields w).1 c
      rw [mulVec_mulVec, ← hr, a, Matrix.mul_zero, zero_mulVec]).trans (mulVec_zero _).symm)) uniform_exponent_for_power_equality_in_number_fields l h.2.2 ad_action_in_span
  have t : real_span_lie (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) = real_span_lie (D.shift_deriv U) := by
    rw [← Submodule.map_top, span_map_eq_map_span, q]
    exact Submodule.ext fun x => ⟨fun ⟨u, _, e⟩ => (uniform_exponent_for_power_equality_in_number_fields x).2 ⟨u, e⟩, fun a => ((uniform_exponent_for_power_equality_in_number_fields x).1 a).imp fun u e => ⟨mem_real_span_top, e⟩⟩
  refine ⟨⟨m, L', J', p⟩, φ.map Int.cast, (LinearMap.finrank_range_of_inj (f := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) fun x y e => map_q_matrix_injective (inj
    ((mul_integral_extension_automorphism_4 φ x).symm.trans ((congrArg le_pow_base_bound e).trans (mul_integral_extension_automorphism_4 φ y))))).trans (Module.finrank_fin_fun ℚ), fun x => ext_iff_mulVec.2 fun y =>
      map_q_matrix_injective (by simp only [← mulVec_mulVec, rational_ad_mul_compat_complex, mul_integral_extension_automorphism_4 φ, hm]), le_antisymm (real_span_mono.1 t.le) (real_span_mono.1 t.ge), ?_, ?_⟩ <;> rw [q]
  exacts [j, e]
end diophantine_approximation_bounds_7.lie_subalgebra_derived_set_decompositions
