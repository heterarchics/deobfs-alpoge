import Proofs.chart_height_diophantine
import Proofs.ramification_galois_descent
import Proofs.specialization_transcendence
import Proofs.good_points_derivations
import Proofs.poly_eval_and_good_basis
import Proofs.nullstellensatz_alg_closure

namespace abelian_variety_computability.torque_structure.root_existence_number_field

open valuation_height_bounds_3.derivation_height_main MvPolynomial

theorem specializes_to_closed_has_generic_point (divisibility_closure_existence : divisibility_closure_condition) {K : setup_hypotheses_bundle} [NumberField K] {r n : ℕ}
    {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} (hρ : abelian_function_data ρ) {ω : gluing_data_structure_derivation_height_main ρ} (H : ω.group_structure_data)
    (span : ω.basis_decomposition_data) (closed : ω.ring_like_structure_on_relation) (gauss_valuation_on_polynomials : ∀ m : ℕ, m ≠ 0 → ∀ p : H.pointed_stalk_hom hypothesis_bundle_discriminant_height_main, ∃ q, m • q = p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), ω.good_point_condition_good_points_derivations o ζ := by
  classical
  have : IsAlgClosure K hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : number_field_setup := ⟨K, r, Fin n, ρ, hρ, ω, H, span, closed, hypothesis_bundle_discriminant_height_main⟩
  obtain ⟨H₀, hc⟩ := divisibility_closure_existence S ⊤ fun _ _ => trivial
  obtain ⟨N, hN, h_subgroup_index⟩ := number_field_setup.admissible_pair_transcendence_setup.subgroup_index_finite_torsion S hc
  obtain ⟨-, -, -, K₀, _, _, _, _, Z, ⟨o, ξ, opaque_X_property_from_group_data, morphism_evaluation_at_points, -⟩, hloc⟩ := hc
  have cubic_diophantine_bound_for_helper_fn : ∀ p : S.G.pointed_stalk_hom S.E, Z.zero_preserving_map S.E p := fun p => by
    obtain ⟨q, rfl⟩ := gauss_valuation_on_polynomials N hN p
    change N • q ∈ S.lifted_data_construction Z
    rw [hloc]
    exact h_subgroup_index q trivial
  let L := IntermediateField.adjoin K (Set.range ξ)
  let ζ : Fin (r + 1) → L := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have complex_sign_to_zmod2 : ∀ q : MvPolynomial (Fin (r + 1)) K, aeval ξ q = L.val (aeval ζ q) := fun q =>
    derivation_extension_and_dependence.aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings L.val ζ q
  refine ⟨L, inferInstance, inferInstance, o, ζ, ⟨opaque_X_property_from_group_data.1, Subtype.ext opaque_X_property_from_group_data.2.1, fun i => ?_⟩, ?_, ?_⟩
  · exact L.val.injective (show L.val (aeval ζ (ρ i)) = L.val 0 by rw [map_zero, ← complex_sign_to_zmod2]; exact opaque_X_property_from_group_data.2.2 i)
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  intro L' _ _ P q m hq h0
  have xi_in_variety : aeval ξ q = 0 := by rw [complex_sign_to_zmod2, h0, map_zero]
  have hE : ∀ p : S.G.pointed_stalk_hom S.E, aeval p.1.rep q = 0 := by
    intro p
    have h_q_exists_10 := cubic_diophantine_bound_for_helper_fn p (q.map (algebraMap K hypothesis_bundle_discriminant_height_main)) m (hq.map _) (by
      obtain ⟨u, -, hu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul morphism_evaluation_at_points (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation Z)
      rw [hu, derivation_extension_and_dependence.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hq.map _), aeval_map_algebraMap, xi_in_variety, mul_zero])
    rwa [aeval_map_algebraMap] at h_q_exists_10
  obtain ⟨o', x, hx, hPx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ P
  have hxq : aeval x q = 0 := by
    refine finite_place_norm_bounds_2.nullstellensatz_over_alg_closure (E := hypothesis_bundle_discriminant_height_main) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      obtain ⟨p, hp⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ (fun i => hy _ (.inl ⟨i, rfl⟩))
        ⟨o', hx.1, by rw [hyo]; exact one_ne_zero⟩
      obtain ⟨u, hu0, hu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hp (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p)
      have := hE p
      rw [hu, derivation_extension_and_dependence.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hu0)
  obtain ⟨u, -, hu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hPx (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hu, derivation_extension_and_dependence.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, hxq, mul_zero]

end abelian_variety_computability.torque_structure.root_existence_number_field
