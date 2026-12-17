import Proofs.diophantine_implication_chains
import Proofs.lifted_relations_transfer
import Proofs.universal_hom_poly_system
import Proofs.alg_closed_specialization
set_option autoImplicit false

namespace ideal_saturation_main_theorems.D
open MvPolynomial ideal_saturation_main_theorems.B

theorem field_torsion_bound.factorization_into_roots {A Q Z : Type} [CommRing A] [CommRing Q] [CommRing Z] (α : A →+* Q) (β : A →+* Z) (hk : ∀ g, α g = 0 → β g = 0) :
    ∃ (B : Subring Q) (s : B →+* Z), ∀ g, ∃ h : α g ∈ B, s ⟨_, h⟩ = β g :=
  ⟨α.range, α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective ⟨β, fun g m => hk g (congrArg Subtype.val m)⟩, fun g => ⟨⟨g, rfl⟩,
    α.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv α.rangeRestrict_surjective) _ g⟩⟩

theorem field_torsion_bound.implies_loc {E ι : Type} [Field E] [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤) {T : Set E}
    (param_power : T.Finite) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (y' : ι → K), weight_data_structure_analytic_structural_axioms y y' → aeval y' u ≠ 0 →
      ∃ (A : Subring E) (φ : A →+* K), T ⊆ A ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : aeval y P ∈ A, φ ⟨_, h⟩ = aeval y' P := by
  have := param_power.fintype
  obtain ⟨u, a, u0, ha⟩ := iterate_growth_properties.den top (Subtype.val : T → E)
  refine ⟨u, u0, fun K _ _ y' s n => ?_⟩
  obtain ⟨Y, covering_property_fast_growing_bounds_algebraic, rfl⟩ : ∃ Y : Option ι → E, aeval y u * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y u)⁻¹ y, mul_inv_cancel₀ u0, rfl⟩
  obtain ⟨Y', eigenvalue_condition_pullback, rfl⟩ : ∃ Y : Option ι → K, aeval y' u * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' u)⁻¹ y', mul_inv_cancel₀ n, rfl⟩
  obtain ⟨A, φ, h⟩ := field_torsion_bound.factorization_into_roots (aeval Y : _ →ₐ[ℚ] E).toRingHom (aeval Y' : _ →ₐ[ℚ] K).toRingHom (iterate_growth_properties.implies_loc u s covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback)
  refine ⟨A, φ, fun z m => ?_, fun P => ?_⟩
  · have : aeval Y (rename some (a ⟨z, m⟩) * X none) ∈ A := (h _).1
    rwa [map_mul, aeval_rename, aeval_X, ← ha, mul_assoc, covering_property_fast_growing_bounds_algebraic, mul_one] at this
  · rw [← aeval_rename, ← aeval_rename]
    exact h _

theorem field_torsion_bound.finite_set_witnesses_P {E ι κ : Type} [Field E] [CharZero E] [Finite κ] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤)
    (z : κ → AlgebraicClosure E) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K L : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L]
      (f : K →+* L) (y' : ι → K), weight_data_structure_analytic_structural_axioms y y' → aeval y' u ≠ 0 → ∃ (A : Subring (AlgebraicClosure E)) (ψ : A →+* L), (∀ i, z i ∈ A) ∧
        ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap E (AlgebraicClosure E) (aeval y P) ∈ A, ψ ⟨_, h⟩ = f (aeval y' P) := by
  obtain ⟨T, param_power, hT⟩ := alg_closed_specialization_extension.spec z
  obtain ⟨u, u0, h⟩ := field_torsion_bound.implies_loc top param_power
  refine ⟨u, u0, fun K L _ _ _ _ f y' s n => ?_⟩
  obtain ⟨A, φ, a, b⟩ := h K y' s n
  obtain ⟨w, hw⟩ := hT A A.subtype A.subtype_injective (fun t m => ⟨⟨t, a m⟩, rfl⟩) L (f.comp φ)
  obtain ⟨B, ψ, c⟩ := field_torsion_bound.factorization_into_roots (eval₂Hom ((algebraMap E (AlgebraicClosure E)).comp A.subtype) z) (eval₂Hom (f.comp φ) w) hw
  refine ⟨B, ψ, fun i => ?_, fun P => ?_⟩
  · have := (c (X i)).1
    rwa [eval₂Hom_X'] at this
  · obtain ⟨m, e⟩ := b P
    have := c (C ⟨_, m⟩)
    rw [eval₂Hom_C, eval₂Hom_C] at this
    exact this.imp fun _ t => t.trans (congrArg f e)

theorem field_torsion_bound.swap_sum_components {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L) (v : ι → K) :
    (aeval fun a => f (v a) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom = f.comp (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom :=
  ringHom_ext' (Subsingleton.elim _ _) fun a => by simp

theorem main_result_45 : extended_hypotheses_bundle → specialization_nonvanishing_condition := by
  intro o N n d E J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw nested_aeval_evaluation_map tr rel_iff_char_equiv
  obtain ⟨t, χ, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := o.exists_derivation_on_quotient_by_principal_ideal n p _ R' _ tr rel_iff_char_equiv
  obtain ⟨T, param_power, hT⟩ := o.uniform_spec_transfer N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) nested_aeval_evaluation_map t1 bound_on_bind_one_pow_height_bound_parameters
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := param_power.to_subtype
  obtain ⟨v, ratio_le_sum_cross⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, u0, h⟩ := field_torsion_bound.finite_set_witnesses_P (κ := Fin p ⊕ Option T) top (Sum.elim (fun a => algebraMap E _ (τ a)) fun a => a.elim v Subtype.val)
  refine ⟨u, χ, u0, fun F _ _ y' hy' n0 ⟨_, R, _, _, x₁, g1, g_at_base, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, image_in_domain, hP⟩ := h F (AlgebraicClosure F) (algebraMap F _) y' hy' (left_ne_zero_of_mul n0)
  obtain ⟨μ, ν, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := state_sequence_bound.ring_homomorphism_extension_universal_homogeneous_polynomial_system (algebraMap E (AlgebraicClosure E)) (algebraMap F (AlgebraicClosure F)) ψ hw
    (right_ne_zero_of_mul n0) (fun a => image_in_domain (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, det_valuation⟩, up⟩ := (o.valuation_divisibility_axioms N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 _ (algebraMap F (AlgebraicClosure F))
  have eta2_over_eta3_cubed := (up R₂ j g2 det_valuation).1
  have bounded_height_and_index_main_implication : span_2 ψ (span_2 μ G) = span_2 (algebraMap F (AlgebraicClosure F)) (ef G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have nonzero_weight_existence_main_implication_chains_2 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) phi_preserves_sum_condition)
  obtain ⟨t', box_power, box_scalar_multiple⟩ := hT A (span_2 μ G) (map ν χ) _ R₂ ψ _ (fun z m => image_in_domain (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) nonzero_weight_existence_main_implication_chains_2 (bounded_height_and_index_main_implication.symm ▸ eta2_over_eta3_cubed)
  have card_le_two_pow_threshold : map ψ (map ν χ) ≠ 0 := ne_zero_iff.2 ⟨β, by
    rw [← nonzero_weight_existence_main_implication_chains_2, coeff_map] at ratio_le_sum_cross
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, image_in_domain (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext ratio_le_sum_cross)).trans (map_one ψ)))⟩
  rw [map_map, bounded_rational_projection_from_linear_map.trans (field_torsion_bound.swap_sum_components _ _), ← map_map] at box_scalar_multiple card_le_two_pow_threshold
  have d_dx2 : bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (saturation_2 (gen (span_2 (algebraMap F (AlgebraicClosure F)) (ef G y')))) (j ∘ x₁) := ⟨eta2_over_eta3_cubed.1.2, eta2_over_eta3_cubed.2⟩
  rw [((o.gen N F _ (ef G y')).2.2.2 _ _).1, (o.field N F _ _).2.1] at d_dx2
  exact ⟨fun z => card_le_two_pow_threshold ((congrArg _ z).trans (map_zero _)), R₂, inferInstance, inferInstance, _, t', d_dx2, det_valuation.2.2.trans g_at_base, box_power, box_scalar_multiple⟩

end ideal_saturation_main_theorems.D
