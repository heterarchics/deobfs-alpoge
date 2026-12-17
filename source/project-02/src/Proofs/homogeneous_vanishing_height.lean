import Proofs.irreducible_scheme_vanishing
import Proofs.vanishing_ideal_homogeneous
import Proofs.nullstellensatz_alg_closure
import Proofs.homogeneous_nullstellensatz

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial valuation_height_bounds_3.derivation_height_main

namespace finite_place_norm_bounds_2

variable {K : setup_hypotheses_bundle} {A : proper_integral_group_scheme K} {r n : ℕ} {c : A.chart_data_matrix_quadratic_forms (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : gluing_data_structure_derivation_height_main ρ} {G : ω.group_structure_data}
  {f : Additive (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) ≃+ G.pointed_stalk_hom hypothesis_bundle_discriminant_height_main}

theorem evaluation_vector_satisfies_good_point (hρ : abelian_function_data ρ) (hΛ : ∀ b, ω.Λ b = ∅) {cyclotomic_field_class : Type} [Field cyclotomic_field_class] [Algebra K cyclotomic_field_class]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → cyclotomic_field_class} (h_inr_eq_one : ξ o = 1) (gauge_condition : ∀ i, aeval ξ (ρ i) = 0)
    (hadj : IntermediateField.adjoin K (Set.range ξ) = ⊤)
    (xi_in_variety : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero ρ y → aeval y q = 0)) :
    ω.good_point_condition_good_points_derivations o ξ := by
  refine ⟨⟨hΛ o, h_inr_eq_one, gauge_condition⟩, hadj, fun L _ _ P q m hq h0 => ?_⟩
  obtain ⟨o', x, hx, hPx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ P
  have hxq : aeval x q = 0 := by
    refine nullstellensatz_over_alg_closure (E := hypothesis_bundle_discriminant_height_main) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      refine (xi_in_variety q m hq).1 h0 y ⟨fun h => ?_, fun i => hy _ (.inl ⟨i, rfl⟩)⟩
      simp [h] at hyo
  obtain ⟨u, -, hu⟩ := hPx.kernel_eq_image_pi_smul (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hu, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, hxq, mul_zero]

end finite_place_norm_bounds_2

open implies_opaque_from_opaque finite_place_norm_bounds_2 in
theorem height_bound_single_polynomial_holds : finite_place_norm_bounds_2 := by
  intro model_bounded_2 presentation main_result_180 holds_for_zero_special_polynomials_evaluation invariant_2 K _ A r c s e hs kernel_nonzero h_main_bound_4 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := existence_of_polynomial_model model_bounded_2 presentation c
  have hirr := empty_set_implies main_result_180 hρ hΛ hf
  obtain ⟨cyclotomic_field_class, _, _, o, ξ, h_inr_eq_one, gauge_condition, hadj, hξ⟩ := surj_units_and_elements (E := hypothesis_bundle_discriminant_height_main) hρ hirr
  have xi_in_variety : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero ρ y → aeval y q = 0) :=
    fun q m hq => homogeneous_vanishing_equivalence hρ hirr h_inr_eq_one hξ hq
  have hgen := evaluation_vector_satisfies_good_point (ω := ω) hρ hΛ h_inr_eq_one gauge_condition hadj xi_in_variety
  have co_intertwining := existence_iff_vanishing hρ hΛ hf
  have h_aeval_ne_zero_14 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := kernel_nonzero
    exact fun h => hsy ((xi_in_variety s e hs).1 h y ((co_intertwining y).1 ⟨P, hy⟩))
  have h_hermite_conditions : ω.hermite_reduction_conditions ξ s := fun b _ hb => radical_ideal_from_homogeneous_divisibility hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := h_main_bound_4 g m hg (fun P y hy hsy => hgs y ((co_intertwining y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy h_rxj_in_o => by obtain ⟨P, hP⟩ := (co_intertwining y).2 hy; exact ht P y hP h_rxj_in_o⟩
  have h_special_poly_eval := holds_for_zero_special_polynomials_evaluation K r (Fin n) ρ hρ ω G span closed cyclotomic_field_class o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), h_aeval_ne_zero_14⟩
  obtain ⟨q, m, A₀, B₀, hq, h_aeval_eq_q, h⟩ := invariant_2 K r (Fin n) ρ hρ ω G span closed cyclotomic_field_class o ξ hgen s e hs h_hermite_conditions h_special_poly_eval ε hε
  obtain ⟨Z, morphism_evaluation_at_points, h_quadratic_eq⟩ := (main_result_180 K A r c).1 q m hq
  refine ⟨Z, B₀, morphism_evaluation_at_points, fun h_mem_z_2 => h_aeval_eq_q ((xi_in_variety q m hq).2 fun y hy => ?_), fun F _ exp_upper_bound P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (co_intertwining y).2 hy
    exact (h_quadratic_eq P y hP).1 (h_mem_z_2 ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion exp_upper_bound).toRingHom.toAlgebra
  haveI : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F hypothesis_bundle_discriminant_height_main z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimage_indices f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimage_iff_x, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_preimage_iff_x f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (h_quadratic_eq _ _ ((hf _ _).1 (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _))).2 (hPb ())
  · rw [omega_vanishing hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end abelian_variety_computability
