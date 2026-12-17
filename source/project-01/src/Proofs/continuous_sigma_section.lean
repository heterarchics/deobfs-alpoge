import Proofs.valuation_subring_homogeneous
import Proofs.gl_lift_valuation_cover
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace derivation_frame_existence.primcodable_structure

theorem full_hypotheses_continuous_sigma_section : closure_under_arithmetic → subst_operational_identities → compatible_shift_sequences → bounded_height_finite_set_computable_height_bounds_4 → computable_height_bound_exists_computable_height_bounds_4 → integral_finite_representative_set := by
  classical
  rintro pair_eliminate pointwise_subset_of_family_eq ex no ⟨G, cG, H⟩
  refine ⟨fun σ => G σ + σ * σ + 4, ((pair_eliminate _ _).2 ((pair_eliminate _ _).2 cG ((pair_eliminate (fun σ => σ) fun σ => σ).2 Computable.id
    Computable.id).2.1).1 (Computable.const 4)).1, fun n d d3 K _ _ S => ?_⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have c1 : 1 ≤ computable_cond S := gl_lift_valuation_cover.lam_ge_1 S
  have r2 : (1 : ℝ) ≤ 2 * finrank ℚ K := by exact_mod_cast (by omega : 1 ≤ 2 * finrank ℚ K)
  obtain ⟨T₀, t1, t2⟩ := no K ((2 * finrank ℚ K) ^ G (n + d) * computable_cond S) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r2) c1)
  choose! g hg using H n d d3 K S
  obtain ⟨T, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en⟩ := gl_lift_valuation_cover.existence_of_torsion_point (fun F => F.IsHomogeneous d ∧ nondegenerate_polynomial F)
    (fun F => gl_lift_valuation_cover.F_b_relation d (subst (g F).val (map (algebraMap _ K) F))) (Fintype.piFinset fun _ => T₀)
    fun F hF => Fintype.mem_piFinset.2 fun w => t2 _ (hg F hF.1 hF.2 _)
  refine ⟨T, le_trans ?_ (gl_lift_valuation_cover.homogeneous_independent_count_bound n d _ _ _ _ r1 (zero_le_one.trans c1) t1), fun F h1 h2 => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at bound_on_bind_one_pow_height_bound_parameters
    exact Nat.cast_le.2 bound_on_bind_one_pow_height_bound_parameters
  obtain ⟨F₀, m, ⟨h3, h4⟩, e⟩ := symplectic_action_implies_matrix_en F ⟨h1, h2⟩
  have e1 := gl_lift_valuation_cover.homogeneous_poly_determined_by_coeff ((pointwise_subset_of_family_eq n K _).2.2.1 _ d (h3.map _)) ((pointwise_subset_of_family_eq n K _).2.2.1 _ d (h1.map _)) e
  have e2 : subst (g F₀ * (g F)⁻¹).val (map (algebraMap _ K) F₀) = map (algebraMap _ K) F := by
    rw [Units.val_mul, ← (pointwise_subset_of_family_eq n K _).2.1, e1, (pointwise_subset_of_family_eq n K _).2.1, (g F).mul_inv, (pointwise_subset_of_family_eq n K _).1]
  have gt_implies_trivial_gt : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))),
      ∀ P : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), nondegenerate_polynomial P →
        ramification_condition_ramification_uniformization (v.valuation K).valuationSubring (map (algebraMap _ K) P) := fun v ratio_le_sum_cross P hP => by
    obtain ⟨f, hf⟩ := gl_lift_valuation_cover.option_to_mv_poly _ v ratio_le_sum_cross
    exact ⟨map f P, by rw [map_map, hf], ((pointwise_subset_of_family_eq n _ P).2.2.2.2.2.1 _ f).2.2.2.2 hP⟩
  have en := fun v ratio_le_sum_cross => ex n d K _ _ (g F₀ * (g F)⁻¹) d3 (h3.map _) (gt_implies_trivial_gt v ratio_le_sum_cross F₀ h4) (by
    rw [e2]
    exact gt_implies_trivial_gt v ratio_le_sum_cross F h2)
  have inj : Function.Injective (algebraMap ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) K) := Subtype.val_injective
  obtain ⟨γ, hγ⟩ := gl_lift_valuation_cover.gl_matrix_lift_through_ring_hom _ inj (g F₀ * (g F)⁻¹) fun i j =>
    ⟨gl_lift_valuation_cover.alg_closure_surj_onto_alg_elem _ _ fun v ratio_le_sum_cross => (en v ratio_le_sum_cross i j).1, gl_lift_valuation_cover.alg_closure_surj_onto_alg_elem _ _ fun v ratio_le_sum_cross => (en v ratio_le_sum_cross i j).2⟩
  refine ⟨F₀, m, γ, map_injective _ inj ?_⟩
  rw [((pointwise_subset_of_family_eq n _ F₀).2.2.2.2.2.1 K _).1, hγ, e2]

end derivation_frame_existence.primcodable_structure
