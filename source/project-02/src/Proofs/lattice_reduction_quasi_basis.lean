import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem lattice_reduction_implies_quasi_basis_conditions : prop_implies_lattice_reduction_valuation_main_results_11 := by
  intro hc hD k F _ _ _ _ X hg Q
  have hM := hc.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hc.multiplicative_to_additive_valuation
  have hC := hc.trivial_on_base
  have hV := hc.val_residue_approx
  have ring_hom_to_complex_injective : Function.Injective Q.j := Q.j.toRingHom.injective
  have nonsingular_implies_nonzero_entry : ∀ f : F, f ≠ 0 → Q.j f ≠ 0 := fun f hf h => hf (ring_hom_to_complex_injective (h.trans (map_zero Q.j).symm))
  have gen_frame_properties : ∀ P' P, Q.weighted_homogeneous_support_condition P' P → Q.Y.K P' = X.K P ∧ ¬Q.list_not_in_image P' ∧
      ∀ f, P.upper_tail_sup 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f) := by
    intro P' P hab
    have hab' : ∀ f, P'.to_fin_conversion (Q.j f) = P.to_fin_conversion f := hab
    have hz := P.valuation_uniformizer_val hc.h_val_surjective
    have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hc.h_val_surjective
    have hz' : P'.to_fin_conversion (Q.j P.frame_K_of_other_place) = 1 := (hab' _).trans hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hc.frame_k_formula _ _ Q.Y P' _ hz', Q.frame.2, hab', hc.frame_k_formula k F X P _ hz]
    · intro hm
      have hm' : ∀ f, P'.upper_tail_sup 0 (Q.j f) := hm
      have h1 := hm' P.frame_K_of_other_place⁻¹
      have h2 : P'.to_fin_conversion (Q.j P.frame_K_of_other_place⁻¹) = -1 := by rw [hab', P.valuation_inv_negates hM norm_nonneg_z, hz]
      rcases h1 with h1 | h1
      · exact nonsingular_implies_nonzero_entry _ (inv_ne_zero norm_nonneg_z) h1
      · omega
    · intro f hf
      apply P'.val_one_eq hM hA hC hV
      have h1 := P.val_residue_exists hV hf
      have he : Q.j f - algebraMap Q.Φ Q.G (algebraMap k Q.Φ (P.val f)) =
          Q.j (f - algebraMap k F (P.val f)) := by
        rw [map_sub, AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G]
      rw [he]
      rcases h1 with h1 | h1
      · left; rw [h1, map_zero]
      · right; rw [hab']; exact h1
  have submodule_morphism_zero_2 : ∀ P', Q.list_not_in_image P' → ∀ f, P'.to_fin_conversion (Q.j f) = 0 := by
    intro P' hm f
    have hm' : ∀ f, P'.upper_tail_sup 0 (Q.j f) := hm
    by_cases hf : f = 0
    · rw [hf, map_zero, P'.valuation_alt_zero_maps_to_zero]
    · have h1 := (P'.iff_le_valuation (nonsingular_implies_nonzero_entry f hf)).1 (hm' f)
      have h2 := (P'.iff_le_valuation (nonsingular_implies_nonzero_entry _ (inv_ne_zero hf))).1 (hm' f⁻¹)
      rw [map_inv₀, P'.valuation_inv_negates hM (nonsingular_implies_nonzero_entry f hf)] at h2
      omega
  have h_nonneg_density : ∀ P', Q.list_not_in_image P' → 0 ≤ Q.Y.K P' := by
    intro P' hm
    have hm' : ∀ f, P'.upper_tail_sup 0 (Q.j f) := hm
    have hz := P'.valuation_uniformizer_val hc.h_val_surjective
    have hDz := Frame.frame_derivative_nonzero_at_root_reduced_basis_valuation hC hc.exists_derivation_unit hc.derivation_scaling_value Q.Y P' hz
    have hx : P'.upper_tail_sup 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    have h1 := ((hD Q.Φ Q.G Q.Y P' _ hz).2 Q.Y.x hx).1 1
    have h2 : ((Q.Y.D P'.frame_K_of_other_place)⁻¹ • Q.Y.D)^[1] Q.Y.x = (Q.Y.D P'.frame_K_of_other_place)⁻¹ := by
      rw [Function.iterate_one, Derivation.smul_apply, Q.Y.hD, smul_eq_mul, mul_one]
    rw [h2, P'.iff_le_valuation (inv_ne_zero hDz), P'.valuation_inv_negates hM hDz] at h1
    rw [hc.frame_k_formula _ _ Q.Y P' _ hz]
    omega
  obtain ⟨up, bound_monotone_exponent⟩ : ∃ up : valuation_subring_data_reduced_basis_valuation k F → valuation_subring_data_reduced_basis_valuation Q.Φ Q.G, ∀ P, Q.weighted_homogeneous_support_condition (up P) P :=
    ⟨fun P => Classical.choose (Q.above P).exists, fun P => Classical.choose_spec (Q.above P).exists⟩
  have up_computation_formula : ∀ P P', Q.weighted_homogeneous_support_condition P' P → P' = up P := fun P P' h => (Q.above P).unique h (bound_monotone_exponent P)
  have radius_compat : ∀ P' P₁ P₂, Q.weighted_homogeneous_support_condition P' P₁ → Q.weighted_homogeneous_support_condition P' P₂ → P₁ = P₂ := by
    intro P' P₁ P₂ h₁ h₂
    have h₁' : ∀ f, P'.to_fin_conversion (Q.j f) = P₁.to_fin_conversion f := h₁
    have h₂' : ∀ f, P'.to_fin_conversion (Q.j f) = P₂.to_fin_conversion f := h₂
    apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
    ext f
    rw [hc.valuation_ring_char k F P₁ f, hc.valuation_ring_char k F P₂ f]
    unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
    rw [← h₁' f, ← h₂' f]
  have h_sqfree_val_density_zero : ∀ P', Q.list_not_in_image P' → Q.Y.K P' = 0 := by
    have total_coeff_degree : Q.Y.K.degree_2 = X.K.degree_2 := by
      rw [hc.rank_formula_3 _ _ Q.Y, hc.rank_formula_3 k F X, Q.v_rank_eq_g]
    have hsplit := Finset.sum_filter_add_sum_filter_not Q.Y.K.support (fun P' => ∃ P, Q.weighted_homogeneous_support_condition P' P)
      (fun P' => Q.Y.K P')
    have h_zero_locus_prop : Q.Y.K.support.filter (fun P' => ∃ P, Q.weighted_homogeneous_support_condition P' P) = X.K.support.image up := by
      ext P'
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · rintro ⟨h0, P, hP⟩
        refine ⟨P, ?_, (up_computation_formula P P' hP).symm⟩
        rwa [← (gen_frame_properties P' P hP).1]
      · rintro ⟨P, hP, rfl⟩
        exact ⟨by rwa [(gen_frame_properties _ P (bound_monotone_exponent P)).1], P, bound_monotone_exponent P⟩
    have h_diff_at_zero_2 : X.K.degree_2 = ∑ P ∈ X.K.support, X.K P := rfl
    have h_d_le_ypow : Q.Y.K.degree_2 = ∑ P' ∈ Q.Y.K.support, Q.Y.K P' := rfl
    have hsum : ∑ P' ∈ X.K.support.image up, Q.Y.K P' = X.K.degree_2 := by
      rw [Finset.sum_image (fun P₁ _ P₂ _ h => radius_compat _ P₁ P₂ (bound_monotone_exponent P₁) (by rw [h]; exact bound_monotone_exponent P₂)), h_diff_at_zero_2]
      exact Finset.sum_congr rfl fun P _ => (gen_frame_properties _ P (bound_monotone_exponent P)).1
    have h_prod_bound : ∑ P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.weighted_homogeneous_support_condition P' P), Q.Y.K P' = 0 := by
      rw [h_zero_locus_prop, hsum] at hsplit
      linarith
    have hnn : ∀ x ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.weighted_homogeneous_support_condition P' P), 0 ≤ Q.Y.K x := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rcases Q.nonempty_extension_existence_valuation_ideal_multiplicative_properties x with ⟨P, hP⟩ | h
      · exact absurd ⟨P, hP⟩ hx'
      · exact h_nonneg_density x h
    intro P' hm
    by_contra kernel_nonzero
    have hnot : ¬∃ P, Q.weighted_homogeneous_support_condition P' P := fun ⟨P, hP⟩ => (gen_frame_properties P' P hP).2.1 hm
    have hmem : P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.weighted_homogeneous_support_condition P' P) :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 kernel_nonzero, hnot⟩
    exact kernel_nonzero ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h_prod_bound P' hmem)
  refine ⟨gen_frame_properties, fun P' hm => ⟨h_sqfree_val_density_zero P' hm, ?_, submodule_morphism_zero_2 P' hm, ?_⟩⟩
  · have hm' : ∀ f, P'.upper_tail_sup 0 (Q.j f) := hm
    have hz := P'.valuation_uniformizer_val hc.h_val_surjective
    have hDz := Frame.frame_derivative_nonzero_at_root_reduced_basis_valuation hC hc.exists_derivation_unit hc.derivation_scaling_value Q.Y P' hz
    have hx : P'.upper_tail_sup 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    obtain ⟨w, hw⟩ : ∃ w, w = Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x) := ⟨_, rfl⟩
    rw [← hw]
    have hw1 : P'.upper_tail_sup 1 w := hw ▸ P'.val_residue_exists hV hx
    have h_denominator_bound : Q.Y.D w = 1 := by rw [hw, map_sub, Q.Y.hD, Derivation.map_algebraMap, sub_zero]
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at h_denominator_bound; exact zero_ne_one h_denominator_bound
    have hwo : 1 ≤ P'.to_fin_conversion w := (P'.iff_le_valuation hw0).1 hw1
    have h_z_prop : (((Q.Y.D P'.frame_K_of_other_place)⁻¹ • Q.Y.D).restrictScalars ℤ) P'.frame_K_of_other_place = 1 := by
      show (Q.Y.D P'.frame_K_of_other_place)⁻¹ • Q.Y.D P'.frame_K_of_other_place = 1
      rw [smul_eq_mul, inv_mul_cancel₀ hDz]
    have haw : (((Q.Y.D P'.frame_K_of_other_place)⁻¹ • Q.Y.D).restrictScalars ℤ) w = (Q.Y.D P'.frame_K_of_other_place)⁻¹ := by
      show (Q.Y.D P'.frame_K_of_other_place)⁻¹ • Q.Y.D w = _
      rw [h_denominator_bound, smul_eq_mul, mul_one]
    have h3 := (((hD Q.Φ Q.G Q.Y P' _ hz).1 0 _ (derivation_restrict_scalars_zero _)).2.2 (by rw [h_z_prop]; exact one_ne_zero)
      (by rw [h_z_prop, P'.height_one_valuation_one hM]) w (by omega)).2
    rw [haw, P'.valuation_inv_negates hM hDz, ← hc.frame_k_formula _ _ Q.Y P' _ hz, h_sqfree_val_density_zero P' hm] at h3
    omega
  · have hm' : ∀ f, P'.upper_tail_sup 0 (Q.j f) := hm
    refine ⟨{ toFun := fun f => P'.val (Q.j f)
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ },
      fun f => rfl⟩
    · show P'.val (Q.j 1) = 1
      rw [map_one, ← map_one (algebraMap Q.Φ Q.G), P'.val_algebraMap_eq_id hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a * b)) = P'.val (Q.j a) * P'.val (Q.j b)
      rw [map_mul, P'.valuation_val_mul hM hA hC hV (hm' a) (hm' b)]
    · show P'.val (Q.j 0) = 0
      rw [map_zero, ← map_zero (algebraMap Q.Φ Q.G), P'.val_algebraMap_eq_id hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a + b)) = P'.val (Q.j a) + P'.val (Q.j b)
      rw [map_add, P'.val_add_height_bound_valuation_framework hM hA hC hV (hm' a) (hm' b)]
    · intro c
      show P'.val (Q.j (algebraMap k F c)) = algebraMap k Q.Φ c
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G, P'.val_algebraMap_eq_id hM hA hC hV]

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
