import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section section_name_10

variable {L Ω F F' ι : Type} [Field L] [Field Ω] [Field F] [Field F'] [Algebra L Ω] [Algebra Ω F] [Algebra Ω F']
  [Algebra F F'] [IsScalarTower Ω F F'] [FiniteDimensional F F'] [alg_closed_char_zero_with_transcendental_ext Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F'] [Fintype ι] {t : Ω}

theorem valuation_scaling_under_field_extension (k : main_prop_structure) (Q : valuation_subring_data_reduced_basis_valuation Ω F') {f : F} (hf : f ≠ 0) :
    Q.to_fin_conversion (algebraMap F F' f) = Q.restricted_degree F * (Q.restrict_2 F).to_fin_conversion f := k.def_X.valuation_compat_ext Ω F F' Q f hf

theorem scaling_factor_positivity (k : main_prop_structure) (Q : valuation_subring_data_reduced_basis_valuation Ω F') : 0 < Q.restricted_degree F := by
  have hC := k.def_X
  have hp := (Q.restrict_2 F).valuation_uniformizer_is_nonzero hC.h_val_surjective
  have h1 := valuation_scaling_under_field_extension k Q hp
  rw [(Q.restrict_2 F).valuation_uniformizer_val hC.h_val_surjective, mul_one] at h1
  by_contra h0
  have he : Q.restricted_degree F = 0 := by omega
  rw [he, Nat.cast_zero] at h1
  have hφ : algebraMap F F' (Q.restrict_2 F).frame_K_of_other_place ≠ 0 := (map_ne_zero _).2 hp
  have h2 : Q.to_fin_conversion (algebraMap F F' (Q.restrict_2 F).frame_K_of_other_place⁻¹) = 0 := by
    rw [map_inv₀, Q.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hφ, h1, neg_zero]
  have h3 : algebraMap F F' (Q.restrict_2 F).frame_K_of_other_place⁻¹ ∈ Q.R := (hC.valuation_ring_char Ω F' Q _).2 (Or.inr h2.ge)
  have h4 : (Q.restrict_2 F).frame_K_of_other_place⁻¹ ∈ (Q.restrict_2 F).R := ValuationSubring.mem_comap.2 h3
  rcases (hC.valuation_ring_char Ω F (Q.restrict_2 F) _).1 h4 with h5 | h5
  · exact inv_ne_zero hp h5
  · rw [(Q.restrict_2 F).valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hp, (Q.restrict_2 F).valuation_uniformizer_val hC.h_val_surjective] at h5
    omega

theorem valuation_degree_scaling (k : main_prop_structure) (Q : valuation_subring_data_reduced_basis_valuation Ω F') {n : ℤ} {f : F} (hf : (Q.restrict_2 F).upper_tail_sup n f) :
    Q.upper_tail_sup (Q.restricted_degree F * n) (algebraMap F F' f) := by
  rcases hf with h | h
  · left; rw [h, map_zero]
  · by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [valuation_scaling_under_field_extension k Q h0]; exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)

theorem exponential_valuation (k : main_prop_structure) (Q : valuation_subring_data_reduced_basis_valuation Ω F') {f : F} (hf : (Q.restrict_2 F).upper_tail_sup 0 f) :
    Q.val (algebraMap F F' f) = (Q.restrict_2 F).val f := by
  have hC := k.def_X
  apply Q.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
  have h1 := (Q.restrict_2 F).val_residue_exists hC.val_residue_approx hf
  rw [IsScalarTower.algebraMap_apply Ω F F', ← map_sub]
  have h2 := valuation_degree_scaling k Q h1
  have h3 : (1 : ℤ) ≤ (Q.restricted_degree F : ℤ) := by exact_mod_cast scaling_factor_positivity k Q
  exact Q.val_mono_valuation_algebraic_properties_3 (by linarith) h2

theorem low_scaling_under_field_extension (k : main_prop_structure) (flat_case_split : good_tuple_structure_truncated_gauge_approximation) (ht : transcendental_extension_setup L t) {s : ι → F} (hs : s ≠ 0) (Q : valuation_subring_data_reduced_basis_valuation Ω F') :
    low (algebraMap F F' ∘ s) Q = Q.restricted_degree F * low s (Q.restrict_2 F) := by
  obtain ⟨-, independent_on_Z, ⟨i, hi, e⟩, -⟩ := (flat_case_split L Ω F t ht ι s hs).1 (Q.restrict_2 F)
  obtain ⟨-, upper_tail_sup_bound_2, ⟨i', hi', e'⟩, -⟩ := (flat_case_split L Ω F' t ht ι _ (ring_hom_preserves_nonzero_valuation_implication_chains (algebraMap F F') hs)).1 Q
  have hr : (0 : ℤ) ≤ Q.restricted_degree F := Int.natCast_nonneg _
  have hi'0 : s i' ≠ 0 := fun h => hi' (by simp [h])
  apply le_antisymm
  · have := (upper_tail_sup_bound_2 i).resolve_left (by simpa using hi)
    rw [Function.comp_apply, valuation_scaling_under_field_extension k Q hi, e] at this
    exact this
  · rw [← e', Function.comp_apply, valuation_scaling_under_field_extension k Q hi'0]
    exact mul_le_mul_of_nonneg_left ((independent_on_Z i').resolve_left hi'0) hr

theorem scaling_under_field_extension_valuation_implication_chains_2 (k : main_prop_structure) (flat_case_split : good_tuple_structure_truncated_gauge_approximation) (ht : transcendental_extension_setup L t) {s : ι → F} (hs : s ≠ 0) (Q : valuation_subring_data_reduced_basis_valuation Ω F') :
    neg_low_s Ω (algebraMap F F' ∘ s) Q = Q.restricted_degree F * neg_low_s Ω s (Q.restrict_2 F) := by
  rw [((flat_case_split L Ω F' t ht ι _ (ring_hom_preserves_nonzero_valuation_implication_chains (algebraMap F F') hs)).1 Q).1, ((flat_case_split L Ω F t ht ι s hs).1 (Q.restrict_2 F)).1,
    low_scaling_under_field_extension k flat_case_split ht hs Q]
  ring

theorem scaling_under_field_extension_valuation_implication_chains_3 (k : main_prop_structure) (flat_case_split : good_tuple_structure_truncated_gauge_approximation) (ht : transcendental_extension_setup L t) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0)
    (Q : valuation_subring_data_reduced_basis_valuation Ω F') :
    valuation_sum_construction Ω (algebraMap F F' ∘ s) (algebraMap F F' σ) Q = Q.restricted_degree F * valuation_sum_construction Ω s σ (Q.restrict_2 F) := by
  have hh := ((flat_case_split L Ω F t ht ι s hs).1 (Q.restrict_2 F)).1
  have hh' := ((flat_case_split L Ω F' t ht ι _ (ring_hom_preserves_nonzero_valuation_implication_chains (algebraMap F F') hs)).1 Q).1
  simp only [valuation_sum_construction, Finsupp.coe_add, Pi.add_apply, hh, hh', reduced_basis_valuation.valuation_agrees_with k.def_X.valuation_finite_support_3 hσ,
    reduced_basis_valuation.valuation_agrees_with k.def_X.valuation_finite_support_3 ((map_ne_zero (algebraMap F F')).2 hσ), valuation_scaling_under_field_extension k Q hσ,
    low_scaling_under_field_extension k flat_case_split ht hs Q]
  ring

theorem valuation_existence_of_scaling_constant (k : main_prop_structure) (flat_case_split : good_tuple_structure_truncated_gauge_approximation) (ht : transcendental_extension_setup L t) {s : ι → F} (hs : s ≠ 0) (Q : valuation_subring_data_reduced_basis_valuation Ω F') :
    ∃ c : Ω, c ≠ 0 ∧ ∀ b : Valuation Ω ℝ≥0, center_subring (algebraMap F F' ∘ s) Q b = b c * center_subring s (Q.restrict_2 F) b := by
  have hC := k.def_X
  obtain ⟨-, independent_on_Z, -⟩ := (flat_case_split L Ω F t ht ι s hs).1 (Q.restrict_2 F)
  have hp := (Q.restrict_2 F).valuation_uniformizer_is_nonzero hC.h_val_surjective
  have hq := Q.valuation_uniformizer_is_nonzero hC.h_val_surjective
  have h_phi_p : algebraMap F F' (Q.restrict_2 F).frame_K_of_other_place ≠ 0 := (map_ne_zero _).2 hp
  obtain ⟨u, h_u_exists_2⟩ : ∃ u, u = algebraMap F F' (Q.restrict_2 F).frame_K_of_other_place / Q.frame_K_of_other_place ^ (Q.restricted_degree F : ℤ) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [h_u_exists_2]; exact div_ne_zero h_phi_p (zpow_ne_zero _ hq)
  have hu : Q.to_fin_conversion u = 0 := by
    rw [h_u_exists_2, Q.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio h_phi_p (zpow_ne_zero _ hq), valuation_scaling_under_field_extension k Q hp, (Q.restrict_2 F).valuation_uniformizer_val hC.h_val_surjective,
      Q.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hq, Q.valuation_uniformizer_val hC.h_val_surjective]
    ring
  have hum : Q.to_fin_conversion (u ^ low s (Q.restrict_2 F)) = 0 := by rw [Q.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hu0, hu, mul_zero]
  refine ⟨Q.val (u ^ low s (Q.restrict_2 F)),
    (Q.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC (zpow_ne_zero _ hu0) (Or.inr hum.ge)).2 hum, fun b => ?_⟩
  unfold center_subring
  rw [low_scaling_under_field_extension k flat_case_split ht hs Q, Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hsi : (Q.restrict_2 F).upper_tail_sup 0 (s i / (Q.restrict_2 F).frame_K_of_other_place ^ low s (Q.restrict_2 F)) := by
    rcases independent_on_Z i with h | h
    · left; rw [h, zero_div]
    · by_cases h0 : s i = 0
      · left; rw [h0, zero_div]
      · right
        rw [(Q.restrict_2 F).valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio h0 (zpow_ne_zero _ hp), (Q.restrict_2 F).valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hp,
          (Q.restrict_2 F).valuation_uniformizer_val hC.h_val_surjective]
        linarith
  have key : (algebraMap F F' ∘ s) i / Q.frame_K_of_other_place ^ ((Q.restricted_degree F : ℤ) * low s (Q.restrict_2 F)) =
      algebraMap F F' (s i / (Q.restrict_2 F).frame_K_of_other_place ^ low s (Q.restrict_2 F)) * u ^ low s (Q.restrict_2 F) := by
    rw [h_u_exists_2, Function.comp_apply, map_div₀, map_zpow₀, div_zpow, ← zpow_mul]
    field_simp
  have hg : Q.upper_tail_sup 0 (algebraMap F F' (s i / (Q.restrict_2 F).frame_K_of_other_place ^ low s (Q.restrict_2 F))) := by
    simpa using valuation_degree_scaling k Q hsi
  rw [key, Q.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hg (Or.inr hum.ge), exponential_valuation k Q hsi, map_mul]
  exact mul_comm _ _

theorem invariance_under_field_extension_valuation_implication_chains_2 (k : main_prop_structure) (flat_case_split : good_tuple_structure_truncated_gauge_approximation) (ht : transcendental_extension_setup L t) {s : ι → F} (hs : s ≠ 0) (Q : valuation_subring_data_reduced_basis_valuation Ω F') :
    weighted_sum_sieve_parameters_and_approximation L (algebraMap F F' ∘ s) t Q = weighted_sum_sieve_parameters_and_approximation L s t (Q.restrict_2 F) := by
  obtain ⟨c, hc, hl⟩ := valuation_existence_of_scaling_constant k flat_case_split ht hs Q
  obtain ⟨-, -, -, kernel_nonzero, im_eq_neg_c_sq, -⟩ := (flat_case_split L Ω F t ht ι s hs).1 (Q.restrict_2 F)
  have hm := k.local_existence_main ht
  have hp := hm.product c hc
  unfold weighted_sum_sieve_parameters_and_approximation
  have e : (fun b : ring_hom_data L t => neg_log (center_subring (algebraMap F F' ∘ s) Q b.1)) =
      (fun b : ring_hom_data L t => neg_log (b.1 c)) + fun b : ring_hom_data L t => neg_log (center_subring s (Q.restrict_2 F) b.1) := by
    funext b
    rw [Pi.add_apply, hl b.1, log_mul_nonneg ((map_ne_zero b.1).2 hc) (kernel_nonzero b)]
  rw [e, hm.integral_axioms_2.add _ _ hp.1 im_eq_neg_c_sq, hp.2, zero_add]

theorem invariance_under_field_extension_valuation_implication_chains_3 (ly : valuation_subring_extension_valuation_implication_chains) {s : ι → F} (n : ℕ) (b : Valuation Ω ℝ≥0) {σ : F} (hσ : σ ≠ 0) :
    inf_coefficient_bound (algebraMap F F' ∘ s) n b (algebraMap F F' σ) = inf_coefficient_bound s n b σ := by
  unfold inf_coefficient_bound
  congr 1
  ext r
  refine exists_congr fun c => and_congr_right fun hc => and_congr_right fun _ => ?_
  constructor
  · intro h V hV
    obtain ⟨V', hV'⟩ := ly F F' (algebraMap F F') V
    have alg_map_in_v : ∀ a, b a ≤ 1 → algebraMap Ω F' a ∈ V' := fun a ha => by
      rw [IsScalarTower.algebraMap_apply Ω F F', hV']; exact hV a ha
    obtain ⟨i, a', ha', e⟩ := h V' alg_map_in_v
    have hsi : s i ^ n ≠ 0 := by
      intro h0
      apply hσ
      apply (algebraMap F F').injective
      rw [map_zero, e, Function.comp_apply, ← map_pow, h0, map_zero, mul_zero, smul_zero]
    have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
    have h_constant_bound : algebraMap Ω F' c ≠ 0 := (map_ne_zero _).2 hc
    have h_map_pow_ne_zero : algebraMap F F' (s i) ^ n ≠ 0 := by rw [← map_pow]; exact (map_ne_zero _).2 hsi
    refine ⟨i, σ / (algebraMap Ω F c * s i ^ n), ?_, ?_⟩
    · rw [← hV']
      have idempotent_commutes_with_a : algebraMap F F' (σ / (algebraMap Ω F c * s i ^ n)) = a' := by
        rw [map_div₀, e, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
          Function.comp_apply]
        field_simp
      rw [idempotent_commutes_with_a]; exact ha'
    · rw [Algebra.smul_def]
      field_simp
  · intro h V' hV'
    have hW : ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V'.comap (algebraMap F F') := fun a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV' a ha
    obtain ⟨i, a, ha, e⟩ := h _ hW
    refine ⟨i, algebraMap F F' a, ha, ?_⟩
    rw [e, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    rfl

theorem derivation_sum_scaling (k : main_prop_structure) {R : Type} [CommRing R] (D : divisor_data Ω F) (D' : divisor_data Ω F')
    (hD : ∀ Q, D' Q = Q.restricted_degree F * D (Q.restrict_2 F)) (g : valuation_subring_data_reduced_basis_valuation Ω F → R) :
    D'.sum (fun Q n => (n : R) * g (Q.restrict_2 F)) = (finrank F F' : R) * D.sum (fun P n => (n : R) * g P) := by
  choose S hS hsum using fun P : valuation_subring_data_reduced_basis_valuation Ω F => k.def_X.place_split_sum_eq_deg Ω F F' P
  have hsub : D'.support ⊆ D.support.biUnion S := by
    intro Q hQ
    rw [Finsupp.mem_support_iff, hD] at hQ
    rw [Finset.mem_biUnion]
    exact ⟨Q.restrict_2 F, Finsupp.mem_support_iff.2 fun h => hQ (by rw [h, mul_zero]), (hS _ Q).1 rfl⟩
  rw [Finsupp.sum_of_support_subset D' hsub _ (fun _ _ => by simp), Finset.sum_biUnion]
  · rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have e : ∀ Q ∈ S P, (D' Q : R) * g (Q.restrict_2 F) = (Q.restricted_degree F : R) * ((D P : R) * g P) := by
      intro Q hQ
      have hb := (hS P Q).2 hQ
      rw [hD, hb]
      push_cast
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Nat.cast_sum, hsum P]
  · intro P _ P' _ kernel_nonzero
    exact Finset.disjoint_left.2 fun Q h1 h2 => kernel_nonzero (((hS P Q).2 h1).symm.trans ((hS P' Q).2 h2))

theorem witt_vector_scaling_finrank (k : main_prop_structure) (flat_case_split : good_tuple_structure_truncated_gauge_approximation) (ly : valuation_subring_extension_valuation_implication_chains) (ht : transcendental_extension_setup L t) {κ : Type} [Fintype κ] {s : ι → F}
    {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    color_count L t (algebraMap F F' ∘ s') (algebraMap F F' ∘ s) (algebraMap F F' σ) = finrank F F' * color_count L t s' s σ := by
  have h1 : (valuation_sum_construction Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)).sum
      (fun Q n => (n : ℝ) * weighted_sum_sieve_parameters_and_approximation L (algebraMap F F' ∘ s') t Q) =
      (finrank F F' : ℝ) * (valuation_sum_construction Ω s σ).sum (fun P n => (n : ℝ) * weighted_sum_sieve_parameters_and_approximation L s' t P) := by
    rw [← derivation_sum_scaling k (valuation_sum_construction Ω s σ) (valuation_sum_construction Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)) (scaling_under_field_extension_valuation_implication_chains_3 k flat_case_split ht hs hσ)
      (weighted_sum_sieve_parameters_and_approximation L s' t)]
    exact Finsupp.sum_congr fun Q _ => by simp only [invariance_under_field_extension_valuation_implication_chains_2 k flat_case_split ht hs' Q]
  have h2 : (neg_low_s Ω (algebraMap F F' ∘ s')).degree_2 = finrank F F' * (neg_low_s Ω s').degree_2 := by
    have := derivation_sum_scaling k (R := ℤ) (neg_low_s Ω s') (neg_low_s Ω (algebraMap F F' ∘ s')) (scaling_under_field_extension_valuation_implication_chains_2 k flat_case_split ht hs') fun _ => 1
    simpa [divisor_data.degree_2] using this
  have h3 : norm_of_vector (fun b : ring_hom_data L t => inf_coefficient_bound (algebraMap F F' ∘ s) 1 b.1) (algebraMap F F' σ) =
      norm_of_vector (fun b : ring_hom_data L t => inf_coefficient_bound s 1 b.1) σ := by
    unfold norm_of_vector
    congr 1
    funext b
    exact congrArg neg_log (invariance_under_field_extension_valuation_implication_chains_3 ly 1 b.1 hσ)
  unfold color_count
  rw [h1, h2, h3]
  push_cast
  ring

end section_name_10

theorem inter_section_prop_j_h_k : prop_j_h_k := by
  intro k flat_case_split ly L Ω F _ _ _ _ _ _ t ht F' _ _ _ j y hy
  have hC := k.def_X
  letI : Algebra F F' := j.toRingHom.toAlgebra
  haveI : IsScalarTower Ω F F' := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have hnc : ∀ c : Ω, y ≠ algebraMap Ω F c := fun c h => hy (by rw [h]; exact isAlgebraic_algebraMap c)
  have nonunit_shift_result : ∀ c : Ω, j y ≠ algebraMap Ω F' c := fun c h =>
    hnc c (j.toRingHom.injective (h.trans (j.commutes c).symm))
  haveI hfy : FiniteDimensional Ω⟮y⟯ F := (hC.derivation_negativity_degree Ω F y hnc).1
  haveI hfy' : FiniteDimensional Ω⟮j y⟯ F' := (hC.derivation_negativity_degree Ω F' (j y) nonunit_shift_result).1
  haveI : FiniteDimensional F F' := by
    have hle : Ω⟮j y⟯ ≤ j.fieldRange := IntermediateField.adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    let B := Module.finBasis Ω⟮j y⟯ F'
    refine ⟨⟨Finset.univ.image B, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hle (B.repr v i).2)
    have e : (B.repr v i) • B i = f • B i := by
      rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, ← hf]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨finrank F F', Module.finrank_pos, ?_, fun ι _ s hs => ⟨fun Q => ⟨Q.restrict_2 F, invariance_under_field_extension_valuation_implication_chains_2 k flat_case_split ht hs Q⟩,
    fun κ _ s' σ hs' hσ => witt_vector_scaling_finrank k flat_case_split ly ht hs hs' hσ⟩⟩
  letI : Algebra Ω⟮y⟯ F' := ((algebraMap F F').comp (algebraMap Ω⟮y⟯ F)).toAlgebra
  haveI : IsScalarTower Ω⟮y⟯ F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have is_unit_preserved_under_ring_map : Ω⟮y⟯.map j = Ω⟮j y⟯ := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  let i : Ω⟮y⟯ ≃+* Ω⟮j y⟯ :=
    ((IntermediateField.equivMap Ω⟮y⟯ j).trans (IntermediateField.equivOfEq is_unit_preserved_under_ring_map)).toRingEquiv
  have e1 : finrank Ω⟮y⟯ F' = finrank Ω⟮j y⟯ F' :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl F') (by ext x; rfl)
  rw [← e1, ← Module.finrank_mul_finrank (F := Ω⟮y⟯) (K := F) (A := F'), mul_comm]

end bounded_height_framework.scheme_height_bounds.Inter
