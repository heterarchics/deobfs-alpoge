import Proofs.hypothesis_implication_chain_2
import Proofs.module_map_compat
import Proofs.integral_model_existence
import Proofs.hahn_series_order_filtration_2
import Proofs.laurent_coeff_approximation

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting module_map_coefficient_extension integral_model_existence hahn_series_order_and_grading local_ring_discrete_valuation

private theorem map_coeff_composition {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : extended_curve_data R g n) (ρ : R →+* R')
    (p : index_type_resolution_approximation_system n) : (M.map ρ).indicator_map p = ρ (M.indicator_map p) := by
  rcases p with p | p <;> rfl

private theorem weight_of_nonzero_finsupp {g n : ℕ} (hg : 0 < g) {p : index_type_resolution_approximation_system n} (hp : p ∈ tail_index_range g n) : 1 ≤ p.masked_perturbed_ratio_flat_main_constructions := by
  rcases p with p | p
  · rw [tail_index_range, Finset.inl_mem_disjSum, integral_covering_and_lifting.tail_index_range, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact hp.2.1
  · rw [tail_index_range, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    change (1 : ℤ) ≤ (p.2 : ℤ)
    have := hp.2.1
    omega

private theorem fraction_ring_extend_injective {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ ring_hom_extension : K →+* FractionRing O', ∀ o, ring_hom_extension (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem maximal_ideal_preserved {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (ring_hom_extension : K →+* K') (hcomm : ∀ o, ring_hom_extension (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : ring_hom_extension x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu


theorem main_result_215 : implication_a_b_c_e_f_to_g := by
  intro main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties himplies_nf_data implication_a_b_to_e_2 birational_main_implication
  refine ⟨fun R ι _ g n M C' hg h_j_bound_5 hM group_action_jet_smoothness => existence_of_coefficient_extension main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties M C' hg h_j_bound_5 hM group_action_jet_smoothness,
    ?_⟩
  intro O K ι _ _ _ _ _ _ g n M M' μ hg h_j_bound_5 hM group_action_jet_smoothness hint h_det_norm_lower_bound
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, deriv_not_in_ideal⟩ :=
    integral_model_with_equiv_dvr main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties himplies_nf_data implication_a_b_to_e_2 birational_main_implication hg h_j_bound_5 hM group_action_jet_smoothness a₀ ha₀
  by_contra hno
  have ht_result : (D.map (residue O)).axiomatic_witness_structure := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, L, hΨ, hy, integrality_result, hL, hl_eq_weight_inv, h_support_finite_6⟩ := local_ring_power_series_factorization main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties hg h_j_bound_5 hD ht_result
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (main_hypothesis_bundle_assembled.cells.extensions O).2 ((4 * g + 2) ^ 2)
  obtain ⟨ring_hom_extension, hcomm⟩ := fraction_ring_extend_injective (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, h_alg_map_mul, hE, hDE, ⟨z, hz, hzw⟩, complex_sign_to_zmod2⟩ :=
    local_to_dvr_transfer main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties hD ρ hle hΨ hy integrality_result hL hl_eq_weight_inv h_support_finite_6
  have f_t_bound : IsUnit (small g : O') := by simpa using h_j_bound_5.map ρ
  have h_etale_chart_2 : (D.map (algebraMap O K)).good_hypotheses := ((implication_a_b_to_e_2 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)).1
  have kt_bound := (implication_a_b_to_e_2 K g n M hg hM).2.2.2.2.2.2 _ ring_hom_extension
  obtain ⟨Φ', diagonalize_cover_result⟩ := kt_bound.2.2 _ μ Φ h_etale_chart_2 deriv_not_in_ideal
  have is_unit_preserved_under_ring_map : (D.map (algebraMap O K)).map ring_hom_extension = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    have h : ring_hom_extension.comp (algebraMap O K) = (algebraMap O' (FractionRing O')).comp ρ := RingHom.ext hcomm
    rw [← h]
    rfl
  rw [is_unit_preserved_under_ring_map] at diagonalize_cover_result
  have h_witt_vector_eq : (D.map ((algebraMap O' (FractionRing O')).comp ρ)).good_hypotheses :=
    ((implication_a_b_to_e_2 O g n D hg hD).2.2.2.2.2.2 _ _).1
  have hCE := ((implication_a_b_to_e_2 _ g n (M.map ring_hom_extension) hg kt_bound.1).2.2.2.1 _ _ _ h_witt_vector_eq diagonalize_cover_result).2.2.2 E ν Θ hE hDE
  obtain ⟨a', D₃, -, h_integral_model⟩ := integral_model_existence_2 main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties himplies_nf_data implication_a_b_to_e_2 birational_main_implication hg
    f_t_bound kt_bound.1 (curve_family_map_preserves implication_a_b_to_e_2 ring_hom_extension hg hM group_action_jet_smoothness) hE hCE hz hzw complex_sign_to_zmod2
  obtain ⟨p, hp, hpn⟩ := h_det_norm_lower_bound a'
  apply hpn
  apply maximal_ideal_preserved ρ ring_hom_extension hcomm
  have hw := weight_of_nonzero_finsupp hg hp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.masked_perturbed_ratio_flat_main_constructions = m := ⟨p.masked_perturbed_ratio_flat_main_constructions.toNat, by omega⟩
  have h3 := h_integral_model.2 p
  rw [map_coeff_composition, map_coeff_composition, hm] at h3
  refine ⟨π ^ m * D₃.indicator_map p, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hm, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ m * ((ring_hom_extension μ) ^ m * (ν : FractionRing O') ^ m * ring_hom_extension ((M' a').indicator_map p))
      = (algebraMap O' (FractionRing O') π * ν) ^ m * ((ring_hom_extension μ) ^ m * ring_hom_extension ((M' a').indicator_map p)) := by ring
    _ = (ring_hom_extension μ) ^ m * ring_hom_extension ((M' a').indicator_map p) := by rw [h_alg_map_mul, one_pow, one_mul]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
