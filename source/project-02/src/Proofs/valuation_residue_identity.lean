import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace unit_quotient_valuation_residue

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}

theorem unit_valuation_is_one_unit_quotient_valuation_residue (hC : conjecture_bundle_reduced_basis_valuation) (hM : good_model b M) {γ : S.dependent_pair_type}
    (hR : ∀ f, f ∈ valuation_subring_from_beta M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.upper_tail_sup 0 (M.red γ.1 f)) {u : F} (h0 : u ≠ 0)
    (hu : u ∈ valuation_subring_from_beta M γ) (hu' : u⁻¹ ∈ valuation_subring_from_beta M γ) :
    M.v γ.1 u = 1 ∧ γ.2.to_fin_conversion (M.red γ.1 u) = 0 := by
  obtain ⟨h1, h_coeff_eq_15⟩ := (hR u).1 hu
  obtain ⟨h2, h2'⟩ := (hR _).1 hu'
  have frame_derivative_formula : M.v γ.1 u = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : ℝ≥0) = M.v γ.1 (u * u⁻¹) := by rw [mul_inv_cancel₀ h0, map_one]
      _ = M.v γ.1 u * M.v γ.1 u⁻¹ := map_mul _ _ _
      _ ≤ M.v γ.1 u * 1 := by gcongr
      _ = M.v γ.1 u := mul_one _
  have hr : M.red γ.1 u ≠ 0 := (hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one h1).mp frame_derivative_formula
  refine ⟨frame_derivative_formula, ?_⟩
  rw [hM.tocompatible_valuation_axioms.red_inv_val_eq_one frame_derivative_formula] at h2'
  have a1 := (γ.2.iff_le_valuation hr).mp h_coeff_eq_15
  have a2 := (γ.2.iff_le_valuation (inv_ne_zero hr)).mp h2'
  rw [γ.2.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hr] at a2
  omega

theorem quotient_valuation_and_residue (hC : conjecture_bundle_reduced_basis_valuation) (hM : good_model b M) {γ : S.dependent_pair_type}
    (hR : ∀ f, f ∈ valuation_subring_from_beta M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.upper_tail_sup 0 (M.red γ.1 f)) {q g : F} {k : ℕ} (hq : q ≠ 0)
    (hg : g ≠ 0) (complex_sign_to_zmod2 : (valuation_subring_from_beta M γ).valuation q = (valuation_subring_from_beta M γ).valuation (g * M.par γ ^ k)) :
    M.v γ.1 (q / g) = 1 ∧ γ.2.to_fin_conversion (M.red γ.1 (q / g)) = k := by
  obtain ⟨w_pow_in_ring, hpo, -⟩ := hM.par γ
  have hpr : M.red γ.1 (M.par γ) ≠ 0 := by
    intro h
    rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at hpo
    exact zero_ne_one hpo
  have h_selector_def : M.v γ.1 (M.par γ) = 1 := (hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one w_pow_in_ring.2.1).mpr hpr
  have hp0 : M.par γ ≠ 0 := by
    rintro h
    rw [h, map_zero] at h_selector_def
    exact zero_ne_one h_selector_def
  have hgp : g * M.par γ ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hp0)
  have hu : q / (g * M.par γ ^ k) ∈ valuation_subring_from_beta M γ := (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hgp).mp complex_sign_to_zmod2.le
  have hu' : (q / (g * M.par γ ^ k))⁻¹ ∈ valuation_subring_from_beta M γ := by
    rw [inv_div]
    exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hq).mp complex_sign_to_zmod2.ge
  obtain ⟨huv, huo⟩ := unit_valuation_is_one_unit_quotient_valuation_residue hC hM hR (div_ne_zero hq hgp) hu hu'
  have e : q / g = M.par γ ^ k * (q / (g * M.par γ ^ k)) := by
    field_simp
  have hpk : M.v γ.1 (M.par γ ^ k) = 1 := by rw [map_pow, h_selector_def, one_pow]
  rw [e, map_mul, hpk, huv, mul_one]
  refine ⟨rfl, ?_⟩
  rw [hM.tocompatible_valuation_axioms.cast_zmod_mul γ.1 _ _ hpk.le huv.le, hM.tocompatible_valuation_axioms.red_pow_nat w_pow_in_ring.2.1,
    hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (pow_ne_zero _ hpr) ((hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one huv.le).mp huv),
    γ.2.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hpr, hpo, huo]
  ring

end unit_quotient_valuation_residue

open unit_quotient_valuation_residue in
theorem valuation_sum_identity_conditional_extended_scheme_cofinal_bounds : prop_implication_f_extended_scheme_cofinal_bounds := by
  intro hK hLK L Ω F _ _ _ _ _ _ t hB X b S M hM P hP n k q G _ zero_character_bounded_denominator hG
  have hC := hK.def_X
  have h_witness_10 := hLK.rings L Ω F t hB X b S M hM
  set D : divisor_data Ω F := property_closed_under_division Ω q + n • X.K with hD
  have haar_measure_def : ∀ β ∈ P, ∑ᶠ (y) (_ : M.Over y β), y.to_fin_conversion (q / G β) = 2 * k := by
    intro β hβ
    have jacobian_wt : S.H_dominates_image β ∈ P ∨ S.H_dominates_image (S.H_dominates_image β) ∈ P := Or.inr (by rwa [S.involution_is_identity])
    obtain ⟨h_min_spec, obtain_witness_3_2, -, complex_sign_to_zmod2⟩ := hG β (Or.inl hβ)
    obtain ⟨h_quat_linear, h_dominates_3, -, h_sign⟩ := hG (S.H_dominates_image β) jacobian_wt
    obtain ⟨hv1, h_eq_image⟩ := quotient_valuation_and_residue hC hM (h_witness_10.2 β).1 zero_character_bounded_denominator h_min_spec complex_sign_to_zmod2
    obtain ⟨global_presentation_existence_conjecture_trivial, surj_witness_2⟩ := quotient_valuation_and_residue hC hM (h_witness_10.2 (S.H_dominates_image β)).1 zero_character_bounded_denominator h_quat_linear h_sign
    have hw : G (S.H_dominates_image β) / G β ∈ valuation_subring_from_beta M (S.H_dominates_image β) :=
      ((h_witness_10.2 (S.H_dominates_image β)).2.2.2 _ (by rw [M.module_map_invariance]; exact obtain_witness_3_2)).1
    have hw' : (G (S.H_dominates_image β) / G β)⁻¹ ∈ valuation_subring_from_beta M (S.H_dominates_image β) := by
      rw [inv_div]
      have := h_dominates_3
      rw [S.involution_is_identity] at this
      exact ((h_witness_10.2 (S.H_dominates_image β)).2.2.2 _ this).1
    obtain ⟨hwv, hwo⟩ := unit_valuation_is_one_unit_quotient_valuation_residue hC hM (h_witness_10.2 (S.H_dominates_image β)).1 (div_ne_zero h_quat_linear h_min_spec) hw hw'
    have e : q / G β = q / G (S.H_dominates_image β) * (G (S.H_dominates_image β) / G β) := by
      field_simp
    have h_projection_2 : M.v (S.H_dominates_image β).1 (q / G β) = 1 := by rw [e, map_mul, global_presentation_existence_conjecture_trivial, hwv, mul_one]
    have group_action_jet_smoothness := hM.slope β (q / G β) 1 1 (by rw [one_smul]; exact hv1) (by rw [one_smul]; exact h_projection_2)
    rw [one_smul, h_eq_image] at group_action_jet_smoothness
    simp only [hP hβ, ↓reduceIte] at group_action_jet_smoothness
    unfold reduction_problem_data.Over at group_action_jet_smoothness ⊢
    rw [group_action_jet_smoothness, e, hM.tocompatible_valuation_axioms.cast_zmod_mul _ _ _ global_presentation_existence_conjecture_trivial.le hwv.le,
      hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ ((hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one global_presentation_existence_conjecture_trivial.le).mp global_presentation_existence_conjecture_trivial) ((hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one hwv.le).mp hwv),
      surj_witness_2, hwo]
    ring
  have key : ∀ β ∈ P, ∑ y ∈ D.support, (if M.Over y β then D y else 0) = 2 * k := by
    intro β hβ
    obtain ⟨h_min_spec, -, add_order_eq_n, -⟩ := hG β (Or.inl hβ)
    rw [← finsum_eq_sum_of_support_subset (fun y => if M.Over y β then D y else 0) ?_, ← haar_measure_def β hβ]
    · refine finsum_congr fun y => ?_
      rw [finsum_eq_if]
      split_ifs with h
      · rw [hD, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, valuation_agrees_with hC.valuation_finite_support_3 zero_character_bounded_denominator,
          y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio zero_character_bounded_denominator h_min_spec, add_order_eq_n y h]
        ring
      · rfl
    · intro y hy
      rw [Function.mem_support] at hy
      split_ifs at hy
      · exact Finsupp.mem_support_iff.mpr hy
      · exact absurd rfl hy
  unfold weighted_sum_with_shift
  rw [← hD, Finsupp.sum]
  calc ∑ y ∈ D.support, (D y : ℝ) * ∑ β ∈ P with M.Over y β, M.edge_length β / 2
      = ∑ β ∈ P, M.edge_length β / 2 * ((∑ y ∈ D.support, (if M.Over y β then D y else 0) : ℤ) : ℝ) := by
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = ∑ β ∈ P, M.edge_length β / 2 * ((2 * k : ℤ) : ℝ) := Finset.sum_congr rfl fun β hβ => by rw [key β hβ]
    _ ≤ k * ∑ β ∈ P, M.edge_length β := by
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun β _ => ?_)
        push_cast
        ring

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
