import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem unit_valued_element_not_in_image (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F}
    (hz : P.to_fin_conversion z = 1) (c : k) : z ≠ algebraMap k F c := by
  intro hc
  by_cases h0 : c = 0
  · rw [hc, h0, map_zero, P.valuation_alt_zero_maps_to_zero] at hz
    exact absurd hz (by norm_num)
  · rw [hc, hC k F P c h0] at hz
    exact absurd hz (by norm_num)

private theorem derivation_preserves_valuation_zero (hX : derivation_coefficient_formula_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {t : F}
    (ht : P.to_fin_conversion t = 1) (D : Derivation k F F) (hD : D t = 1) {f : F} (hf : P.upper_tail_sup 0 f) :
    P.upper_tail_sup 0 (D f) := by
  have h := (hX k F P t (D.restrictScalars ℤ) 0 ht (fun c => by simp)).1
  have h1 : (D.restrictScalars ℤ) t ∈ P.R := by
    rw [Derivation.restrictScalars_apply, hD]
    exact P.R.one_mem
  exact (hR k F P _).mp (h.mpr h1 f ((hR k F P f).mpr hf))

private theorem frame_derivative_valuation_equal (hX : derivation_coefficient_formula_reduced_basis_valuation) (hO : derivation_scaling_by_unit_value) (hM : valuation_multiplicative_reduced_basis_valuation)
    (hE : exists_derivation_unit_value) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) {z t : F}
    (hz : P.to_fin_conversion z = 1) (ht : P.to_fin_conversion t = 1) : P.to_fin_conversion (Φ.D z) = P.to_fin_conversion (Φ.D t) := by
  obtain ⟨approximation_admissibility, h_diff_det⟩ := hE k F t (unit_valued_element_not_in_image hC P ht)
  obtain ⟨h_structure, hDz⟩ := hE k F z (unit_valued_element_not_in_image hC P hz)
  have hΦ : Φ.D z = Φ.D t * approximation_admissibility z := by
    conv_lhs => rw [hO k F approximation_admissibility Φ.D t h_diff_det]
    rw [Derivation.smul_apply, smul_eq_mul]
  have H_product_rule : approximation_admissibility z * h_structure t = 1 := by
    have h := congrArg (fun d : Derivation k F F => d t) (hO k F h_structure approximation_admissibility z hDz)
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    rw [← h, h_diff_det]
  have norm_nonneg_z : approximation_admissibility z ≠ 0 := left_ne_zero_of_mul_eq_one H_product_rule
  have height_of_finite_family_nonneg : h_structure t ≠ 0 := right_ne_zero_of_mul_eq_one H_product_rule
  have h_cond : P.upper_tail_sup 0 (approximation_admissibility z) :=
    derivation_preserves_valuation_zero hX hR P ht approximation_admissibility h_diff_det (Or.inr (by rw [hz]; norm_num))
  have hgt : P.upper_tail_sup 0 (h_structure t) :=
    derivation_preserves_valuation_zero hX hR P hz h_structure hDz (Or.inr (by rw [ht]; norm_num))
  have hsum : P.to_fin_conversion (approximation_admissibility z) + P.to_fin_conversion (h_structure t) = 0 := by
    rw [← hM k F P _ _ norm_nonneg_z height_of_finite_family_nonneg, H_product_rule, P.height_one_valuation_one hM]
  have h1 := (P.iff_le_valuation norm_nonneg_z).mp h_cond
  have h2 := (P.iff_le_valuation height_of_finite_family_nonneg).mp hgt
  have hD0 : Φ.D t ≠ 0 := Φ.frame_derivative_nonzero_at_root_reduced_basis_valuation hC hE hO P ht
  rw [hΦ, hM k F P _ _ hD0 norm_nonneg_z]
  omega

theorem main_implication_chain_result_3 : implication_chain_11_prop_b := by
  intro hX _ hO hM hP hF hE _ hC hR k F _ _ _ _ Φ P z hz
  unfold Frame.K
  rw [divisor_data.finite_support_sum_eval _ (hF k F Φ)]
  rw [frame_derivative_valuation_equal hX hO hM hE hC hR Φ P (P.valuation_uniformizer_val hP) hz]

end bounded_height_framework.reduced_basis_valuation
