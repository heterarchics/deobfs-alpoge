import Proofs.valuation_finitary_sum_properties
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module
open scoped NNReal Classical

private theorem valuation_zero_at_zero_valuation_residue_field_approximation {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (cl : conjecture_bundle_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) : P.val 0 = 0 := (P.val_eq_zero_iff_nonunit cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem nonzero_valued_implies_nonzero_argument {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} (h : P.to_fin_conversion a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_alt_zero_maps_to_zero

theorem hypotheses_for_kappa_formula_holds : kappa_formula_conditional := by
  intro cl k F _ _ _ hc X P
  have : CharZero k := hc.char_zero_k
  have hz := P.valuation_uniformizer_val cl.h_val_surjective
  set z := P.frame_K_of_other_place
  have norm_nonneg_z : z ≠ 0 := nonzero_valued_implies_nonzero_argument (P := P) (by omega)
  obtain ⟨hD, hK⟩ := X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula P hz
  have keep : ∀ f, P.upper_tail_sup 0 f → P.upper_tail_sup 0 ((X.D z)⁻¹ * X.D f) := fun f hf =>
    (cl.valuation_ring_char k F P _).1 ((cl.h_derivation_coeff_formula k F P z (((X.D z)⁻¹ • X.D).restrictScalars ℤ) 0 hz fun c => by simp).1.2
      (by simp [hD]) f ((cl.valuation_ring_char k F P _).2 hf))
  have hinv : P.to_fin_conversion (X.D z)⁻¹ = X.K P := by rw [P.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio hD, hK]
  refine ⟨fun c h => ?_, fun h => ?_, fun u c hu hn => ?_⟩
  · have := X.hD
    rw [h] at this
    simp at this
  · have := keep _ h
    rwa [X.hD, mul_one, P.iff_le_valuation (inv_ne_zero hD), hinv] at this
  · have h_diff_det : X.D (u • X.x + algebraMap k F c) = algebraMap k F u := by
      simp [X.hD, Algebra.algebraMap_eq_smul_one]
    generalize u • X.x + algebraMap k F c = t at hn h_diff_det
    have ht : t ≠ 0 := nonzero_valued_implies_nonzero_argument hn
    obtain ⟨s, hs0, hs, height_one_spectrum_of_maximal⟩ : ∃ s, s ≠ 0 ∧ P.to_fin_conversion s = 0 ∧ t = z ^ P.to_fin_conversion t * s := by
      refine ⟨t / z ^ P.to_fin_conversion t, div_ne_zero ht (zpow_ne_zero _ norm_nonneg_z), ?_, (mul_div_cancel₀ _ (zpow_ne_zero _ norm_nonneg_z)).symm⟩
      rw [P.valuation_div_subtracts cl.valuation_log_index_multiplicative_height_valuation_decompositio ht (zpow_ne_zero _ norm_nonneg_z), P.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz]
      ring
    generalize P.to_fin_conversion t = n at hn height_one_spectrum_of_maximal
    have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
    have e : algebraMap k F u * (X.D z)⁻¹ =
        algebraMap k F n * (z ^ (n - 1) * s) + z ^ n * ((X.D z)⁻¹ * X.D s) := by
      rw [← h_diff_det, height_one_spectrum_of_maximal, Derivation.leibniz, Derivation.leibniz_zpow]
      simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
      field_simp
      ring
    have h1 : P.to_fin_conversion (algebraMap k F n * (z ^ (n - 1) * s)) = n - 1 := by
      rw [P.valuation_algebra_map_smul cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.trivial_on_base hn', cl.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (zpow_ne_zero _ norm_nonneg_z) hs0,
        P.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz, hs]
      ring
    rw [← hinv, ← P.valuation_algebra_map_smul cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.trivial_on_base hu, e]
    rcases P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (Or.inr (le_refl (P.to_fin_conversion (z ^ n)))) (keep s (Or.inr hs.ge)) with h | h
    · rw [h, add_zero, h1]
    · rw [P.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz] at h
      rw [P.valuation_of_sum_dominated cl (mul_ne_zero ((map_ne_zero _).2 hn') (mul_ne_zero (zpow_ne_zero _ norm_nonneg_z) hs0)) (by omega), h1]

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
