import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

namespace conjugated_derivation_isomorphism

variable {L K K' : Type} [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K']

def conj (φ : K ≃ₐ[L] K') (D : Derivation L K' K') : Derivation L K K :=
  Derivation.mk' (φ.symm.toLinearMap ∘ₗ (D : K' →ₗ[L] K') ∘ₗ φ.toLinearMap) fun f g => by
    simp [Derivation.leibniz, smul_eq_mul]

theorem conj_apply_conjugate_derivation_transform (φ : K ≃ₐ[L] K') (D : Derivation L K' K') (f : K) :
    conj φ D f = φ.symm (D (φ f)) := rfl

theorem expand_by_count (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K')
    (f : K) : X'.D (φ f) = φ (X.D f) * X'.D (φ X.x) := by
  have h := DFunLike.congr_fun (hC.derivation_scaling_value L K X.D (conj φ X'.D) X.x X.hD) f
  rw [Derivation.smul_apply, smul_eq_mul, conj_apply_conjugate_derivation_transform, conj_apply_conjugate_derivation_transform] at h
  have h2 := congrArg φ h
  rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply] at h2
  rw [h2, mul_comm]

theorem map_ne_x (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K') :
    X'.D (φ X.x) ≠ 0 := by
  intro h
  have := expand_by_count hC X X' φ (φ.symm X'.x)
  rw [AlgEquiv.apply_symm_apply, X'.hD, h, mul_zero] at this
  exact one_ne_zero this

theorem sqrt_eight_lambda_eta (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext L K] (φ : K ≃ₐ[L] K') (P : valuation_subring_data_reduced_basis_valuation L K) (f : K) :
    (P.map_3 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).to_fin_conversion (φ f) = P.to_fin_conversion f ∧
    (P.map_3 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).val (φ f) = P.val f :=
  hC.frame_place_compat L K K' ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem var_selector (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext L K] [alg_closed_char_zero_with_transcendental_ext L K'] (X : Frame L K) (X' : Frame L K')
    (φ : K ≃ₐ[L] K') (P : valuation_subring_data_reduced_basis_valuation L K) (P' : valuation_subring_data_reduced_basis_valuation L K')
    (pred_trace : ∀ f, P'.to_fin_conversion (φ f) = P.to_fin_conversion f ∧ P'.val (φ f) = P.val f) :
    (∀ q, q ≠ 0 → P'.to_fin_conversion (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.to_fin_conversion q + 2 * X.K P) ∧
    ∀ q, P.upper_tail_sup (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.frame_K_of_other_place / X'.D P'.frame_K_of_other_place) ^ 2) =
        P.val (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hc := map_ne_x hC X X' φ
  have hinj : ∀ f : K, f ≠ 0 → φ f ≠ 0 := fun f hf h => hf (φ.injective (h.trans (map_zero φ).symm))
  have hz := P.valuation_uniformizer_val hC.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  obtain ⟨hDz, hK⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
  have hu : P'.to_fin_conversion (φ P.frame_K_of_other_place) = 1 := (pred_trace _).1.trans hz
  obtain ⟨h_dual_deriv_3, hK'⟩ := X'.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P' hu
  have h_uniformizer := expand_by_count hC X X' φ P.frame_K_of_other_place
  have h_submodule_eq_2 : P'.to_fin_conversion (X'.D (φ P.frame_K_of_other_place)) = P.to_fin_conversion (X.D P.frame_K_of_other_place) + P'.to_fin_conversion (X'.D (φ X.x)) := by
    rw [h_uniformizer, hM L K' P' _ _ (hinj _ hDz) hc, (pred_trace _).1]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [hM L K' P' _ _ (hinj q hq) (pow_ne_zero 2 hc), P'.valuation_nat_pow_scales hM hc, (pred_trace q).1, hK', h_submodule_eq_2, hK]
    push_cast; ring
  · by_cases zero_character_bounded_denominator : q = 0
    · subst zero_character_bounded_denominator
      simp only [map_zero, zero_mul]
      have := (pred_trace 0).2
      rwa [map_zero] at this
    have hz' := P'.valuation_uniformizer_val hC.h_val_surjective
    have h_z_ne_zero_4 := P'.valuation_uniformizer_is_nonzero hC.h_val_surjective
    obtain ⟨h_frame_deriv_3, h_alg_map_eq_4⟩ := X'.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P' hz'
    have hu0 : φ P.frame_K_of_other_place ≠ 0 := hinj _ norm_nonneg_z
    have phi_is_injective : φ (X.D P.frame_K_of_other_place) ≠ 0 := hinj _ hDz
    have ha0 : X'.D P'.frame_K_of_other_place / P'.frame_K_of_other_place ≠ 0 := div_ne_zero h_frame_deriv_3 h_z_ne_zero_4
    obtain ⟨r, hr⟩ : ∃ r, r = X'.D P'.frame_K_of_other_place / P'.frame_K_of_other_place * φ P.frame_K_of_other_place / X'.D (φ P.frame_K_of_other_place) := ⟨_, rfl⟩
    have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (mul_ne_zero ha0 hu0) h_dual_deriv_3
    have neg_low_s : P'.to_fin_conversion r = 0 := by
      rw [hr, P'.valuation_div_subtracts hM (mul_ne_zero ha0 hu0) h_dual_deriv_3, hM L K' P' _ _ ha0 hu0,
        P'.valuation_div_subtracts hM h_frame_deriv_3 h_z_ne_zero_4, hz', hu]
      linarith [hK', h_alg_map_eq_4]
    have h_ring_map_eval := hC.residue_log_deriv L K' X' P' P'.frame_K_of_other_place h_z_ne_zero_4
    rw [hz', Int.cast_one] at h_ring_map_eval
    have independent_on_Z : P'.upper_tail_sup (-(X'.K P') - 1) (X'.D P'.frame_K_of_other_place / P'.frame_K_of_other_place) := by
      rw [P'.iff_le_valuation ha0, P'.valuation_div_subtracts hM h_frame_deriv_3 h_z_ne_zero_4, hz', h_alg_map_eq_4]
      linarith
    have h_forall_ideal_sheaf := hC.frame_eval_formula L K' X' P' (φ P.frame_K_of_other_place) _ hu independent_on_Z
    have coord_i_le_k_sq : P'.val r = 1 := by rw [hr, ← h_forall_ideal_sheaf, h_ring_map_eval]
    have fiber_product_construction : φ q * X'.D (φ X.x) ^ 2 * (P'.frame_K_of_other_place / X'.D P'.frame_K_of_other_place) ^ 2 =
        φ (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) * (r⁻¹) ^ 2 := by
      rw [hr, map_mul, map_pow, map_div₀, h_uniformizer]
      field_simp
    have hw : P.upper_tail_sup 0 (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) := by
      have h1 : (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero norm_nonneg_z hDz)
      rw [P.iff_le_valuation (mul_ne_zero zero_character_bounded_denominator h1), hM L K P _ _ zero_character_bounded_denominator h1, P.valuation_nat_pow_scales hM (div_ne_zero norm_nonneg_z hDz),
        P.valuation_div_subtracts hM norm_nonneg_z hDz, hz]
      rw [P.iff_le_valuation zero_character_bounded_denominator] at hq
      push_cast
      linarith [hK]
    have hw' : P'.upper_tail_sup 0 (φ (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2)) := by
      rcases hw with h | h
      · left; rw [h, map_zero]
      · right; rw [(pred_trace _).1]; exact h
    have h_upper_tail_4 : P'.upper_tail_sup 0 r⁻¹ := Or.inr (by rw [P'.valuation_inv_negates hM hr0, neg_low_s]; simp)
    have hri : P'.upper_tail_sup 0 (r⁻¹ ^ 2) := by
      right; rw [P'.valuation_nat_pow_scales hM (inv_ne_zero hr0), P'.valuation_inv_negates hM hr0, neg_low_s]; simp
    rw [fiber_product_construction, P'.valuation_val_mul hM hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hw' hri, (pred_trace _).2,
      P'.ring_hom_preserves_pow_discriminant_height_main hC h_upper_tail_4 2, P'.val_inverse hC hr0 neg_low_s, coord_i_le_k_sq]
    simp

end conjugated_derivation_isomorphism

theorem modular_axioms_imply_frame_compatibility : full_axioms_to_frame_compat_prop := by
  intro hC L K K' _ _ _ _ _ _ _ X X' φ
  exact ⟨conjugated_derivation_isomorphism.map_ne_x hC X X' φ, conjugated_derivation_isomorphism.expand_by_count hC X X' φ, fun P P' hP =>
    conjugated_derivation_isomorphism.var_selector hC X X' φ P P' (by subst hP; exact conjugated_derivation_isomorphism.sqrt_eight_lambda_eta hC φ P)⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
