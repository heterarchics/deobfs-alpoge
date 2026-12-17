import Proofs.spectral_sl2_triple
import Proofs.commutator_trace_bounds
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

theorem implies_spectral_sl2_analytic_3 : spectral_decomposition_axioms → matrix_embedding_properties_fock_space_operator_algebra_3 → matrix_orthogonal_commutator_bound := by
  intro pl family_restrict_to_inl n r p N T Y subring_of_pairs hN wt on sp
  obtain ⟨commutator_maps_B_to_L, v⟩ := family_restrict_to_inl r
  have compact_support_fderiv_norm : ∀ X : Matrix (Fin r) (Fin r) ℂ, ‖to_int_finsupp X‖ ^ 2 = (trace (Xᴴ * X)).re := fun X => by
    rw [← (v X X).1]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (to_int_finsupp X)).symm
  obtain ⟨-, p2, main_composite_result_height_bounds, -⟩ := pl (Matrix (Fin r) (Fin r) ℂ) n N
  obtain ⟨field_extension_valuation_closure, -, existence_of_t_and_pi, ev_negation_identity, -⟩ := main_composite_result_height_bounds subring_of_pairs
  have he : ∀ k, (probability_x n k N)ᴴ = probability_x n k N := (p2 (fun x x' => xᴴ = x') N conjTranspose_one hN (by
    rintro x _ y _ rfl rfl
    exact ⟨conjTranspose_add x y, conjTranspose_mul x y⟩) (by
    rintro c x _ rfl
    exact (conjTranspose_smul (c : ℂ) x).trans (congrArg (· • xᴴ) (Complex.conj_ofReal c)))).1
  have box_power : ‖to_int_finsupp N‖ ^ 2 ≤ (n : ℝ) ^ 2 * r := by
    rw [compact_support_fderiv_norm, hN]
    refine valuation_etale_compatibility.trace_bound_from_graded_decomposition (P := fun k => probability_x n k N) existence_of_t_and_pi ev_negation_identity fun k => (sq_nonneg ‖to_int_finsupp (probability_x n k N)‖).trans_eq ?_
    rw [compact_support_fderiv_norm, he, field_extension_valuation_closure, if_pos rfl]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 sp
  have e : ∑ a, c a • Y a = T := commutator_maps_B_to_L.1 (by simpa only [map_sum, map_smul] using hc)
  have e2 : to_int_finsupp (Tᴴ * T - T * Tᴴ) = ∑ a, c a • to_int_finsupp (Tᴴ * Y a - Y a * Tᴴ) := by
    have h := valuation_etale_compatibility.double_commutator_map Tᴴ c Y
    rw [e] at h
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have box_scalar_multiple := valuation_etale_compatibility.cons_bit on (fun a => to_int_finsupp (Tᴴ * Y a - Y a * Tᴴ)) c
  rw [hc, ← e2] at box_scalar_multiple
  have card_le_two_pow_threshold : 2 * ‖to_int_finsupp T‖ ^ 2 ≤ ‖to_int_finsupp N‖ * ‖to_int_finsupp (Tᴴ * T - T * Tᴴ)‖ := by
    refine le_trans (le_of_eq ?_) (re_inner_le_norm (𝕜 := ℂ) _ _)
    rw [(v _ _).1, hN, valuation_etale_compatibility.trace_integrality_bound_valuation_integrality_bounds_5 wt, compact_support_fderiv_norm]
    simp
  exact valuation_etale_compatibility.le_of_le_default (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _) card_le_two_pow_threshold box_power box_scalar_multiple

end ideal_saturation_main_theorems.spectral_sl2_analytic
