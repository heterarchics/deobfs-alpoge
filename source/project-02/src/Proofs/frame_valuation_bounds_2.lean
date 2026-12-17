import Proofs.valuation_bound_algebra

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_bounds_and_frames
open reduced_basis_valuation divisor_valuation_degree
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem frame_element_not_in_algebraic_image (X : Frame k K) : ∀ c : k, X.x ≠ algebraMap k K c := by
  intro c h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem eval_ratio_nonzero (X : Frame k K) : X.x ≠ 0 := by
  have := frame_element_not_in_algebraic_image X 0
  rwa [map_zero] at this

include L

theorem frame_derivation_existence (X : Frame k K) (P : valuation_subring_data_reduced_basis_valuation k K) : ∃ (z : K) (h_structure : Derivation k K K),
    P.to_fin_conversion z = 1 ∧ h_structure z = 1 ∧ (∀ f, X.D f = X.D z * h_structure f) ∧ X.K P = -P.to_fin_conversion (X.D z) := by
  obtain ⟨z, hz⟩ := L.h_val_surjective k K P
  obtain ⟨h_structure, hDz⟩ := L.exists_derivation_unit k K z (unit_not_scalar L hz)
  refine ⟨z, h_structure, hz, hDz, fun f => ?_, L.frame_k_formula k K X P z hz⟩
  have h := L.derivation_scaling_value k K h_structure X.D z hDz
  conv_lhs => rw [h]
  rw [Derivation.smul_apply, smul_eq_mul]

theorem height_one_valuation_one (P : valuation_subring_data_reduced_basis_valuation k K) : P.to_fin_conversion (1 : K) = 0 := by
  have := L.trivial_on_base k K P 1 one_ne_zero
  rwa [map_one] at this

theorem frame_K_bound_by_valuation_x (X : Frame k K) (P : valuation_subring_data_reduced_basis_valuation k K) :
    max 0 (-X.K P) ≤ 2 * max 0 (-P.to_fin_conversion X.x) ∧ (X.K P < 0 → P.to_fin_conversion X.x < 0) := by
  obtain ⟨z, h_structure, hz, hDz, nat_degree_eq_d, hK⟩ := frame_derivation_existence L X P
  have h1 : X.D z * h_structure X.x = 1 := by rw [← nat_degree_eq_d]; exact X.hD
  have ha : X.D z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hb : h_structure X.x ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h2 := L.valuation_log_index_multiplicative_height_valuation_decompositio k K P _ _ ha hb
  rw [h1, height_one_valuation_one L] at h2
  have hx := eval_ratio_nonzero X
  by_cases h0 : 0 ≤ P.to_fin_conversion X.x
  · have h3 := div_by_t_stays_in_ring L hz h_structure hDz (Or.inr h0 : P.upper_tail_sup 0 X.x)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun h => absurd h (by omega)⟩
    simp only [max_def]; split_ifs <;> omega
  · have h3 := derivation_valuation_bound_valuation_bounds_and_frames L hz h_structure hDz hx
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun _ => by omega⟩
    simp only [max_def]; split_ifs <;> omega

theorem frame_valuation_D_bound (X : Frame k K) (P : valuation_subring_data_reduced_basis_valuation k K) {f : K} (hf : f ≠ 0) (hD : X.D f ≠ 0) :
    max 0 (-P.to_fin_conversion (X.D f)) ≤ max 0 (X.K P) + 2 * max 0 (-P.to_fin_conversion f) := by
  obtain ⟨z, h_structure, hz, hDz, nat_degree_eq_d, hK⟩ := frame_derivation_existence L X P
  rw [nat_degree_eq_d] at hD ⊢
  have ha : X.D z ≠ 0 := (mul_ne_zero_iff.mp hD).1
  have hb : h_structure f ≠ 0 := (mul_ne_zero_iff.mp hD).2
  rw [L.valuation_log_index_multiplicative_height_valuation_decompositio k K P _ _ ha hb]
  by_cases h0 : 0 ≤ P.to_fin_conversion f
  · have h3 := div_by_t_stays_in_ring L hz h_structure hDz (Or.inr h0 : P.upper_tail_sup 0 f)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega
  · have h3 := derivation_valuation_bound_valuation_bounds_and_frames L hz h_structure hDz hf
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega

end bounded_height_framework.algebraic_independence_bounding.valuation_bounds_and_frames
