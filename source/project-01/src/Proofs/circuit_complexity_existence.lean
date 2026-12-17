module

public import Proofs.circuit_complexity_encoding_2
public import Proofs.poly_circuit_encoding
import Proofs.lattice_matching_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem main_existence_theorem_circuit_complexity_encoding_2 {𝓛 : complex_structure_circuit_complexity_encoding} {P : approx_params} {k nR z_j_not_in_T G q₀ u x : ℕ} {idx_2 : Bool → ℕ} {E : (𝓛.sequence_growth_condition → F) → weight_data}
    {f : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → weight_data} (h : bounded_orbit_point P k P.σ nR z_j_not_in_T G q₀ u idx_2 E
      fun w : 𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' → galois_setting (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : idx_2 false ≤ card 𝓛.source_index_type) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : z_j_not_in_T ≤ G * (𝓛.poly_roots_set * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.quasi_norm_structure ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.poly_roots_set + 𝓛.hermitian_bilinear_form_pure + (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.primrec_family_exists + card 𝓛.quasi_norm_structure) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (z_sub_x_ne_zero : x ≤ 2 ^ 𝓛.T) :
    ∃ homogeneous_prime_annihilator : good_pairing_structure 𝓛 x, ∀ L : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → weight_data, (∀ y, support_in_range 0 P.i₀ (L y)) → ∑ y, hermitian_norm P.dual_basis_structure_galois_valuation_descent.D (L y) ≤ 2 ^ P.c →
      approx_mod_integer (2 * k / 2 ^ P.dual_basis_structure_galois_valuation_descent.s) (eval_with_bound P.dual_basis_structure_galois_valuation_descent.H P.i₀ (∑ y, L y * f y))
        (eval_with_bound P.dual_basis_structure_galois_valuation_descent.H (P.i₀ + k) (∑ y, L y * ∑ κ, is_unit_of_is_unit_submodule (homogeneous_prime_annihilator.good κ) * (homogeneous_prime_annihilator.build_chain_data κ).val E (𝓛.reindex_fn y))) := by
  obtain ⟨R, mu_bound_def, _, _, approximation_step_frobenius_approximation_convergence, V, h_sigma_8, hR, h_threshold_le_t, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.poly_roots_set + 𝓛.hermitian_bilinear_form_pure +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.primrec_family_exists + card 𝓛.quasi_norm_structure) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := lattice_matching_encoding.height_correction_term_height_correction_bilinear_congruence hA
  obtain ⟨h_log_le_transfer, hN, norm_inv_two_rat_le_one, hk⟩ := lattice_matching_encoding.power_of_two_bounds hA1 (by omega) (h7.trans z_sub_x_ne_zero)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨card_fin_func_bound, c0, c1⟩ := lattice_matching_encoding.exists_option_injection (mu_bound_def := mu_bound_def) (compatible_norm_map_structure := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨val_le_sup, tg, hF, hc, hw⟩ := hS false 𝓛.source_index_type _ _ (lattice_matching_encoding.option_embedding_into_bool_sum_field (lattice_matching_encoding.equiv_product_swap 𝓛)) card_fin_func_bound (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (lattice_matching_encoding.option_embedding_evaluates_to_zero_at_none _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ bool_vec 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let full_data_transcendence_bounded_freeness := fun κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ bounded_approximation_arrays.good_basis_data P.σ approximation_step_frobenius_approximation_convergence fun r => κ (e r)
  obtain ⟨build_chain_data, p1, p2⟩ := lattice_matching_encoding.main_construction_theorem_lattice_matching_encoding (full_data_transcendence_bounded_freeness := full_data_transcendence_bounded_freeness) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.multi_poly_index_map e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV h_log_le_transfer
    (by rw [Fintype.card_fin]; omega) h4
  have large_bound_formula : card (bool_vec 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have main_composite_result_height_bounds := p2.encoding_to (expressible_with_equality_constraint.support_constraint e (w := 2 * 𝓛.T + 1) P.σ h_sigma_8.1 (by rw [large_bound_formula, pow_succ]; omega))
  refine ⟨⟨fun κ => full_data_transcendence_bounded_freeness fun p => κ p.1 p.2, fun κ => build_chain_data fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    main_composite_result_height_bounds.le ?_ fun _ => rfl⟩, fun L l1 sum_type_cardinality_bound => ?_⟩
  · refine (lattice_matching_encoding.cardinality_upper_bound_lattice_matching_encoding (by omega) (by omega) ?_ (hV.card_complex_product_le_five_nq (by omega))).trans hx
    rw [large_bound_formula, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert lattice_matching_encoding.polynomial_method_key_inequality h_sigma_8 hQ e L l1 sum_type_cardinality_bound using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = is_unit_of_is_unit_submodule (full_data_transcendence_bounded_freeness κ) * (build_chain_data κ).val E _
    by_cases g : full_data_transcendence_bounded_freeness κ
    · rw [(p1 κ g).2]
    · rw [indicator_of_false g, zero_mul, zero_mul]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
