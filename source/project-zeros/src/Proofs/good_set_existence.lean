module

public import Proofs.circuit_complexity_encoding_3
public import Proofs.circuit_complexity_encoding_10
import Proofs.lattice_matching_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section


theorem main_existence_with_good_set {𝓛 : complex_structure_circuit_complexity_encoding} {P : approx_params} {k nR z_j_not_in_T G q₀ u x : ℕ} {idx_2 : Bool → ℕ}
    {E : (𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties}
    {f : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → valuation_and_derivative_properties} (h : tensor_rank_existence P k P.σ nR z_j_not_in_T G q₀ u idx_2 E
      fun w : 𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' → polynomial_function (𝓛.l + 1) =>
        f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : idx_2 false ≤ card 𝓛.source_index_type) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T)
    (h3 : z_j_not_in_T ≤ G * (𝓛.option_eval_logheight * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.subexponential_growth ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.option_eval_logheight + 𝓛.rescale_modulus +
      (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 1)) *
        (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (z_sub_x_ne_zero : x ≤ 2 ^ 𝓛.T) :
    ∃ well_typed_assignment : good_pairing_structure 𝓛 x, ∀ L : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → valuation_and_derivative_properties, (∀ y, support_in_range 0 P.i₀ (L y)) →
      ∑ y, norm_from_origin P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L y) ≤ 2 ^ P.c →
      approx_mod_integer (2 * k / 2 ^ P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s) (phi_from_scaled P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H P.i₀ (∑ y, L y * f y))
        (phi_from_scaled P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (P.i₀ + k)
          (∑ y, L y * ∑ κ, of_submodule (well_typed_assignment.good κ) * (well_typed_assignment.existence_of_bound_constants κ).val E (𝓛.reindex_fn y))) := by
  obtain ⟨R, option_bool_fin_sum_type, _, _, approximation_step_frobenius_approximation_convergence, V, hR, h_integrally_closed, nilpotent_approx_bound, hS⟩ := h
  have hT : 1000000 ≤ 𝓛.T := le_trans (by norm_num) h5
  set A := 𝓛.k₀ + k + 𝓛.option_eval_logheight + 𝓛.rescale_modulus +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 1) with hA
  set q := q₀ + 10 * 𝓛.T with hq
  obtain ⟨hA1, hV, h_unique_2⟩ := lattice_matching_encoding.lower_bound_and_cardinality_inequalities hA.symm
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := lattice_matching_encoding.power_of_two_upper_bounds hA1 (by omega) (h7.trans z_sub_x_ne_zero)
  have nat_seq_to_real_seq : card (bool_vec 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  obtain ⟨mk_renaming_perm, c0, c1⟩ := lattice_matching_encoding.option_embedding_exists (option_bool_fin_sum_type := option_bool_fin_sum_type) (diagram_energy_bounds := Fin (2 * 𝓛.T)) (by simp; omega)
  obtain ⟨val_le_sup, tg, hF, hc, hw⟩ := hS false _ _ _ (lattice_matching_encoding.option_embedding_into_bool_sum_field (lattice_matching_encoding.equiv_product_swap 𝓛)) mk_renaming_perm _ q _
    (lattice_matching_encoding.none_maps_to_zero _) c0 h1 h_unique_2 (by simp; omega)
    ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))).trans a1) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ bool_vec 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by rw [nat_seq_to_real_seq]; omega)
  obtain ⟨existence_of_bound_constants, h_theta_param_2, bilinear_form_neg_left⟩ := lattice_matching_encoding.existence_of_structured_assignment
    (quadruple_with_auxiliary_type := fun κ => (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ approximation_step_frobenius_approximation_convergence fun r => κ (e r))
    c0 c1 (hF.reindex_2 fun r => e r) (fun κ hκ => hw _ (.inr hκ.2))
    (fun κ hκ => Nat.le_of_mul_le_mul_left ((hc _ hκ.2).trans h3) hG) hV a1 (by simp; omega) h4
  have ha : 50 * (card (bool_vec 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1) * (2 * 𝓛.T + 1 + 1) ≤
      150 * (A * 2 ^ 𝓛.T * q) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 50
      (by rw [nat_seq_to_real_seq]; omega : card (bool_vec 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1 ≤ 2 * (A * 2 ^ 𝓛.T)))
      (by omega : 2 * 𝓛.T + 1 + 1 ≤ q)
    nlinarith
  refine ⟨⟨_, fun κ => existence_of_bound_constants (Function.uncurry κ), fun κ hκ => (h_theta_param_2 _ hκ).1,
    (bilinear_form_neg_left.matrix_row_entry (expressible_with_equality_constraint.support_restriction_x e (w := 2 * 𝓛.T + 1) P.σ hR.1 (by rw [nat_seq_to_real_seq, pow_succ]; omega))).le
      ((lattice_matching_encoding.polynomial_degree_bound_lattice_matching_encoding (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (by omega) ha
        (hV.card_bound_large_sum (by omega))).trans ?_) fun _ => rfl⟩, fun L hL hL2 => ?_⟩
  · exact (Nat.mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ h7)
  convert lattice_matching_encoding.polynomial_evaluation_bound_lattice_matching_encoding hR hQ e L hL hL2 using 4 with y
  refine (Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun κ => ?_).symm
  simp only [Equiv.curry_apply, Function.uncurry_curry, of_submodule]
  split_ifs with hκ
  · rw [(h_theta_param_2 κ hκ).2]
  · simp

end
end entropy_decomposition_determinant.circuit_complexity_encoding
