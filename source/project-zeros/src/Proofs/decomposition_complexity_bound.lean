module

public import Proofs.box_circuit_complexity
import Proofs.equivariant_decoding
import Proofs.nested_coproduct_case_analysis
import Proofs.role_dispatch_surjectivity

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

open bounded_approximation_arrays

def decomposition_property_circuit_complexity_encoding_3 (P : approx_params) (k σ₁ nR : ℕ) (perturbation_weight sz : Bool → ℕ) {X index_type_third_coproduct : Type} [Fintype X] [Fintype index_type_third_coproduct]
    (E : (index_type_third_coproduct → F) → valuation_and_derivative_properties) (f : (X → F) → valuation_and_derivative_properties) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → valuation_and_derivative_properties),
    constraint_satisfaction_property P k f approximation_step_frobenius_approximation_convergence V ∧
    card R ≤ nR ∧ ∀ lambda_at_least_100, ∃ auxiliary_structure_analytic_functions_and_graded_rings : ((R ⊕ X) ⊕ Fin (perturbation_weight lambda_at_least_100) × index_type_third_coproduct → F) → valuation_and_derivative_properties,
      expressible_by_small_circuit_val (sz lambda_at_least_100) auxiliary_structure_analytic_functions_and_graded_rings ∧ (∀ x, is_sign_type_value (auxiliary_structure_analytic_functions_and_graded_rings x)) ∧
      ∀ κ, lambda_at_least_100 = true ∨ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → ∀ x,
        V κ x = ∑ w, auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem decomposition_size_bound {P : approx_params} {k σ₁ nR z_j_not_in_T G q₀ u l Λ : ℕ} {idx_2 : Bool → ℕ} {X option_bool_fin_pair_type AuxiliaryDataStructure subexponential_growth : Type}
    [Fintype X] [Fintype option_bool_fin_pair_type] [Fintype AuxiliaryDataStructure] [Fintype subexponential_growth] (e : X ≃ option_bool_fin_pair_type × bool_vec l)
    {E : (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l → F) → valuation_and_derivative_properties} {f : (X → F) → valuation_and_derivative_properties}
    (h : tensor_rank_existence P k σ₁ nR z_j_not_in_T G q₀ u idx_2 E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (idx_2 b * (u + card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l)) + card X + 1) ≤ 2 ^ Λ)
    (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    decomposition_property_circuit_complexity_encoding_3 P k σ₁ nR idx_2 (fun b => 2 * idx_2 b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (idx_2 b * card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, option_bool_fin_sum_type, _, _, approximation_step_frobenius_approximation_convergence, V, hV, hR, h_threshold_le_t, hS⟩ := h
  let ε : (X → F) ≃ (option_bool_fin_pair_type → polynomial_function l) := (e.arrowCongr (Equiv.refl F)).trans (Equiv.curry _ _ _)
  have hX : card X = card (option_bool_fin_pair_type × bool_vec l) := Fintype.card_congr e
  have h_indicator_sum : card option_bool_fin_pair_type ≤ card X := by
    rw [hX, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨R, inferInstance, approximation_step_frobenius_approximation_convergence, fun κ x => V κ (ε x), ?_, hR, fun lambda_at_least_100 => ?_⟩
  · convert hV.option_equiv_index_type ε using 1
    funext x
    simp [ε]
  have hb := h1 lambda_at_least_100
  obtain ⟨supported_by_K_only, hL⟩ := option_injective_embedding_into_functions (A := option_bool_fin_pair_type) (K := Fin Λ) (by simp only [Fintype.card_fin]; omega)
  obtain ⟨mk_renaming_perm, hw⟩ := option_injective_embedding_into_functions (A := option_bool_fin_sum_type) (K := Fin Λ) (by simpa using h_threshold_le_t.trans_lt h2)
  obtain ⟨val_le_sup, tg, hF, -, intro_hypothesis⟩ := hS lambda_at_least_100 (Fin (idx_2 lambda_at_least_100)) (Fin Λ) (Fin Λ) supported_by_K_only mk_renaming_perm
    (idx_2 lambda_at_least_100 * u) (q₀ + 3 * Λ) Λ hL hw (by simp) (by simp) (by simp only [Fintype.card_fin]; omega)
    (by linarith [Nat.zero_le (idx_2 lambda_at_least_100 * card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l))]) h3
  have hI : card (name_consistent_decoding.state_with_optional_step (Fin (idx_2 lambda_at_least_100) × subexponential_growth) option_bool_fin_pair_type l) ≤ 2 ^ Λ := by
    refine (name_consistent_decoding.multilinear_index_card_bound (option_bool_fin_pair_type := option_bool_fin_pair_type) (source_index_type := Fin (idx_2 lambda_at_least_100)) (AuxiliaryDataStructure := AuxiliaryDataStructure) (subexponential_growth := subexponential_growth)
      (l := l)).trans ?_
    rw [Fintype.card_fin, ← hX]
    linarith [Nat.zero_le (idx_2 lambda_at_least_100 * u)]
  have hA : idx_2 lambda_at_least_100 * u * (q₀ + 3 * Λ) ^ 1020 ≤ 2 * idx_2 lambda_at_least_100 * u * (q₀ + 3 * Λ) ^ 1020 := by
    rw [mul_assoc 2, mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ two_pos
  let := Val.sub_base_case
  refine ⟨_, degree_monotone_circuit_complexity_encoding (name_consistent_decoding.multivariate_eval e hL hw hF hI) ?_, fun x => is_sign_type_value.of_submodule _, fun κ hκ x => ?_⟩
  · refine (Nat.add_le_add_right hA _).trans ?_
    rw [Fintype.card_fin, ← hX]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · exact name_consistent_decoding.expand_v_via_sum_product (intro_hypothesis κ hκ) (ε x)

theorem decomposition_implies_complexity_bound [Val] {P : approx_params} {k σ₁ nR T weight_bracket_coefficients x : ℕ} {perturbation_weight sz : Bool → ℕ} {X index_type_third_coproduct Q : Type}
    [Fintype X] [Fintype index_type_third_coproduct] [Fintype Q] {E : (index_type_third_coproduct → F) → valuation_and_derivative_properties} {f : (X → F) → valuation_and_derivative_properties}
    (h : decomposition_property_circuit_complexity_encoding_3 P k σ₁ nR perturbation_weight sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (weight_bracket_coefficients * 2 ^ T))
    (h3 : (card Q + weight_bracket_coefficients + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    box_property_definition P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + perturbation_weight false * card index_type_third_coproduct + nR + (k + 1) * T) +
                            weight_bracket_coefficients * (sz true + perturbation_weight true * card index_type_third_coproduct + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4,
                            x * T ^ 2,
                            card Q * (nR + perturbation_weight false * card index_type_third_coproduct + 3 * T) + weight_bracket_coefficients * (nR + card X + perturbation_weight true * card index_type_third_coproduct + 3 * T)⟩
      (product_of_evaluations_circuit_complexity_encoding (T := T) (J := Q) f)
      (both (product_no_Q_index (J := Q ⊕ Fin weight_bracket_coefficients) (coproduct_type := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (product_of_evaluations_circuit_complexity_encoding (J := Q × Fin (perturbation_weight false) ⊕ Fin weight_bracket_coefficients × Fin (perturbation_weight true)) E)) := by
  obtain ⟨R, _, approximation_step_frobenius_approximation_convergence, V, hV, hR, h⟩ := h
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left weight_bracket_coefficients hR
  have tuple_x : card (bool_vec T × Fin weight_bracket_coefficients) = weight_bracket_coefficients * 2 ^ T := by simp [mul_comm]
  have hW : weight_bracket_coefficients ≤ 2 ^ T := by
    have := Nat.le_mul_of_pos_right weight_bracket_coefficients (pow_pos (by omega : 0 < T) 5)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  open combined_choice_construction in
  refine ⟨witt_verschiebung_filtration Q (Fin weight_bracket_coefficients) R X (Fin T ⊕ Fin T) (Fin (perturbation_weight false)) (Fin (perturbation_weight true)) index_type_third_coproduct, inferInstance,
    int_valuation (sign_to_pair finSumFinEquiv) approximation_step_frobenius_approximation_convergence P.σ σ₁ R₀ R₁, combine_cases_map e, ?_,
    (cardinality_bound_result hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl
      fun _ _ => rfl,
    fun z => ⟨by simpa using (cd_preserves_property s₀ s₁ z).ball_bounds, (cd_preserves_property s₀ s₁ z).bounded_complexity_in_range⟩,
    evaluation_surjective_on_polynomial_space e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T),
      Nat.mul_le_mul_left weight_bracket_coefficients (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      nlinarith [Nat.mul_le_mul_left k (by nlinarith : (T + 1) ^ 2 ≤ 4 * T ^ 2)]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c,
      2 * k * (T + 1) ^ 2 = d,
      perturbation_weight false * card index_type_third_coproduct = u, perturbation_weight true * card index_type_third_coproduct = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm weight_bracket_coefficients, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := bool_vec T × Q)
      (by simpa [mul_comm] using h1)
      (fun (_ : bool_vec T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => is_sign_type_value.stab_one.bounded_complexity_in_range) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [product_of_evaluations_circuit_complexity_encoding, Fintype.prod_prod_type]
    · open combined_choice_construction in
      rw [main_counting_identity_combined_choice_construction_3 hV.1 (tuple_x ▸ h2)
        (encoding_injective_on_range _ (by rw [tuple_x, pow_add]; exact Nat.mul_le_mul_right _ hW)) e h0
        (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      simp

def sign_type_with_integer (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (fin_function_fin_equiv_combinatorics v : ℤ) - 2 ^ d)

theorem key_value_decomposition [V : Val] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {T i c h D₁ m d k W : ℕ} {J index_type_third_coproduct : Type} [Fintype J] [Fintype index_type_third_coproduct]
    {E : (index_type_third_coproduct → F) → valuation_and_derivative_properties}
    (hE : ∀ x, norm_from_origin D₁ (E x) ≤ 2 ^ m ∧ support_in_range 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D)
    (hV : ∀ j ≤ i, V.compatibility_condition_extension_data_boundedness j (sign_type_with_integer d)) (h3 : card index_type_third_coproduct + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h) :
    box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (product_of_evaluations_circuit_complexity_encoding (T := T) (J := J) E)
      (product_without_bool_split (Q := Fin W) (J := Fin (2 ^ (2 * k))) (coproduct_type := Fin (k - 2)) (Kv := Fin 2)) := by
  exact sign_type_construction.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end entropy_decomposition_determinant.circuit_complexity_encoding
