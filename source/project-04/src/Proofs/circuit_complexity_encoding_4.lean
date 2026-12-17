module

public import Proofs.box_combinatorics
import Proofs.name_consistent_eval
import Proofs.nested_coproduct_cases
import Proofs.surjective_role_dispatch

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open bounded_approximation_arrays

def decomposition_property_circuit_complexity_encoding_2 (P : approx_params) (k σ₁ nR : ℕ) (perturbation_weight sz : Bool → ℕ) {X index_type_third_coproduct : Type} [Fintype X] [Fintype index_type_third_coproduct] (E : (index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2)
    (f : (X → F) → main_structure_valuation_derivation_bounds_2) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → main_structure_valuation_derivation_bounds_2), main_data_structure_main_implication_chain_2 P k f approximation_step_frobenius_approximation_convergence V ∧
    card R ≤ nR ∧ ∀ sigma_tendsto_at_top, ∃ auxiliary_structure_analytic_functions_and_graded_rings : ((R ⊕ X) ⊕ Fin (perturbation_weight sigma_tendsto_at_top) × index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2, expressible_by_small_circuit_val (sz sigma_tendsto_at_top) auxiliary_structure_analytic_functions_and_graded_rings ∧ (∀ x, is_sign_type_value (auxiliary_structure_analytic_functions_and_graded_rings x)) ∧
      ∀ κ, sigma_tendsto_at_top = true ∨ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → ∀ x,
        V κ x = ∑ w, auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem decomposition_existence_circuit_complexity_encoding_2 {P : approx_params} {k σ₁ nR z_j_not_in_T G q₀ u l Λ : ℕ} {idx_2 : Bool → ℕ} {X delta_integrality_condition AuxiliaryDataStructure subexponential_growth : Type} [Fintype X] [Fintype delta_integrality_condition]
    [Fintype AuxiliaryDataStructure] [Fintype subexponential_growth] (e : X ≃ delta_integrality_condition × bool_vec l) {E : (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l → F) → main_structure_valuation_derivation_bounds_2} {f : (X → F) → main_structure_valuation_derivation_bounds_2}
    (h : is_local_section_tuple P k σ₁ nR z_j_not_in_T G q₀ u idx_2 E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (idx_2 b * (u + card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    decomposition_property_circuit_complexity_encoding_2 P k σ₁ nR idx_2 (fun b => 2 * idx_2 b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (idx_2 b * card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, mu_bound_def, _, _, approximation_step_frobenius_approximation_convergence, V, h_sigma_8, hR, h_threshold_le_t, H⟩ := h
  have hX : card X = card (delta_integrality_condition × bool_vec l) := Fintype.card_congr e
  let ε : (X → F) ≃ (delta_integrality_condition → boolean_formula l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, approximation_step_frobenius_approximation_convergence, fun κ x => V κ (ε x), ?_, hR, fun sigma_tendsto_at_top => ?_⟩
  · simpa [ε] using h_sigma_8.lift_equiv_unique ε
  have h1 := h1 sigma_tendsto_at_top
  rw [mul_add (idx_2 sigma_tendsto_at_top)] at h1
  have h_indicator_sum : card delta_integrality_condition ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨supported_by_K_only, h0⟩ := option_injective_embedding_into_functions (A := delta_integrality_condition) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨nat_div_ceil_inequality, k_nonneg⟩ := option_injective_embedding_into_functions (A := mu_bound_def) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨val_le_sup, tg, hF, -, intro_hypothesis⟩ := H sigma_tendsto_at_top (Fin (idx_2 sigma_tendsto_at_top)) (Fin Λ) (Fin Λ) supported_by_K_only nat_div_ceil_inequality (idx_2 sigma_tendsto_at_top * u) (q₀ + 3 * Λ) Λ h0 k_nonneg
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := name_consistent_decoding.tree_cardinality_bound (delta_integrality_condition := delta_integrality_condition) (source_index_type := Fin (idx_2 sigma_tendsto_at_top)) (AuxiliaryDataStructure := AuxiliaryDataStructure) (subexponential_growth := subexponential_growth) (l := l)
  have h_flat_inequality := name_consistent_decoding.multivariate_eval e h0 k_nonneg hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at h_flat_inequality
  refine ⟨_, @degree_monotone_circuit_complexity_encoding .valuation_trivial _ _ _ _ h_flat_inequality ?_, fun _ => is_sign_type_value.ite_one_zero _, fun κ hκ x => name_consistent_decoding.expand_via_constraints (intro_hypothesis κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem main_complexity_bound_circuit_complexity_encoding_2 [Val] {P : approx_params} {k σ₁ nR T weight_bracket_coefficients x : ℕ} {perturbation_weight sz : Bool → ℕ} {X index_type_third_coproduct Q : Type} [Fintype X] [Fintype index_type_third_coproduct]
    [Fintype Q] {E : (index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2} {f : (X → F) → main_structure_valuation_derivation_bounds_2} (h : decomposition_property_circuit_complexity_encoding_2 P k σ₁ nR perturbation_weight sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (weight_bracket_coefficients * 2 ^ T))
    (h3 : (card Q + weight_bracket_coefficients + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    extended_structure_with_deg_bound P.dual_pair_separation P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + perturbation_weight false * card index_type_third_coproduct + nR + (k + 1) * T) +
                                      weight_bracket_coefficients * (sz true + perturbation_weight true * card index_type_third_coproduct + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
                                      card Q * (nR + perturbation_weight false * card index_type_third_coproduct + 3 * T) + weight_bracket_coefficients * (nR + card X + perturbation_weight true * card index_type_third_coproduct + 3 * T)⟩
      (product_of_evaluations_circuit_complexity_encoding (T := T) (J := Q) f) (both (product_no_Q_index (J := Q ⊕ Fin weight_bracket_coefficients) (coproduct_type := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (product_of_evaluations_circuit_complexity_encoding (J := Q × Fin (perturbation_weight false) ⊕ Fin weight_bracket_coefficients × Fin (perturbation_weight true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  main_complexity_theorem_circuit_complexity_encoding_2 hV hR H h0 hT h1 h2 h3 h4 h5

def sign_type_with_integer (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (fin_function_fin_equiv_combinatorics v : ℤ) - 2 ^ d)

theorem encoding_key_value [V : Val] {dual_pair_separation : Frame} {T i c h D₁ m d k W : ℕ} {J index_type_third_coproduct : Type} [Fintype J] [Fintype index_type_third_coproduct] {E : (index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2}
    (hE : ∀ x, norm_from_origin D₁ (E x) ≤ 2 ^ m ∧ support_in_range 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ dual_pair_separation.D)
    (hV : ∀ j ≤ i, V.compatibility_condition_extension_data_boundedness j (sign_type_with_integer d)) (h3 : card index_type_third_coproduct + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : dual_pair_separation.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + dual_pair_separation.s ≤ h) :
    extended_structure_with_deg_bound dual_pair_separation i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (product_of_evaluations_circuit_complexity_encoding (T := T) (J := J) E)
      (product_without_bool_split (Q := Fin W) (J := Fin (2 ^ (2 * k))) (coproduct_type := Fin (k - 2)) (Kv := Fin 2)) :=
  sign_type_construction.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end entropy_decomposition_determinant.circuit_complexity_encoding
