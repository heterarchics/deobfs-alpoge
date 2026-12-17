module

public import Proofs.multilinear_expansion_bound
public import Proofs.polynomial_method_existence
import Proofs.simulatability_composite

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

def tensor_decomposition_property_circuit_complexity_encoding {option_bool_fin_pair_type option_bool_fin_sum_type source_index_type AuxiliaryDataStructure subexponential_growth : Type} [Fintype option_bool_fin_sum_type] [Fintype source_index_type] {l : ℕ}
    (E : (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l → F) → valuation_and_derivative_properties)
    (val_le_sup : source_index_type → AuxiliaryDataStructure → F) (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) (v : (option_bool_fin_pair_type → polynomial_function l) → valuation_and_derivative_properties) : Prop :=
  (∀ o, ∃! s : source_index_type × subexponential_growth, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : source_index_type × subexponential_growth, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some
      (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : option_bool_fin_sum_type → polynomial_function l, of_submodule (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (val_le_sup j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def tensor_eval_helper {option_bool_fin_pair_type option_bool_fin_sum_type source_index_type AuxiliaryDataStructure subexponential_growth theta_shifted_by_characteristic diagram_energy_bounds : Type} (supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (mk_renaming_perm : Option option_bool_fin_sum_type → diagram_energy_bounds → F)
    (val_le_sup : source_index_type → AuxiliaryDataStructure → F)
    (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) (y : source_index_type × (AuxiliaryDataStructure ⊕ subexponential_growth × (theta_shifted_by_characteristic ⊕ diagram_energy_bounds ⊕ Unit))) : F :=
  y.2.elim (val_le_sup y.1) fun z => z.2.elim (supported_by_K_only ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (mk_renaming_perm (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      of_submodule (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def tensor_rank_existence (P : approx_params) (k σ₁ nR z_j_not_in_T G q₀ u : ℕ) (idx_2 : Bool → ℕ) {option_bool_fin_pair_type AuxiliaryDataStructure subexponential_growth : Type} [Fintype option_bool_fin_pair_type]
    [Fintype subexponential_growth] {l : ℕ}
    (E : (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l → F) → valuation_and_derivative_properties) (f : (option_bool_fin_pair_type → polynomial_function l) → valuation_and_derivative_properties) : Prop :=
  ∃ (R option_bool_fin_sum_type : Type) (_ : Fintype R) (_ : Fintype option_bool_fin_sum_type) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool))
      (V : (R → F) → (option_bool_fin_pair_type → polynomial_function l) → valuation_and_derivative_properties),
    constraint_satisfaction_property P k f approximation_step_frobenius_approximation_convergence V ∧ card R ≤ nR ∧ card option_bool_fin_sum_type ≤ nR ∧
    ∀ (lambda_at_least_100 : Bool) (source_index_type theta_shifted_by_characteristic diagram_energy_bounds : Type) [Fintype source_index_type] [Fintype theta_shifted_by_characteristic] [Fintype diagram_energy_bounds]
        (supported_by_K_only : Option option_bool_fin_pair_type ↪ (theta_shifted_by_characteristic → F))
      (mk_renaming_perm : Option option_bool_fin_sum_type ↪ (diagram_energy_bounds → F)) (N q σ : ℕ), supported_by_K_only none = 0 → mk_renaming_perm none = 0 → idx_2 lambda_at_least_100 ≤ card source_index_type
                        → card source_index_type * u ≤ N →
      q₀ + card theta_shifted_by_characteristic + card diagram_energy_bounds + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (val_le_sup : (R → F) → source_index_type → AuxiliaryDataStructure → F) (tg : (R → F) → source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)),
        expressible_with_equality_constraint (N * q ^ 1020) (fun κ => tensor_eval_helper supported_by_K_only mk_renaming_perm (val_le_sup κ) (tg κ)) ∧
        (∀ κ, good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → G * #{s : source_index_type × subexponential_growth | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ z_j_not_in_T) ∧
        ∀ κ, lambda_at_least_100 = true ∨ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → tensor_decomposition_property_circuit_complexity_encoding E (val_le_sup κ) (tg κ) (V κ)

private def eval_option_sum_target {option_bool_fin_pair_type option_bool_fin_sum_type theta_shifted_by_characteristic diagram_energy_bounds : Type} (supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (mk_renaming_perm : Option option_bool_fin_sum_type → diagram_energy_bounds → F)
    (o : Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) : theta_shifted_by_characteristic ⊕ diagram_energy_bounds ⊕ Unit → F :=
  Sum.elim (supported_by_K_only (o.bind Sum.getLeft?)) (Sum.elim (mk_renaming_perm ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    of_submodule ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma tensor_eval_none_is_zero {option_bool_fin_pair_type option_bool_fin_sum_type theta_shifted_by_characteristic diagram_energy_bounds : Type} {supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F} {mk_renaming_perm : Option option_bool_fin_sum_type → diagram_energy_bounds → F}
    (hL : supported_by_K_only none = 0) (hw : mk_renaming_perm none = 0) : eval_option_sum_target supported_by_K_only mk_renaming_perm none = 0 := by
  funext z; rcases z with z | z | z <;> simp [eval_option_sum_target, hL, hw, negative_eq_zero]

private lemma tensor_eval_unfold {option_bool_fin_pair_type option_bool_fin_sum_type source_index_type AuxiliaryDataStructure subexponential_growth theta_shifted_by_characteristic diagram_energy_bounds : Type} (supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F)
    (mk_renaming_perm : Option option_bool_fin_sum_type → diagram_energy_bounds → F)
    (val_le_sup : source_index_type → AuxiliaryDataStructure → F) (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) :
    tensor_eval_helper supported_by_K_only mk_renaming_perm val_le_sup tg = fun y => y.2.elim (val_le_sup y.1) fun z => eval_option_sum_target supported_by_K_only mk_renaming_perm (tg y.1 z.1) z.2 := rfl

private lemma tensor_decomposition_from_struct {l a index_degree J M γ : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (a + 1))
    {cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C option_bool_fin_pair_type option_bool_fin_sum_type source_index_type : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype option_bool_fin_sum_type] [Fintype source_index_type]
    {st : X → Λ → Option (Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool))} {op : X → C → (Λ → polynomial_function l) → valuation_and_derivative_properties}
        {v : (option_bool_fin_pair_type → polynomial_function l) → valuation_and_derivative_properties}
    (h : valid_partition_condition_cone_pairing_decomposition.unique_preimage_property γ st op source_index_type J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (base_result_concludes_main_package : ∀ v c, op v c = 1 ∨ 𝓜.augmented_predicate Λ (op v c))
        (opaque_X_property_from_group_data : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (divisibility_property_for_object : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (boolean_component_weight : ∀ x, v x = ∑ y : option_bool_fin_sum_type → polynomial_function l, of_submodule
                              (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, valid_partition_condition_cone_pairing_decomposition.local_partition_function st op (Sum.elim x fun t => y t.1) v) :
    tensor_decomposition_property_circuit_complexity_encoding (product_over_sigma_def e cd J M γ) (valid_partition_condition_cone_pairing_decomposition.eval_lookup_function_definition (source_index_type := source_index_type) e cd γ st op cl) (valid_partition_condition_cone_pairing_decomposition.decode_pair_dyadic_decoding γ st op) v := by
  refine ⟨fun o => valid_partition_condition_cone_pairing_decomposition.unique_preimage_lift h (opaque_X_property_from_group_data o), fun t => (divisibility_property_for_object t).imp
    (fun h' b => valid_partition_condition_cone_pairing_decomposition.unique_preimage_lift h (h' b)) fun h' b => (valid_partition_condition_cone_pairing_decomposition.nonexistence_equivalence h _).2 (h' b),
    fun x => ?_⟩
  simp_rw [boolean_component_weight, valid_partition_condition_cone_pairing_decomposition.nonexistence_equivalence h, valid_partition_condition_cone_pairing_decomposition.global_product_formula e cd h hl hc h0 hγ base_result_concludes_main_package]

private lemma weighted_sum_bound_circuit_complexity_encoding {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C option_bool_fin_pair_type option_bool_fin_sum_type : Type} [Fintype X]
    [Fintype Λ] [Fintype C]
    [Fintype option_bool_fin_pair_type] {st : X → Λ → Option (Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type))} {op : X → C → (Λ → polynomial_function l) → valuation_and_derivative_properties}
    (hX : 2 ^ I * card X ≤ a * n) (opaque_X_property_from_group_data : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + count_ones (valid_partition_condition_cone_pairing_decomposition.state_operation_predicate st op v true)) + count_ones (valid_partition_condition_cone_pairing_decomposition.state_operation_predicate st op v false)) ≤
      a * (I + 2) * n + γ * card option_bool_fin_pair_type := by
  have := valid_partition_condition_cone_pairing_decomposition.cardinality_bound_inl_inr opaque_X_property_from_group_data
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, valid_partition_condition_cone_pairing_decomposition.false_branch_weight_sum, valid_partition_condition_cone_pairing_decomposition.true_branch_weight_sum, sum_const,
    card_univ, smul_eq_mul, mul_one]
  nlinarith [Nat.mul_le_mul_left γ this, (Nat.mul_le_mul_right _ hG).trans hX,
      (Nat.mul_le_mul_right _ hG).trans h2]

theorem sequence_finset {l a a' index_degree I n₀ k σ₁ J M γ : ℕ} {𝓜 : decision_tree_structure l} {P : approx_params}
    (e : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (a' + 1))
    {cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {option_bool_fin_pair_type : Type} [Fintype option_bool_fin_pair_type]
    {f : (option_bool_fin_pair_type → polynomial_function l) → valuation_and_derivative_properties} (h : polynomial_method_existence 𝓜 P k σ₁ a I n₀ f) (left_kernel_of_one_minus_eps : J = a * I + 1) (hγ : 1 ≤ γ)
        (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (idx_2 : Bool → ℕ)
        (h2 : 2 * (a * (I + 2) * n₀ + γ * card option_bool_fin_pair_type) ≤ idx_2 false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ idx_2 true * 2 ^ M) :
    tensor_rank_existence P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I)
        (10 ^ 5 + 4 * 2 ^ J * γ + index_degree + (a' + 1) * (l + J)) (2 ^ M) idx_2
      (product_over_sigma_def e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, option_bool_fin_sum_type, _, _, _, _, _, st, op, approximation_step_frobenius_approximation_convergence, V, hR, hcR, h_threshold_le_t, hX, hΛ, hC, hst, base_result_concludes_main_package, successor_case,
    hgd, opaque_X_property_from_group_data, divisibility_property_for_object, hV⟩ := h
  refine ⟨R, option_bool_fin_sum_type, inferInstance, inferInstance, approximation_step_frobenius_approximation_convergence, V, hR, hcR, h_threshold_le_t,
    fun lambda_at_least_100 source_index_type theta_shifted_by_characteristic diagram_energy_bounds _ _ _ supported_by_K_only mk_renaming_perm N q σ hL hw hcap hN hq hσ hq₀ => ?_⟩
  have h_analytic_at : card X ≤ a * n₀ := le_trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) hX
  have one_point_weighted_sum_probabilistic_independence_bounds : 0 < 2 ^ (a * I) := by positivity
  have card_sum_bound : card (C ⊕ Λ) ≤ 2 ^ J := by rw [Fintype.card_sum, left_kernel_of_one_minus_eps, pow_succ]; omega
  obtain ⟨cl, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := option_injective_embedding_into_functions (A := Λ) (K := Fin J) (by rw [Fintype.card_fin, left_kernel_of_one_minus_eps, pow_succ]; omega)
  have h_exp_decay_bound : card X ≤ card source_index_type * 2 ^ M := by
    cases lambda_at_least_100
    · refine Nat.le_of_mul_le_mul_right (c := γ) ?_ hγ
      linarith [Nat.mul_le_mul_right (card X) hG, Nat.mul_le_mul_right (2 ^ M * γ) hcap,
        Nat.zero_le (a * I * n₀), Nat.zero_le (γ * card option_bool_fin_pair_type)]
    · linarith [Nat.mul_le_mul_left (a * n₀) (Nat.one_le_two_pow (n := a * I)),
        Nat.mul_le_mul_right (2 ^ M) hcap]
  have hpk : ∀ κ, lambda_at_least_100 = true ∨ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → valid_partition_condition_cone_pairing_decomposition.unique_preimage_property γ (st · · κ) (op · · κ) source_index_type J M := by
    refine fun κ hκ => valid_partition_condition_cone_pairing_decomposition.main_bound_under_hypothesis hγ h1 card_sum_bound ?_
    cases lambda_at_least_100
    · obtain ⟨g1, g2⟩ := hgd κ (by simpa using hκ)
      have := weighted_sum_bound_circuit_complexity_encoding (st := (st · · κ)) (op := (op · · κ)) hG hX (opaque_X_property_from_group_data κ) g1 (by convert g2)
      linarith [Nat.mul_le_mul_right (2 ^ M * γ) hcap]
    · have := valid_partition_condition_cone_pairing_decomposition.weighted_sum_bound_dyadic_decoding_3 (st := (st · · κ)) (op := (op · · κ)) hγ (Z := 2 ^ (a * I)) one_point_weighted_sum_probabilistic_independence_bounds
        (by rw [Fintype.card_sum]; omega)
      linarith [Nat.mul_le_mul_right (5 * 2 ^ (a * I) * γ) h_analytic_at, Nat.mul_le_mul_right γ h3,
        Nat.mul_le_mul_right (2 ^ M * γ) hcap, Nat.zero_le (a * n₀ * 2 ^ (a * I) * γ)]
  refine ⟨fun κ => valid_partition_condition_cone_pairing_decomposition.eval_lookup_function_definition e cd γ (st · · κ) (op · · κ) cl,
    fun κ => valid_partition_condition_cone_pairing_decomposition.decode_pair_dyadic_decoding γ (st · · κ) (op · · κ), ?_, fun κ hg => ?_,
    fun κ hκ => tensor_decomposition_from_struct e hc h0 hγ (hpk κ hκ) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (successor_case · · κ) (opaque_X_property_from_group_data κ) (divisibility_property_for_object κ) (hV κ)⟩
  · rw [mul_assoc 4] at hq hq₀
    rw [mul_add] at hq
    have reduction_coordinate_height_dichotomy : card (index_type_sum_product index_degree l (a' + 1) J) + card (theta_shifted_by_characteristic ⊕ diagram_energy_bounds ⊕ Unit) ≤ q := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
    exact valid_partition_condition_cone_pairing_decomposition.simulatability_main_composite (q := q) e cd hst base_result_concludes_main_package left_kernel_of_one_minus_eps hΛ hC cl (tensor_eval_none_is_zero hL hw) hγ h1 hN
      (h_exp_decay_bound.trans hN) (by omega) reduction_coordinate_height_dichotomy (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hgd κ hg).2
    convert valid_partition_condition_cone_pairing_decomposition.cardinality_bound_via_state (st := (st · · κ)) (op := (op · · κ)) (hpk κ (.inr hg))
        (Sum.inr (α := option_bool_fin_pair_type))

end
end entropy_decomposition_determinant.circuit_complexity_encoding
