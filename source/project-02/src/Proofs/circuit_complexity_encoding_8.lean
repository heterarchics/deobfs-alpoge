module

public import Proofs.multilinear_satisfying_assignment
public import Proofs.core_decomposition_exists
import Proofs.state_preservation_encoding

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

open bounded_approximation_arrays

def consistency_condition_circuit_complexity_encoding {option_bool_fin_pair_type option_bool_fin_sum_type source_index_type AuxiliaryDataStructure subexponential_growth : Type} [Fintype option_bool_fin_sum_type] [Fintype source_index_type] {l : ℕ} (E : (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l → F) → nnreal_weighted_index)
    (val_le_sup : source_index_type → AuxiliaryDataStructure → F) (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) (v : (option_bool_fin_pair_type → boolean_formula l) → nnreal_weighted_index) : Prop :=
  (∀ o, ∃! s : source_index_type × subexponential_growth, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : source_index_type × subexponential_growth, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : option_bool_fin_sum_type → boolean_formula l, is_unit_of_is_unit_submodule (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (val_le_sup j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def eval_weighted_pair {option_bool_fin_pair_type option_bool_fin_sum_type source_index_type AuxiliaryDataStructure subexponential_growth theta_shifted_by_characteristic diagram_energy_bounds : Type} (sigma_embedding_t_component : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (option_indexed_sequence : Option option_bool_fin_sum_type → diagram_energy_bounds → F) (val_le_sup : source_index_type → AuxiliaryDataStructure → F)
    (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) (y : source_index_type × (AuxiliaryDataStructure ⊕ subexponential_growth × (theta_shifted_by_characteristic ⊕ diagram_energy_bounds ⊕ Unit))) : F :=
  y.2.elim (val_le_sup y.1) fun z => z.2.elim (sigma_embedding_t_component ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (option_indexed_sequence (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      is_unit_of_is_unit_submodule (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def bounded_orbit_point (P : approx_params) (k σ₁ nR z_j_not_in_T G q₀ u : ℕ) (idx_2 : Bool → ℕ) {option_bool_fin_pair_type AuxiliaryDataStructure subexponential_growth : Type} [Fintype option_bool_fin_pair_type] [Fintype subexponential_growth] {l : ℕ}
    (E : (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l → F) → nnreal_weighted_index) (f : (option_bool_fin_pair_type → boolean_formula l) → nnreal_weighted_index) : Prop :=
  ∃ (R option_bool_fin_sum_type : Type) (_ : Fintype R) (_ : Fintype option_bool_fin_sum_type) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (V : (R → F) → (option_bool_fin_pair_type → boolean_formula l) → nnreal_weighted_index),
    main_structure_main_estimates_and_descent P k f approximation_step_frobenius_approximation_convergence V ∧ card R ≤ nR ∧ card option_bool_fin_sum_type ≤ nR ∧
    ∀ (sigma_tendsto_at_top : Bool) (source_index_type theta_shifted_by_characteristic diagram_energy_bounds : Type) [Fintype source_index_type] [Fintype theta_shifted_by_characteristic] [Fintype diagram_energy_bounds] (sigma_embedding_t_component : Option option_bool_fin_pair_type ↪ (theta_shifted_by_characteristic → F))
      (option_indexed_sequence : Option option_bool_fin_sum_type ↪ (diagram_energy_bounds → F)) (N q σ : ℕ), sigma_embedding_t_component none = 0 → option_indexed_sequence none = 0 → idx_2 sigma_tendsto_at_top ≤ card source_index_type → card source_index_type * u ≤ N →
      q₀ + card theta_shifted_by_characteristic + card diagram_energy_bounds + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (val_le_sup : (R → F) → source_index_type → AuxiliaryDataStructure → F) (tg : (R → F) → source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)),
        transcendence_cone_data (N * q ^ 1020) (fun κ => eval_weighted_pair sigma_embedding_t_component option_indexed_sequence (val_le_sup κ) (tg κ)) ∧
        (∀ κ, good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → G * #{s : source_index_type × subexponential_growth | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ z_j_not_in_T) ∧
        ∀ κ, sigma_tendsto_at_top = true ∨ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → consistency_condition_circuit_complexity_encoding E (val_le_sup κ) (tg κ) (V κ)

private def eval_option_sum_target {option_bool_fin_pair_type option_bool_fin_sum_type theta_shifted_by_characteristic diagram_energy_bounds : Type} (sigma_embedding_t_component : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (option_indexed_sequence : Option option_bool_fin_sum_type → diagram_energy_bounds → F)
    (o : Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) : theta_shifted_by_characteristic ⊕ diagram_energy_bounds ⊕ Unit → F :=
  Sum.elim (sigma_embedding_t_component (o.bind Sum.getLeft?)) (Sum.elim (option_indexed_sequence ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    is_unit_of_is_unit_submodule ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma pairing_none_zero {option_bool_fin_pair_type option_bool_fin_sum_type theta_shifted_by_characteristic diagram_energy_bounds : Type} {sigma_embedding_t_component : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F} {option_indexed_sequence : Option option_bool_fin_sum_type → diagram_energy_bounds → F}
    (hL : sigma_embedding_t_component none = 0) (hw : option_indexed_sequence none = 0) : eval_option_sum_target sigma_embedding_t_component option_indexed_sequence none = 0 := by
  ext (k | k | k) <;> simp [eval_option_sum_target, hL, hw]

private lemma pairing_unfold {option_bool_fin_pair_type option_bool_fin_sum_type source_index_type AuxiliaryDataStructure subexponential_growth theta_shifted_by_characteristic diagram_energy_bounds : Type} (sigma_embedding_t_component : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (option_indexed_sequence : Option option_bool_fin_sum_type → diagram_energy_bounds → F)
    (val_le_sup : source_index_type → AuxiliaryDataStructure → F) (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) :
    eval_weighted_pair sigma_embedding_t_component option_indexed_sequence val_le_sup tg = fun y => y.2.elim (val_le_sup y.1) fun z => eval_option_sum_target sigma_embedding_t_component option_indexed_sequence (tg y.1 z.1) z.2 := rfl

private lemma main_bound_equation {l a index_degree J M γ : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (a + 1))
    {cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C option_bool_fin_pair_type option_bool_fin_sum_type source_index_type : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype option_bool_fin_sum_type] [Fintype source_index_type]
    {st : X → Λ → Option (Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool))} {op : X → C → (Λ → boolean_formula l) → nnreal_weighted_index} {v : (option_bool_fin_pair_type → boolean_formula l) → nnreal_weighted_index}
    (h : valid_partition_condition_cone_pairing_decomposition.bijective_decoding γ st op source_index_type J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (base_result_concludes_main_package : ∀ v c, op v c = 1 ∨ 𝓜.solution_point_data Λ (op v c)) (opaque_X_property_from_group_data : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (divisibility_property_for_object : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (frame_derivative_formula : ∀ x, v x = ∑ y : option_bool_fin_sum_type → boolean_formula l, is_unit_of_is_unit_submodule (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, valid_partition_condition_cone_pairing_decomposition.local_weight_sum st op (Sum.elim x fun t => y t.1) v) :
    consistency_condition_circuit_complexity_encoding (product_over_sigma_def e cd J M γ) (valid_partition_condition_cone_pairing_decomposition.eval_left_branch (source_index_type := source_index_type) e cd γ st op cl) (valid_partition_condition_cone_pairing_decomposition.decode_pair_dyadic_decoding γ st op) v := by
  refine ⟨fun o => valid_partition_condition_cone_pairing_decomposition.unique_decode_lift h (opaque_X_property_from_group_data o), fun t => (divisibility_property_for_object t).imp
    (fun ht b => valid_partition_condition_cone_pairing_decomposition.unique_decode_lift h (ht b)) fun ht b => (valid_partition_condition_cone_pairing_decomposition.decode_never_iff h _).2 (ht b), fun x => ?_⟩
  simp only [frame_derivative_formula, valid_partition_condition_cone_pairing_decomposition.decode_never_iff h, valid_partition_condition_cone_pairing_decomposition.product_over_indices e cd h hl hc h0 hγ base_result_concludes_main_package]

private lemma cardinality_bound_circuit_complexity_encoding_2 {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C option_bool_fin_pair_type option_bool_fin_sum_type : Type} [Fintype X] [Fintype Λ] [Fintype C]
    [Fintype option_bool_fin_pair_type] {st : X → Λ → Option (Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type))} {op : X → C → (Λ → boolean_formula l) → nnreal_weighted_index}
    (hX : 2 ^ I * card X ≤ a * n) (opaque_X_property_from_group_data : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + count_ones (valid_partition_condition_cone_pairing_decomposition.state_operation_predicate st op v true)) + count_ones (valid_partition_condition_cone_pairing_decomposition.state_operation_predicate st op v false)) ≤ a * (I + 2) * n + γ * card option_bool_fin_pair_type := by
  have c1 := (Nat.mul_le_mul_right _ hG).trans hX
  have c2 := (Nat.mul_le_mul_right _ hG).trans h2
  have matrix_divisibility_implies_subspace_preservation := Nat.mul_le_mul_left γ (valid_partition_condition_cone_pairing_decomposition.card_double_some_bound opaque_X_property_from_group_data)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, valid_partition_condition_cone_pairing_decomposition.sum_count_nonnone_plus_nonidentity, valid_partition_condition_cone_pairing_decomposition.sum_count_double_some]
  nlinarith

private lemma arithmetic_inequality_circuit_complexity_encoding {x a n Z γ c : ℕ} (hx : x ≤ a * n) (h : 16 * a * Z * n ≤ c) : 2 * (x * (5 * Z * γ)) ≤ c * γ :=
  calc 2 * (x * (5 * Z * γ)) ≤ 2 * (a * n * (8 * Z * γ)) := by gcongr; omega
    _ = 16 * a * Z * n * γ := by ring
    _ ≤ c * γ := Nat.mul_le_mul_right γ h

theorem sequence_finset {l a a' index_degree I n₀ k σ₁ J M γ : ℕ} {𝓜 : decision_tree_structure l} {P : approx_params} (e : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (a' + 1))
    {cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {option_bool_fin_pair_type : Type} [Fintype option_bool_fin_pair_type]
    {f : (option_bool_fin_pair_type → boolean_formula l) → nnreal_weighted_index} (h : core_decomposition_property 𝓜 P k σ₁ a I n₀ f) (left_kernel_of_one_minus_eps : J = a * I + 1) (hγ : 1 ≤ γ) (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (idx_2 : Bool → ℕ) (h2 : 2 * (a * (I + 2) * n₀ + γ * card option_bool_fin_pair_type) ≤ idx_2 false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ idx_2 true * 2 ^ M) :
    bounded_orbit_point P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I) (10 ^ 5 + 4 * 2 ^ J * γ + index_degree + (a' + 1) * (l + J)) (2 ^ M) idx_2
      (product_over_sigma_def e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, option_bool_fin_sum_type, iR, _, _, _, h_witness_9_2, st, op, approximation_step_frobenius_approximation_convergence, V, h_sigma_9, hR, h_threshold_le_t, hX, hΛ, hC, hst, base_result_concludes_main_package, h_extra_46, cone_satisfaction, opaque_X_property_from_group_data,
    divisibility_property_for_object, hV⟩ := h
  refine ⟨R, option_bool_fin_sum_type, iR, h_witness_9_2, approximation_step_frobenius_approximation_convergence, V, h_sigma_9, hR, h_threshold_le_t, ?_⟩
  intro sigma_tendsto_at_top source_index_type theta_shifted_by_characteristic diagram_energy_bounds _ _ _ sigma_embedding_t_component option_indexed_sequence N q σ hL hw hcap hN hq hσ hq₀
  have p0 : 0 < 2 ^ (a * I) := by positivity
  have h_j_is_prime : 2 ^ J = 2 ^ (a * I) * 2 := by rw [left_kernel_of_one_minus_eps, pow_succ]
  have le_mul_pow := Nat.le_mul_of_pos_right (2 ^ J) hγ
  obtain ⟨cl, hl⟩ := option_injective_embedding_into_functions (A := Λ) (K := Fin J) (by simp; omega)
  have card_le_bound_3 : γ * card X ≤ a * n₀ := (Nat.mul_le_mul_right _ hG).trans hX
  have h_n_plus_one_x_lt_one : card X ≤ a * n₀ := (Nat.le_mul_of_pos_left _ hγ).trans card_le_bound_3
  have mul_le_mul_right_4 := Nat.mul_le_mul_right (2 ^ M * γ) hcap
  have bijective_decoding_all : ∀ κ, sigma_tendsto_at_top = true ∨ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → valid_partition_condition_cone_pairing_decomposition.bijective_decoding γ (st · · κ) (op · · κ) source_index_type J M := fun κ hκ => by
    refine valid_partition_condition_cone_pairing_decomposition.bijective_decoding_from_counting hγ h1 (by simp; omega) (le_trans ?_ mul_le_mul_right_4)
    cases sigma_tendsto_at_top
    · obtain ⟨g1, g2⟩ := cone_satisfaction κ (hκ.resolve_left (by simp))
      exact (Nat.mul_le_mul_left 2 (cardinality_bound_circuit_complexity_encoding_2 (st := (st · · κ)) (op := (op · · κ)) hG hX (opaque_X_property_from_group_data κ) g1
        (by convert g2))).trans h2
    · have c1 := valid_partition_condition_cone_pairing_decomposition.weighted_sum_bound_dyadic_decoding_2 (st := (st · · κ)) (op := (op · · κ)) hγ p0 (by simp; omega)
      exact (Nat.mul_le_mul_left 2 c1).trans (mul_assoc (idx_2 true) _ γ ▸ arithmetic_inequality_circuit_complexity_encoding h_n_plus_one_x_lt_one h3)
  have h_exp_decay_bound : card X ≤ N := by
    refine le_trans ?_ ((Nat.mul_le_mul_right _ hcap).trans hN)
    cases sigma_tendsto_at_top
    · refine Nat.le_of_mul_le_mul_left (card_le_bound_3.trans (le_trans ?_ (h2.trans_eq (by ring)))) hγ
      rw [mul_add a, add_mul]
      have : a * 2 * n₀ = 2 * (a * n₀) := by ring
      omega
    · refine h_n_plus_one_x_lt_one.trans (le_trans ?_ h3)
      exact Nat.mul_le_mul_right _ ((by omega : a ≤ 16 * a).trans (Nat.le_mul_of_pos_right _ p0))
  refine ⟨fun κ => valid_partition_condition_cone_pairing_decomposition.eval_left_branch e cd γ (st · · κ) (op · · κ) cl, fun κ => valid_partition_condition_cone_pairing_decomposition.decode_pair_dyadic_decoding γ (st · · κ) (op · · κ), ?_,
    fun κ hκ => ?_, fun κ hκ => ?_⟩
  · rw [mul_assoc 4, mul_add (a' + 1)] at hq hq₀
    simp only [pairing_unfold]
    exact valid_partition_condition_cone_pairing_decomposition.encoding_existence_lemma e cd hst base_result_concludes_main_package left_kernel_of_one_minus_eps hΛ hC cl (pairing_none_zero hL hw) hγ h1 hN h_exp_decay_bound (by omega) (by simp; omega)
      (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (cone_satisfaction κ hκ).2
    convert valid_partition_condition_cone_pairing_decomposition.decode_cardinality_bound (bijective_decoding_all κ (.inr hκ)) Sum.inr
  · exact main_bound_equation e hc h0 hγ (bijective_decoding_all κ hκ) hl (h_extra_46 · · κ) (opaque_X_property_from_group_data κ) (divisibility_property_for_object κ) (hV κ)

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
