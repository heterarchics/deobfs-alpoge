import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι]
  {K : valuation_system_axioms A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] in
private theorem dependent_case_inl_zero (β : partition_block dep) : lift_to_extended_index K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ : ∃ c, top K τ (G.partition_block.fst_2 β) = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'
  show index_split_def K dep τ β (top K τ (G.partition_block.fst_2 β)) = _
  rw [hc, index_split_def, hc, Nat.sub_self]
  rfl

omit [Fintype ι] in
private theorem dependent_case_sum_expansion (u : ℤ) (β : partition_block dep) (w : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ) :
    recursive_sum_transform K dep τ u w (.inl (β, 0)) = (∑ k ∈ Finset.range (top K τ (G.partition_block.fst_2 β)),
      u ^ (top K τ (G.partition_block.fst_2 β) - (k + 1)) * w (index_split_def K dep τ β (k + 1))) + u ^ top K τ (G.partition_block.fst_2 β) * w (.inr (β, false)) :=
  (if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))).trans (Finset.sum_range_succ' _ _)

section filtration_truncation
variable [DecidableEq ι]

private theorem inl_case_identity (y : ι → K.C → ℤ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ) (x : index_pair_type_sieve_bilinear_intersection_axioms K dep)
    (c : K.C) :
    lift_z_with_sum_inr K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [lift_z_with_sum_inr, reduced_valuation]

private theorem inr_false_case_recursion (y : ι → K.C → ℤ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ)
    (β : partition_block dep) (c : K.C) :
    lift_z_with_sum_inr K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.partition_block.fst_2 β) c * v (.inr (β, true), ∅) := by
  simp [lift_z_with_sum_inr, reduced_valuation]

private theorem inr_true_case_identity (y : ι → K.C → ℤ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ)
    (β : partition_block dep) (c : K.C) :
    lift_z_with_sum_inr K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [lift_z_with_sum_inr, reduced_valuation]

private theorem commute_map_composition (hR : dependency_structure K dep τ) (z : ι → K.C → ℤ)
    (v : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ) :
    build_index_map K dep τ z v ∘ Prod.map (lift_to_extended_index K dep τ) id =
      lift_z_with_pair K dep z (v ∘ Prod.map (lift_to_extended_index K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, build_index_map, lift_z_with_pair, reduced_valuation, hR.fin3_embedding_injective.eq_iff]
  rfl

private theorem weighted_compose_decomposition_identity_main_implication_chain_2 (u : ℤ) (y : ι → K.C → ℤ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ) (hy : ∀ l I, I ≠ ∅ → y l I = 0) :
    extend_value_with_phi (recursive_sum_transform K dep τ u) (lift_z_with_sum_inr K dep y v) ∘ Prod.map (lift_to_extended_index K dep τ) id =
      lift_z_with_pair K dep (fun l I => y l I * u ^ top K τ l) (extend_value_with_phi (recursive_sum_transform K dep τ u) v ∘ Prod.map (lift_to_extended_index K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    have hsum : ∀ β' : partition_block dep, ((β', false) : is_norm_on_R2 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, extend_value_with_phi, lift_z_with_pair, reduced_valuation, hsum, dependent_case_inl_zero, dependent_case_sum_expansion,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : c = ∅
    · simp only [hc, ite_true, index_split_def, inl_case_identity, inr_false_case_recursion, lift_to_extended_index, recursive_sum_transform]
      ring
    · simp [hc, inl_case_identity, hy _ c hc]
  | true =>
    simp only [Function.comp_apply, Prod.map, id, extend_value_with_phi, lift_z_with_pair, reduced_valuation, lift_to_extended_index, recursive_sum_transform, inr_true_case_identity]
    simp

end filtration_truncation

theorem second_main_result : implication_a_weight_compatibility := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : dependency_structure K dep τ := hR K dep τ hN hS
  exact ⟨commute_map_composition h, fun y v x c => inl_case_identity y v x c, weighted_compose_decomposition_identity_main_implication_chain_2, fun u β =>
    ⟨fun w => ∑ k ∈ Finset.range (top K τ (G.partition_block.fst_2 β)), u ^ (top K τ (G.partition_block.fst_2 β) - (k + 1)) *
      w (β, Fin.ofNat _ (top K τ (G.partition_block.fst_2 β) - (k + 1))), fun v => dependent_case_inl_zero (K := K) (τ := τ) β ▸ dependent_case_sum_expansion u β v⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
