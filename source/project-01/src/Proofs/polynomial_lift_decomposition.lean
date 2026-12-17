import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework_2.G (partition_block dimension_parameters)

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι]
  {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem exists_index_for_beta_false (hR : dependency_structure K dep τ) (β : partition_block dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), threshold_count K τ (G.partition_block.fst_2 β) = (i : ℕ) + 1 ∧
      lift_to_extended_index K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.partition_block.fst_2 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1
  unfold threshold_count at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem expand_sum_formula (u : ℤ) (β : partition_block dep) {i : Fin (K.Q ^ 13 + 1)}
    (h_r_le_r_prime : threshold_count K τ (G.partition_block.fst_2 β) = (i : ℕ) + 1) (hb : lift_to_extended_index K dep τ (β, false) = .inl (β, i))
    (w : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ) :
    polynomial_evaluation_step K dep τ u w (lift_to_extended_index K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (enumerate_inl_index K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, polynomial_evaluation_step, h_r_le_r_prime, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [enumerate_inl_index, Nat.sub_zero]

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

private theorem weighted_commutation_identity (hR : dependency_structure K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ) :
    reindex_valuation (polynomial_evaluation_step K dep τ u) (lift_z_with_sum_inr K dep y v) ∘ Prod.map (lift_to_extended_index K dep τ) id =
      lift_z_with_pair K dep (fun l I => y l I * u ^ threshold_count K τ l)
        (reindex_valuation (polynomial_evaluation_step K dep τ u) v ∘ Prod.map (lift_to_extended_index K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, h_r_le_r_prime, hb⟩ := exists_index_for_beta_false hR β
    have hsum : ∀ β' : partition_block dep, ((β', false) : dimension_parameters dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, reindex_valuation, lift_z_with_pair, reduced_valuation, hsum]
    rw [expand_sum_formula u β h_r_le_r_prime hb, expand_sum_formula u β h_r_le_r_prime hb]
    simp only [enumerate_inl_index, inl_case_identity, inr_false_case_recursion, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h_r_le_r_prime]
    simp only [lift_to_extended_index, polynomial_evaluation_step]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, reindex_valuation, lift_z_with_pair, reduced_valuation, lift_to_extended_index, polynomial_evaluation_step, inr_true_case_identity]
    simp

end filtration_truncation

private theorem linear_decomposition_exists (hR : dependency_structure K dep τ) (u : ℤ) (β : partition_block dep) :
    ∃ f : (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ, ∀ v, polynomial_evaluation_step K dep τ u v (lift_to_extended_index K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ threshold_count K τ (G.partition_block.fst_2 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_r_le_r_prime, hb⟩ := exists_index_for_beta_false hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [expand_sum_formula u β h_r_le_r_prime hb, h_r_le_r_prime]
  rfl

theorem second_main_result_placeholder_main_implication_chain_2 : implication_a_weight_compatibility := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : dependency_structure K dep τ := hR K dep τ hN hS
  exact ⟨commute_map_composition h, fun y v x c => inl_case_identity y v x c, weighted_commutation_identity h,
    linear_decomposition_exists h⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
