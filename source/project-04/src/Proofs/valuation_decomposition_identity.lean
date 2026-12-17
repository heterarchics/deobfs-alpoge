import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem exists_index_and_inl_decomposition (hR : dependency_structure K dep τ) (β : partition_block dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), threshold_count K τ (G.partition_block.fst_2 β) = (i : ℕ) + 1 ∧ pair_def K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.partition_block.fst_2 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1
  unfold threshold_count at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem inr_true_decomposition (β : partition_block dep) : pair_def K dep τ (β, true) = .inr (β, true) := rfl

theorem eval_on_inl_equals_v (y : ι → ℤ) (v : connected_decomposition_group_action K dep → ℤ) (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) : weighted_sum_operator_y K dep y v (.inl x) = v (.inl x) := by
  simp [weighted_sum_operator_y, flow_update]

theorem eval_on_inr_false_formula (y : ι → ℤ) (v : connected_decomposition_group_action K dep → ℤ) (β : partition_block dep) :
    weighted_sum_operator_y K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.partition_block.fst_2 β) * v (.inr (β, true)) := by
  simp [weighted_sum_operator_y, flow_update]

theorem compose_decomposition_identity (hR : dependency_structure K dep τ) (z : ι → ℤ) (v : connected_decomposition_group_action K dep → ℤ) :
    weighted_sum_operator_z K dep τ z v ∘ pair_def K dep τ = G.derivation_wronskian_property_transfer dep z (v ∘ pair_def K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : partition_block dep, pair_def K dep τ (b, false) = pair_def K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.fin3_embedding_injective h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, weighted_sum_operator_z, flow_update, hinj, G.derivation_wronskian_property_transfer, smul_eq_mul]
    simp [inr_true_decomposition]
  · have kernel_nonzero : ∀ b : partition_block dep, pair_def K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := exists_index_and_inl_decomposition hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, weighted_sum_operator_z, flow_update, G.derivation_wronskian_property_transfer, inr_true_decomposition]
    simp [kernel_nonzero]

theorem weighted_compose_decomposition_identity_main_implication_chain_2 (hR : dependency_structure K dep τ) (u : ℤ) (y : ι → ℤ) (v : connected_decomposition_group_action K dep → ℤ) :
    recursive_polynomial_evaluation_main_implication_chain_2 K dep τ u (weighted_sum_operator_y K dep y v) ∘ pair_def K dep τ =
      G.derivation_wronskian_property_transfer dep (fun l => y l * u ^ threshold_count K τ l) (recursive_polynomial_evaluation_main_implication_chain_2 K dep τ u v ∘ pair_def K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, h_r_le_r_prime, hb⟩ := exists_index_and_inl_decomposition hR β
    simp only [Function.comp_apply, G.derivation_wronskian_property_transfer, smul_eq_mul, hb, inr_true_decomposition, recursive_polynomial_evaluation_main_implication_chain_2, h_r_le_r_prime, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', index_split_def, eval_on_inl_equals_v, eval_on_inr_false_formula, Nat.sub_zero]
    ring
  · simp [inr_true_decomposition, recursive_polynomial_evaluation_main_implication_chain_2, weighted_sum_operator_y, flow_update, G.derivation_wronskian_property_transfer]

theorem exists_function_factorization (hR : dependency_structure K dep τ) (u : ℤ) (β : partition_block dep) :
    ∃ f : (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ, ∀ v, recursive_polynomial_evaluation_main_implication_chain_2 K dep τ u v (pair_def K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ threshold_count K τ (G.partition_block.fst_2 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_r_le_r_prime, hb⟩ := exists_index_and_inl_decomposition hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, recursive_polynomial_evaluation_main_implication_chain_2, h_r_le_r_prime, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', index_split_def, Nat.sub_zero, Function.comp_apply]

theorem second_main_result_placeholder_main_implication_chain_2 : weight_compat_from_filtration_step := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : dependency_structure K dep τ := hR K dep τ hN hS
  exact ⟨compose_decomposition_identity h, eval_on_inl_equals_v, weighted_compose_decomposition_identity_main_implication_chain_2 h, exists_function_factorization h⟩

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
