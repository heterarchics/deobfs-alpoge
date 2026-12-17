import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : valuation_system_axioms d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem exists_index_and_inl_decomposition (hR : dependency_structure K dep τ) (β : partition_block dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), threshold_count K τ (G.partition_block.fst_2 β) = (i : ℕ) + 1 ∧ lift_to_extended_index K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.partition_block.fst_2 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1
  unfold threshold_count at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem inr_true_decomposition (β : partition_block dep) : lift_to_extended_index K dep τ (β, true) = .inr (β, true) := rfl

theorem inl_case_identity (y : ι → ℤ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ) (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) : lift_z_with_sum_inr K dep y v (.inl x) = v (.inl x) := by
  simp [lift_z_with_sum_inr, flow_update]

theorem inr_false_case_recursion (y : ι → ℤ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ) (β : partition_block dep) :
    lift_z_with_sum_inr K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.partition_block.fst_2 β) * v (.inr (β, true)) := by
  simp [lift_z_with_sum_inr, flow_update]

theorem commute_map_composition (hR : dependency_structure K dep τ) (z : ι → ℤ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ) :
    build_index_map K dep τ z v ∘ lift_to_extended_index K dep τ = G.step_update dep z (v ∘ lift_to_extended_index K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : partition_block dep, lift_to_extended_index K dep τ (b, false) = lift_to_extended_index K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.fin3_embedding_injective h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, build_index_map, flow_update, hinj, G.step_update, smul_eq_mul]
    simp [inr_true_decomposition]
  · have kernel_nonzero : ∀ b : partition_block dep, lift_to_extended_index K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := exists_index_and_inl_decomposition hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, build_index_map, flow_update, G.step_update, inr_true_decomposition]
    simp [kernel_nonzero]

theorem weighted_compose_decomposition_identity_main_implication_chain_2 (hR : dependency_structure K dep τ) (u : ℤ) (y : ι → ℤ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ) :
    recursive_sum_transform K dep τ u (lift_z_with_sum_inr K dep y v) ∘ lift_to_extended_index K dep τ =
      G.step_update dep (fun l => y l * u ^ threshold_count K τ l) (recursive_sum_transform K dep τ u v ∘ lift_to_extended_index K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, h_r_le_r_prime, hb⟩ := exists_index_and_inl_decomposition hR β
    simp only [Function.comp_apply, G.step_update, smul_eq_mul, hb, inr_true_decomposition, recursive_sum_transform, h_r_le_r_prime, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', index_split_def, inl_case_identity, inr_false_case_recursion, Nat.sub_zero]
    ring
  · simp [inr_true_decomposition, recursive_sum_transform, lift_z_with_sum_inr, flow_update, G.step_update]

theorem exists_function_factorization (hR : dependency_structure K dep τ) (u : ℤ) (β : partition_block dep) :
    ∃ f : (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ, ∀ v, recursive_sum_transform K dep τ u v (lift_to_extended_index K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ threshold_count K τ (G.partition_block.fst_2 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_r_le_r_prime, hb⟩ := exists_index_and_inl_decomposition hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, recursive_sum_transform, h_r_le_r_prime, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', index_split_def, Nat.sub_zero, Function.comp_apply]

theorem second_main_result : implication_a_weight_compatibility := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : dependency_structure K dep τ := hR K dep τ hN hS
  exact ⟨commute_map_composition h, inl_case_identity, weighted_compose_decomposition_identity_main_implication_chain_2 h, exists_function_factorization h⟩

end bounded_height_framework.E.scale_params
