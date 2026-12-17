import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ)

def recursive_linear_combination_update (u : ℤ) (c : partition_block dep → ℕ) (v : connected_decomposition_group_action K dep → ℤ) : connected_decomposition_group_action K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (index_split_def K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

def single_step_update_main_implication_chain_2 (u : ℤ) (β : partition_block dep) (i : ℕ) (v : connected_decomposition_group_action K dep → ℤ) : connected_decomposition_group_action K dep → ℤ :=
  Function.update v (index_split_def K dep β (i + 1)) (v (index_split_def K dep β (i + 1)) + u * v (index_split_def K dep β i))

variable {K dep}

theorem zero_counter_gives_identity (u : ℤ) : recursive_linear_combination_update K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [recursive_linear_combination_update]
  | inr x => rfl

theorem counter_from_tau_equals_weighted_sum (τ : ι → ℝ≥0) (u : ℤ) :
    recursive_linear_combination_update K dep u (fun β => threshold_count K τ (G.partition_block.fst_2 β)) = recursive_polynomial_evaluation_main_implication_chain_2 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem index_embedding_formula (β : partition_block dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    index_split_def K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem recursive_update_expanded_formula (u : ℤ) (c : partition_block dep → ℕ) (v : connected_decomposition_group_action K dep → ℤ) (β : partition_block dep)
    {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    recursive_linear_combination_update K dep u c v (index_split_def K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (index_split_def K dep β k) := by
  cases i with
  | zero => simp [recursive_linear_combination_update, index_split_def]
  | succ j =>
    rw [index_embedding_formula β (by omega)]
    simp only [recursive_linear_combination_update]
    rw [if_pos hi]

theorem counter_increment_decomposition (u : ℤ) (c : partition_block dep → ℕ) (β : partition_block dep) (hc : c β < K.Q ^ 13 + 1) :
    recursive_linear_combination_update K dep u (c + Pi.single β 1) = single_step_update_main_implication_chain_2 K dep u β (c β) ∘ recursive_linear_combination_update K dep u c := by
  funext v x
  have hr := index_embedding_formula (K := K) β hc
  simp only [Function.comp_apply, single_step_update_main_implication_chain_2]
  by_cases hx : x = index_split_def K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, recursive_update_expanded_formula u c v β le_rfl hc.le, hr]
    simp only [recursive_linear_combination_update, Pi.add_apply, Pi.single_eq_same, le_refl, if_true,
      show ¬ (c β + 1 ≤ c β) from by omega, if_false]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have h_nilpotent_3 : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : partition_block dep → ℕ) β') ↔ ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have kernel_nonzero : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [Pi.single_apply, hb]
      simp only [recursive_linear_combination_update]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · rw [if_pos h1, if_pos (h_nilpotent_3.mpr h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (h_nilpotent_3.mp h))]

end

theorem main_bound_via_recursive_update (h_local_approx : local_approximation_properties) {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (f_is_additive : dependency_structure K dep τ) {q : Nat.Primes} (Z : connected_decomposition_group_action K dep → integer_valued_function) (pt : A.X q) (u : ℤ) {p δ : ℝ}
    (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (reduce_polynomial_identity_to_S : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ threshold_count K τ (G.partition_block.fst_2 β) → inductive_step_bounded_approximation_arrays Z pt (single_step_update_main_implication_chain_2 K dep u β i) p δ) :
    ∀ (N : ℕ) (c : partition_block dep → ℕ), (∀ β, c β ≤ threshold_count K τ (G.partition_block.fst_2 β)) → ∑ β, c β = N →
      inductive_step_bounded_approximation_arrays Z pt (recursive_linear_combination_update K dep u c) (N * p) (N * δ) := by
  obtain ⟨fiber_product_construction, -, hcomp, -⟩ := h_local_approx (A := A) (q := q) Z pt morphism_evaluation_at_points
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [zero_counter_gives_identity] using fiber_product_construction
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push_neg at cubic_diophantine_bound_for_helper_fn
      simp [cubic_diophantine_bound_for_helper_fn] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_sum_eq_n : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have h_threshold_bound : ∀ β', c₀ β' ≤ threshold_count K τ (G.partition_block.fst_2 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_c0_succ : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ threshold_count K τ (G.partition_block.fst_2 β) := h_c0_succ ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (f_is_additive.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1
      omega
    have alg_hom_result := hcomp _ _ _ _ _ _ (ih c₀ h_threshold_bound h_sum_eq_n) (reduce_polynomial_identity_to_S β (c₀ β) htop)
    rw [← counter_increment_decomposition u c₀ β hQ, ← hsplit] at alg_hom_result
    convert alg_hom_result using 1 <;> push_cast <;> ring

theorem trivial_base_case_implies_local_bound_propagation : local_bound_propagation_from_approximation := by
  intro h_intro_7 h_morphism_4 h_local_approx A d n ι _ _ K dep τ intro_hypothesis_11 h_degree_cond q Z pt u p δ morphism_evaluation_at_points hp hδ reduce_polynomial_identity_to_S
  have f_is_additive := h_morphism_4 K dep τ intro_hypothesis_11 h_degree_cond
  obtain ⟨-, hmono, -, -⟩ := h_local_approx (A := A) (q := q) Z pt morphism_evaluation_at_points
  have hN : ∑ β : partition_block dep, threshold_count K τ (G.partition_block.fst_2 β) ≤ K.Q ^ 15 :=
    calc ∑ β : partition_block dep, threshold_count K τ (G.partition_block.fst_2 β) ≤ ∑ _β : partition_block dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (f_is_additive.ideal_span_implies_ker_membership _).2.1
      _ = Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) := by simp [index_pair_type_sieve_bilinear_intersection_axioms, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := f_is_additive.card.2.1
  have hN' : ((∑ β : partition_block dep, threshold_count K τ (G.partition_block.fst_2 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hN
  have alg_hom_result := main_bound_via_recursive_update h_local_approx f_is_additive Z pt u morphism_evaluation_at_points (fun β i hi => reduce_polynomial_identity_to_S β i hi) _
    (fun β => threshold_count K τ (G.partition_block.fst_2 β)) (fun _ => le_rfl) rfl
  rw [counter_from_tau_equals_weighted_sum] at alg_hom_result
  exact hmono _ _ _ _ _ alg_hom_result (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
