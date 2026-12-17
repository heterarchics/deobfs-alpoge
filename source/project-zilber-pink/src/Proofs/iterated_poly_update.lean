import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (integer_valued_function)
open bounded_height_framework.G (partition_block seminorm_structure)

namespace local_bound_propagation

variable {A : masking_structure} {n : ℕ} {ι : Type}

theorem composition_law_iterated_update_truncated_sums {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    reindex_valuation (C := C) (ψ ∘ φ) = reindex_valuation ψ ∘ reindex_valuation φ := rfl

theorem identity_is_identity_iterated_update_truncated_sums {σ C : Type} : reindex_valuation (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ)

def iterated_polynomial_update (u : ℤ) (c : partition_block dep → ℕ) (v : separating_model_data K dep → ℤ) : separating_model_data K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (enumerate_inl_index K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem zero_counter_gives_identity (u : ℤ) : iterated_polynomial_update K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [iterated_polynomial_update]
  | inr x => rfl

theorem counter_from_tau_equals_weighted_sum (τ : ι → ℝ≥0) (u : ℤ) :
    iterated_polynomial_update K dep u (fun β => threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)) = polynomial_evaluation_step K dep τ u := by
  funext v x
  cases x <;> rfl

theorem index_embedding_formula (β : partition_block dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    enumerate_inl_index K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem iterated_update_expansion (u : ℤ) (c : partition_block dep → ℕ) (v : separating_model_data K dep → ℤ)
    (β : partition_block dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    iterated_polynomial_update K dep u c v (enumerate_inl_index K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (enumerate_inl_index K dep β k) := by
  cases i with
  | zero => simp [iterated_polynomial_update, enumerate_inl_index]
  | succ j =>
    rw [index_embedding_formula β (by omega)]
    simp only [iterated_polynomial_update]
    simp only [hi, ↓reduceIte]

theorem counter_increment_decomposition [DecidableEq ι] (u : ℤ) (c : partition_block dep → ℕ) (β : partition_block dep)
    (hc : c β < K.Q ^ 13 + 1) :
    iterated_polynomial_update K dep u (c + Pi.single β 1) =
      elementary_row_update (enumerate_inl_index K dep β (c β + 1)) (enumerate_inl_index K dep β (c β)) u ∘ iterated_polynomial_update K dep u c := by
  funext v x
  have hr := index_embedding_formula (K := K) β hc
  simp only [Function.comp_apply, elementary_row_update]
  by_cases hx : x = enumerate_inl_index K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, iterated_update_expansion u c v β le_rfl hc.le, hr]
    simp only [iterated_polynomial_update, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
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
      have h_nilpotent_2 : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : partition_block dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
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
        · simp [hb]
      simp only [iterated_polynomial_update]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, h_nilpotent_2.mpr h1, ↓reduceIte]
      · have h2 := mt h_nilpotent_2.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem main_iterated_estimate [Fintype ι] [DecidableEq ι] (h_local_approx : approximation_relation_basic_properties) {K : growth_data_sorting_network_permutation_bounds A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (f_prime_additive : dependency_structure K dep τ) {q : Nat.Primes}
    (Z : separating_model_data K dep × K.C → integer_valued_function) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, Loc (Z α))
    (reduce_polynomial_identity_to_S : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) →
      projector_pair_structure Z pt (reindex_valuation (elementary_row_update (enumerate_inl_index K dep β (i + 1)) (enumerate_inl_index K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : partition_block dep → ℕ), (∀ β, c β ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)) → ∑ β, c β = N →
      projector_pair_structure Z pt (reindex_valuation (iterated_polynomial_update K dep u c)) (N * p) (N * δ) := by
  obtain ⟨fiber_product_construction, -, hcomp, -⟩ := h_local_approx Z pt one_point_weighted_sum_probabilistic_independence_bounds
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [zero_counter_gives_identity, identity_is_identity_iterated_update_truncated_sums] using fiber_product_construction
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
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
    have h_threshold_bound : ∀ β', c₀ β' ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_c0_succ : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) := h_c0_succ ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (f_prime_additive.ideal_span_implies_ker_membership (G.partition_block.b_matrix_equality_from_gamma β)).2.1
      omega
    have alg_hom_result := hcomp _ _ _ _ _ _ (ih c₀ h_threshold_bound h_sum_eq_n) (reduce_polynomial_identity_to_S β (c₀ β) htop)
    rw [← composition_law_iterated_update_truncated_sums, ← counter_increment_decomposition u c₀ β hQ, ← hsplit] at alg_hom_result
    convert alg_hom_result using 1 <;> push_cast <;> ring

end local_bound_propagation

open local_bound_propagation in
theorem trivial_base_case_main_estimates_and_descent_2 : implication_f := by
  intro h_morphism h_local_approx A n ι _ _ K dep τ intro_hypothesis_11 h_degree_cond q Z pt u p δ one_point_weighted_sum_probabilistic_independence_bounds hp hδ reduce_polynomial_identity_to_S
  have f_prime_additive := h_morphism K dep τ intro_hypothesis_11 h_degree_cond
  obtain ⟨-, hmono, -, -⟩ := h_local_approx Z pt one_point_weighted_sum_probabilistic_independence_bounds
  have hN : ∑ β : partition_block dep, threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) ≤ K.Q ^ 15 :=
    calc ∑ β : partition_block dep, threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) ≤ ∑ _β : partition_block dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (f_prime_additive.ideal_span_implies_ker_membership _).2.1
      _ = Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) := by simp [index_pair_type_sieve_bilinear_intersection_axioms, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := f_prime_additive.card.2.1
  have hN' : ((∑ β : partition_block dep, threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have alg_hom_result := main_iterated_estimate h_local_approx f_prime_additive Z pt u one_point_weighted_sum_probabilistic_independence_bounds (fun β i hi => reduce_polynomial_identity_to_S β i hi) _
    (fun β => threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)) (fun _ => le_rfl) rfl
  rw [counter_from_tau_equals_weighted_sum] at alg_hom_result
  exact hmono _ _ _ _ _ alg_hom_result (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
