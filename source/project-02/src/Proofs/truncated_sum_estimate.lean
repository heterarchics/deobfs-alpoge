import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (integer_valued_function)
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace local_bound_propagation

variable {A : masking_structure} {n : ℕ} {ι : Type}

theorem trunc_comp {σ : Type} {r : ℕ} (φ ψ : (σ → ℤ) → σ → ℤ) : extend_value_with_phi (r := r) (ψ ∘ φ) = extend_value_with_phi ψ ∘ extend_value_with_phi φ := by
  funext v l
  by_cases h : l.2 = ∅ <;> simp [extend_value_with_phi, h]

theorem trunc_id {σ : Type} {r : ℕ} : extend_value_with_phi (r := r) (id : (σ → ℤ) → σ → ℤ) = id := by
  funext v ⟨α, I⟩
  by_cases h : I = ∅ <;> simp [extend_value_with_phi, h]

section
variable (K : valuation_system_axioms A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

def truncated_sum_def (u : ℤ) (c : partition_block dep → ℕ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ) : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ
  | .inl x => if top K τ (G.partition_block.fst_2 x.1) ≤ c x.1 + x.2 then recursive_sum_transform K dep τ u v (.inl x) else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep τ}

theorem truncated_sum_zero (u : ℤ) : truncated_sum_def K dep τ u 0 = id := by
  funext v x
  cases x with
  | inl x => simp +contextual [truncated_sum_def, recursive_sum_transform, not_lt.2]
  | inr x => rfl

theorem truncated_sum_full (u : ℤ) : truncated_sum_def K dep τ u (fun β => top K τ (G.partition_block.fst_2 β)) = recursive_sum_transform K dep τ u := by
  funext v x
  cases x with
  | inl x => exact if_pos (Nat.le_add_right _ _)
  | inr x => rfl

variable [Fintype ι] (f_is_additive : dependency_structure K dep τ)
include f_is_additive

theorem truncated_sum_formula (u : ℤ) (c : partition_block dep → ℕ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ) (β : partition_block dep) {i : ℕ}
    (hT : i ≤ top K τ (G.partition_block.fst_2 β)) : truncated_sum_def K dep τ u c v (index_split_def K dep τ β i) =
      if i ≤ c β then ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (index_split_def K dep τ β k) else v (index_split_def K dep τ β i) := by
  cases i with
  | zero => simp [truncated_sum_def, index_split_def]
  | succ j =>
    obtain ⟨x, hx⟩ : ∃ x, index_split_def K dep τ β (j + 1) = .inl x := ⟨_, rfl⟩
    obtain ⟨rfl, -, e⟩ := f_is_additive.h_index_split _ _ x hT hx
    simp only [hx, truncated_sum_def, recursive_sum_transform, ← e, Nat.add_le_add_iff_right, Nat.add_sub_cancel,
      show (x.2 : ℕ) < j + 1 + x.2 by omega, ↓reduceIte]

theorem truncated_sum_increment [DecidableEq ι] (u : ℤ) (c : partition_block dep → ℕ) (β : partition_block dep)
    (hc : c β + 1 ≤ top K τ (G.partition_block.fst_2 β)) : truncated_sum_def K dep τ u (c + Pi.single β 1) =
      elementary_row_update (index_split_def K dep τ β (c β + 1)) (index_split_def K dep τ β (c β)) u ∘ truncated_sum_def K dep τ u c := by
  funext v x
  simp only [Function.comp_apply, elementary_row_update]
  by_cases hx : x = index_split_def K dep τ β (c β + 1)
  · subst hx
    rw [Function.update_self, truncated_sum_formula f_is_additive u c v β hc, truncated_sum_formula f_is_additive u _ v β hc,
      truncated_sum_formula f_is_additive u c v β (by omega), if_pos (by simp), if_neg (by omega), if_pos le_rfl,
      Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      refine if_congr ?_ rfl rfl
      by_cases hb : x.1 = β
      · subst hb
        have kernel_nonzero : top K τ (G.partition_block.fst_2 x.1) ≠ c x.1 + 1 + x.2 := fun he => hx (by
          rw [← f_is_additive.h_index_split_inl x (by omega), he, Nat.add_sub_cancel])
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [hb]

end

theorem truncated_sum_estimate [Fintype ι] [DecidableEq ι] (h_local_approx : approximation_relation_basic_properties) {K : valuation_system_axioms A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (f_is_additive : dependency_structure K dep τ) {q : Nat.Primes}
    (Z : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → integer_valued_function) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (reduce_polynomial_identity_to_S : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ top K τ (G.partition_block.fst_2 β) →
      inductive_step_bounded_approximation_arrays Z pt (extend_value_with_phi (elementary_row_update (index_split_def K dep τ β (i + 1)) (index_split_def K dep τ β i) u)) p δ) :
    ∀ (N : ℕ) (c : partition_block dep → ℕ), (∀ β, c β ≤ top K τ (G.partition_block.fst_2 β)) → ∑ β, c β = N →
      inductive_step_bounded_approximation_arrays Z pt (extend_value_with_phi (truncated_sum_def K dep τ u c)) (N * p) (N * δ) := by
  obtain ⟨fiber_product_construction, -, hcomp, -⟩ := h_local_approx Z pt morphism_evaluation_at_points
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [truncated_sum_zero, trunc_id] using fiber_product_construction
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
    have h_threshold_bound : ∀ β', c₀ β' ≤ top K τ (G.partition_block.fst_2 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_c0_succ : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ top K τ (G.partition_block.fst_2 β) := h_c0_succ ▸ hle β
    have alg_hom_result := hcomp _ _ _ _ _ _ (ih c₀ h_threshold_bound h_sum_eq_n) (reduce_polynomial_identity_to_S β (c₀ β) htop)
    rw [← trunc_comp, ← truncated_sum_increment f_is_additive u c₀ β htop, ← hsplit] at alg_hom_result
    convert alg_hom_result using 1 <;> push_cast <;> ring

end local_bound_propagation

open local_bound_propagation in
theorem trivial_base_case_main_estimates_and_descent_3 : implication_f := by
  intro h_morphism_4 h_local_approx A n ι _ _ K dep τ intro_hypothesis_11 h_degree_cond q Z pt u p δ morphism_evaluation_at_points hp hδ reduce_polynomial_identity_to_S
  have f_is_additive := h_morphism_4 K dep τ intro_hypothesis_11 h_degree_cond
  obtain ⟨-, hmono, -, -⟩ := h_local_approx Z pt morphism_evaluation_at_points
  have hN : ∑ β : partition_block dep, top K τ (G.partition_block.fst_2 β) ≤ K.Q ^ 15 :=
    calc ∑ β : partition_block dep, top K τ (G.partition_block.fst_2 β) ≤ ∑ _β : partition_block dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (f_is_additive.top_mem _).2.2.1
      _ = Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) := by simp [index_pair_type_sieve_bilinear_intersection_axioms, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := f_is_additive.card.2.1
  have hN' : ((∑ β : partition_block dep, top K τ (G.partition_block.fst_2 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have alg_hom_result := truncated_sum_estimate h_local_approx f_is_additive Z pt u morphism_evaluation_at_points (fun β i hi => reduce_polynomial_identity_to_S β i hi) _
    (fun β => top K τ (G.partition_block.fst_2 β)) (fun _ => le_rfl) rfl
  rw [truncated_sum_full] at alg_hom_result
  exact hmono _ _ _ _ _ alg_hom_result (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
