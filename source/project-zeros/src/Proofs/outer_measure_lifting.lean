module

public import Proofs.sieve_weighted_measure
public import Proofs.additive_comb_sieve
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem outer_measure_monotonicity_outer_measure_approximation_bounds {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono fun ω hω => h ω hω

private theorem outer_measure_subadditivity_union (A B : product_finite_type → Prop) : probability_x (fun ω => A ω ∨ B ω) ≤ probability_x A + probability_x B := by
  unfold probability_x
  have h : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
  rw [h]
  exact measureReal_union_le _ _

private theorem outer_measure_finite_subadditivity {ι : Type} (s : Finset ι) (A : ι → product_finite_type → Prop) :
    probability_x (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, probability_x (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : probability_x (fun ω => ∃ i ∈ (∅ : Finset ι), A i ω) ≤ probability_x (fun _ => False) :=
      outer_measure_monotonicity_outer_measure_approximation_bounds fun ω ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)
    refine h.trans (le_of_eq ?_)
    simp [probability_x]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : probability_x (fun ω => ∃ j ∈ insert i s, A j ω) ≤ probability_x (fun ω => A i ω ∨ ∃ j ∈ s, A j ω) := by
      refine outer_measure_monotonicity_outer_measure_approximation_bounds fun ω ⟨j, hj, hA⟩ => ?_
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Or.inl hA
      · exact Or.inr ⟨j, hj, hA⟩
    have h2 := outer_measure_subadditivity_union (A i) fun ω => ∃ j ∈ s, A j ω
    linarith

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem lifting_modular_vectors_with_error {sc : sieve_parameter_context} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (g : Matrix σ σ ℤ) {P : Nat.Primes} (hP : P ∈ sc.ω.S) {X : ∀ α, product_finite_type → ZMod (q α)}
    {X' : ∀ α, product_finite_type → ZMod (q' α)} (hX : uniform_random_variable fun ω α => X α ω)
    (h_idempotent_eq : ∀ α, probability_x (fun ω => lift_vec_to_O (X' α) ω ≠ ∑ β, g α β * lift_vec_to_O (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4) :
    ∃ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω α => E α ω) ∧
      (∀ α, probability_x (fun ω => E α ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X α)) ω) ≤ sc.τ / 40) ∧
      ∀ α, probability_x (fun ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
        slice_by_fixed_q _ (lift_vec_to_O (X' α)) ω) ≤ sc.τ := by
  classical
  set N := Fintype.card σ with h_n_def
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_ramification_tower : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
  have he1 : sc.e ≤ 1 / 100 := h_ramification_tower.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have g_nonzero_tau : 0 < sc.τ := sc.tau_positive_2
  have hτ1 : sc.τ ≤ 1 := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact sc.tau_le_bound_2.trans (pow_le_one₀ h0 h1)
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have h_find_spec : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) h_diag _
  have zero_character_bounded_denominator : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_j_bound_2 : ∀ α, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α) ≤ sc.τ / 40 := fun α => by
    have h1 := hq α
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.Y ^ sc.n / q α :=
      div_le_div_of_nonneg_right h_find_spec (zero_character_bounded_denominator α).le
    have h3 : (N : ℝ) * (10 * sc.Y ^ sc.n / q α) = 10 * ((N : ℝ) * (sc.Y ^ sc.n / q α)) := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [h3] at h1
    linarith
  have hN1 : ∀ α : σ, (1 : ℝ) ≤ N := fun α => by
    haveI : Nonempty σ := ⟨α⟩
    exact_mod_cast Fintype.card_pos
  have house_one_le_one_house_function_and_theta_polynomials : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.τ / 40 := fun α => by
    have h0 : 0 ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α := by positivity
    have h1 := h_j_bound_2 α
    have h2 := hN1 α
    nlinarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ 1 := (house_one_le_one_house_function_and_theta_polynomials α).trans (by linarith)
    rw [div_le_one (zero_character_bounded_denominator α)] at h2
    exact_mod_cast h2
  obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := independent_mod_reduction hX hm
  refine ⟨E, trunc_error_bound, fun α => (sorted_enumeration_tail α).trans (house_one_le_one_house_function_and_theta_polynomials α), fun α => ?_⟩
  have ht_result : ∀ ω, (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
      slice_by_fixed_q _ (lift_vec_to_O (X' α)) ω →
      lift_vec_to_O (X' α) ω ≠ ∑ β, g α β * lift_vec_to_O (X β) ω ∨ ∃ β ∈ Finset.univ, E β ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X β)) ω := by
    intro ω kernel_nonzero_2
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply kernel_nonzero_2
    simp only [slice_by_fixed_q, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [h1]
    push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    exact congrArg _ (h2 β (Finset.mem_univ β))
  have hsum : ∑ β, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β ≤ sc.τ / 40 := by
    have h1 : ∑ β, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β) ≤ ∑ _β : σ, sc.τ / 40 :=
      Finset.sum_le_sum fun β _ => h_j_bound_2 β
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_n_def] at h1
    exact le_of_mul_le_mul_left h1 (by linarith [hN1 α])
  have s1 := (outer_measure_monotonicity_outer_measure_approximation_bounds ht_result).trans (outer_measure_subadditivity_union _ _)
  have s2 : probability_x (fun ω => ∃ β ∈ Finset.univ, E β ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X β)) ω) ≤
      ∑ β, probability_x (fun ω => E β ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X β)) ω) :=
    outer_measure_finite_subadditivity Finset.univ fun β ω => E β ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X β)) ω
  have main_theorem_chain_2_main_implication_chains : ∑ β, probability_x (fun ω => E β ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X β)) ω) ≤ sc.τ / 40 :=
    (Finset.sum_le_sum fun β _ => sorted_enumeration_tail β).trans hsum
  linarith [h_idempotent_eq α]

end spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds
