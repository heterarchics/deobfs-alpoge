module
public import Proofs.truncation_split_index_map

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem finite_sum_congruence_scaled_grid_lattice_3 {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (s : Finset σ) {u u' : σ → X}
    (h : ∀ i ∈ s, u i = u' i) : span_of_finset_pairwise s u = span_of_finset_pairwise s u' := by
  unfold span_of_finset_pairwise
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

namespace modular_data_structure
variable (L : modular_data_structure)

def conditional_sequence_update_recursive_approximation (v : ℕ → saturation_set → ℤ) (h j : ℕ) : saturation_set → ℤ := if j < h then inv_apply_2 (L.X j) else v j

def optional_shift (v : ℕ → saturation_set → ℤ) (r : ℕ) (x : saturation_set → ℤ) : Option (Fin r ⊕ Fin (L.n - r)) → saturation_set → ℤ :=
  fun α => α.elim x fun β => L.conditional_sequence_update_recursive_approximation v r (L.option_sum_elim_to_nat r (some β))

theorem option_elim_roundtrip (v : ℕ → saturation_set → ℤ) {r : ℕ} (hr : r < L.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ L.n) : L.optional_shift v r (L.conditional_sequence_update_recursive_approximation v h r) (L.trace_JAJA r hr j) = L.conditional_sequence_update_recursive_approximation v h j := by
  unfold trace_JAJA
  split_ifs with a1 a2 a3
  · simp only [optional_shift, Option.elim, option_sum_elim_to_nat, conditional_sequence_update_recursive_approximation, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show L.conditional_sequence_update_recursive_approximation v r (r + 1 + (j - r - 1)) = L.conditional_sequence_update_recursive_approximation v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold conditional_sequence_update_recursive_approximation
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

theorem dist_trunc_approximation_bound (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {g : Parameters} {Lp : ℕ} (t : flat_sequence g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀) (v : ℕ → saturation_set → ℤ) (option_elim_nat : ℕ → ℕ) [∀ j, NeZero (option_elim_nat j)]
    (extended_configuration_data : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.modulus_exponent_shifted k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (upper_to_real_block : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (option_elim_nat k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < L.n, proper_analytic_action_data (real_span_lie (option_elim_nat j) (v j))) (hiv : ∀ j < L.n, inv_apply_2 (real_span_lie (option_elim_nat j) (v j)) = v j)
    (h_morphism : ∀ k < L.n, ∀ x x' : w.A.M.F, w.good_reduction_element sc (L.truncation_index_map t k) (L.optional_shift v k (inv_apply_2 (L.X k))) x →
      w.good_reduction_element sc (L.truncation_index_map t k) (L.optional_shift v k (v k)) x' →
      dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x')) ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • span_of_finset_pairwise (Finset.range L.n) fun k => (upper_to_real_block (L.n - k) k).Y (real_span_lie (option_elim_nat k) (v k))))
        ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤ L.n * g.β / sc.T := by
  classical
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  rcases Nat.eq_zero_or_pos L.n with quadratic_form_real_part_nonnegativity | hnpos
  · simp [family_from_indexed_data, quadratic_form_real_part_nonnegativity, span_of_finset_pairwise]
  let q : ℕ ⊕ ℕ → ℕ := Sum.elim L.modulus_exponent_shifted option_elim_nat
  haveI : ∀ i, NeZero (q i) := fun i => by cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let multiplicative_map_structure : ∀ i, w.approximation_structure_field_sieve_construction sc.ω (q i) sc.n (t.trunc (L.n - Sum.elim id id i)).iterative_join G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl j => extended_configuration_data (L.n - j) j
    | .inr j => upper_to_real_block (L.n - j) j
  let modular_family_torsion : ∀ i, saturation_set → ZMod (q i) := fun i =>
    match i with
    | .inl j => L.X j
    | .inr j => real_span_lie (option_elim_nat j) (v j)
  let Q : ℕ → w.A.M.F := fun h =>
    span_of_finset_pairwise ((Finset.range h).disjSum (Finset.Ico h L.n)) fun i => (multiplicative_map_structure i).Y (modular_family_torsion i)
  have index_bound_prop : ∀ r (hr : r < L.n) h, r ≤ h → h ≤ r + 1 →
      w.good_reduction_element sc (L.truncation_index_map t r) (L.optional_shift v r (L.conditional_sequence_update_recursive_approximation v h r)) (Q h) := by
    intro r hr h h1 h2
    refine L.main_covering_conclusion w t hr hF.discriminant_n_bound _ (Sum.elim id id) ?_ ?_ ?_ q multiplicative_map_structure modular_family_torsion ?_ _ ?_ hF.e_positive hF.share
      hF.cubic_bound_7 hF.g0_lower_bound hF.log_ratio_bound hN hF.cubic_bound_2
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (i | i) hi (j | j) hj hij <;>
        simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij ⊢ <;> omega
    · intro j hj
      by_cases h_intro_121 : j < h
      · exact ⟨.inl j, by simp [Finset.inl_mem_disjSum, h_intro_121], rfl⟩
      · exact ⟨.inr j, by simp [Finset.inr_mem_disjSum]; omega, rfl⟩
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact L.X_k_is_valid_element (by omega)
      · exact hu j (by omega)
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show Sum.elim id id (Sum.inl j : ℕ ⊕ ℕ) = j from rfl, L.option_elim_roundtrip v hr h1 h2 (by omega)]
        simp only [conditional_sequence_update_recursive_approximation, if_pos (show j < h by omega)]
        rfl
      · rw [show Sum.elim id id (Sum.inr j : ℕ ⊕ ℕ) = j from rfl, L.option_elim_roundtrip v hr h1 h2 (by omega)]
        simp only [conditional_sequence_update_recursive_approximation, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have ratio_function_in : w.good_reduction_element sc (L.truncation_index_map t (L.n - 1)) (L.optional_shift v (L.n - 1) (L.conditional_sequence_update_recursive_approximation v L.n (L.n - 1)))
      (L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data) := by
    have hr : L.n - 1 < L.n := by omega
    exact L.main_covering_conclusion w t hr hF.discriminant_n_bound (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) L.modulus_exponent_shifted (fun j => extended_configuration_data (L.n - j) j) L.X
      (fun j hj => L.X_k_is_valid_element (Finset.mem_range.1 hj)) (L.optional_shift v (L.n - 1) (L.conditional_sequence_update_recursive_approximation v L.n (L.n - 1)))
      (fun j hj => by
        rw [show id j = j from rfl, L.option_elim_roundtrip v hr (by omega) (by omega) (Finset.mem_range.1 hj).le]
        simp only [conditional_sequence_update_recursive_approximation, if_pos (Finset.mem_range.1 hj)])
      hF.e_positive hF.share hF.cubic_bound_7 hF.g0_lower_bound hF.log_ratio_bound hN hF.cubic_bound_2
  let B : w.A.M.F := span_of_finset_pairwise (Finset.range L.n) fun k => (upper_to_real_block (L.n - k) k).Y (real_span_lie (option_elim_nat k) (v k))
  have h_good_reduction_2 : w.good_reduction_element sc (L.truncation_index_map t 0) (L.optional_shift v 0 (L.conditional_sequence_update_recursive_approximation v 0 0)) B := by
    have hr : 0 < L.n := hnpos
    exact L.main_covering_conclusion w t hr hF.discriminant_n_bound (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) option_elim_nat (fun j => upper_to_real_block (L.n - j) j)
      (fun j => real_span_lie (option_elim_nat j) (v j)) (fun j hj => hu j (Finset.mem_range.1 hj)) (L.optional_shift v 0 (L.conditional_sequence_update_recursive_approximation v 0 0))
      (fun j hj => by
        rw [show id j = j from rfl, L.option_elim_roundtrip v hr le_rfl (by omega) (Finset.mem_range.1 hj).le]
        simp only [conditional_sequence_update_recursive_approximation, if_neg (Nat.not_lt_zero j)]
        exact (hiv j (Finset.mem_range.1 hj)).symm)
      hF.e_positive hF.share hF.cubic_bound_7 hF.g0_lower_bound hF.log_ratio_bound hN hF.cubic_bound_2
  let P : ℕ → w.A.M.F := fun h =>
    if h = 0 then B else if h = L.n then L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data else Q h
  let f : ℕ → (w.A.X L.q₀) := fun h => (w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • P h)
  have step : ∀ k < L.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.good_reduction_element sc (L.truncation_index_map t k) (L.optional_shift v k (inv_apply_2 (L.X k))) (P (k + 1)) := by
      have e1 : inv_apply_2 (L.X k) = L.conditional_sequence_update_recursive_approximation v (k + 1) k := by simp [conditional_sequence_update_recursive_approximation]
      rw [e1]
      by_cases main_result_q_submodule_and_formal_series : k + 1 = L.n
      · have hP : P (k + 1) = L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data := by
          simp [P, main_result_q_submodule_and_formal_series, show L.n ≠ 0 by omega]
        rw [hP]
        have hk' : k = L.n - 1 := by omega
        subst hk'
        rw [main_result_q_submodule_and_formal_series]
        exact ratio_function_in
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, main_result_q_submodule_and_formal_series]
        rw [hP]
        exact index_bound_prop k hk (k + 1) (by omega) le_rfl
    have hx' : w.good_reduction_element sc (L.truncation_index_map t k) (L.optional_shift v k (v k)) (P k) := by
      have e1 : v k = L.conditional_sequence_update_recursive_approximation v k k := by simp [conditional_sequence_update_recursive_approximation]
      rw [e1]
      by_cases transition_matrix_existence : k = 0
      · subst transition_matrix_existence
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact h_good_reduction_2
      · have hP : P k = Q k := by simp [P, transition_matrix_existence, show k ≠ L.n by omega]
        rw [hP]
        exact index_bound_prop k hk k le_rfl (by omega)
    exact h_morphism k hk (P (k + 1)) (P k) hx hx'
  have telescoping_valuation_bound := dist_le_range_sum_dist f L.n
  have hsum : ∑ i ∈ Finset.range L.n, dist (f i) (f (i + 1)) ≤ L.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range L.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = L.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • B) := by simp [f, P]
  have hn : f L.n = (w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data) := by
    simp [f, P, show L.n ≠ 0 by omega]
  show dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact telescoping_valuation_bound.trans hsum

end modular_data_structure
end additive_combinatorics_sieve
