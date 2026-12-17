module
public import Proofs.modular_vector_independence
public import Proofs.backward_recurrence

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem approximation_existence_additive_combinatorics_sieve_2 (n k m : ℕ) [NeZero m] (hk : k ≤ n) (a c : ℤ) (ℓ H : ℕ → saturation_set → ℤ) (ε : ℕ → ℝ)
    {w : ℝ} (hw : 0 ≤ w)
    (hY : ∀ j < n + 1, ∃ (Q : ℕ) (_ : NeZero Q) (Y : saturation_set → ZMod Q), proper_analytic_action_data Y ∧ ℓ j = inv_apply_2 Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n + 1, Indep (ℓ j) (shifted_sequence_tail (n + 1) ℓ (j + 1)))
    (diag_conjugator_low_eigenvalue : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n →
      probability_x (fun ω => H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) ≤ w) :
    ∃ E : saturation_set → (Fin (n + 1) → ZMod m), proper_analytic_action_data E ∧
      probability_x (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ real_span_lie m (H j) ω) ≤
        ∑ j : Fin (n + 1), ε j + n * w := by
  obtain ⟨G, h_unipotent_radical_subgroup, const_fn_bound⟩ := existence_of_good_modular_vector (n + 1) m ℓ ε hY hI
  refine ⟨fun ω => three_way_shifted_sum n k m a c (G ω), shift_preserves_property_additive_combinatorics_sieve h_unipotent_radical_subgroup, ?_⟩
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ three_way_shifted_sum n k m a c (G ω) j ≠ real_span_lie m (H j) ω) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ real_span_lie m (ℓ j) ω) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) := by
    intro ω ⟨j, hjk, kernel_nonzero⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply kernel_nonzero
    have hjl := j.isLt
    by_cases hjn : (j : ℕ) = n
    · have main_result_q_submodule_and_formal_series : k < n := by omega
      have hH : H j = ℓ j := by   rw [hjn]; exact htop main_result_q_submodule_and_formal_series
      simp only [three_way_shifted_sum]
      rw [if_pos (Or.inr hjn),    h1 j (Finset.mem_univ _), hH]
    · by_cases j_lt_k : (j : ℕ) < k
      · simp only [three_way_shifted_sum]
        rw [if_pos (Or.inl (by omega)), h1 j (Finset.mem_univ _), diag_conjugator_low_eigenvalue j j_lt_k]
      · have hkj : k < j := by omega
        have h_j1_le_n : (j : ℕ) < n := by omega
        simp only [three_way_shifted_sum]
        rw [if_neg (by omega)]
        refine recurrence_solution_formula          (G ω) (fun i => ℓ i ω) (fun i => H i ω) ?_ ?_ ?_ hkj h_j1_le_n
        · rw [h1 (Fin.last n) (Finset.mem_univ _)]
          simp only [real_span_lie, Fin.val_last]
          rw [htop (by omega)]
        · intro i hi hki
          rw [h1 ⟨i, by omega⟩ (Finset.mem_univ _)]
          rfl
        · intro i hki opaque_X_property_from_group_data
          exact h2 i (Finset.mem_Ioo.mpr ⟨hki, opaque_X_property_from_group_data⟩)
  calc probability_x (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ three_way_shifted_sum n k m a c (G ω) j ≠ real_span_lie m (H j) ω)
      ≤ probability_x (fun ω => (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ real_span_lie m (ℓ j) ω) ∨
          (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω))) :=
        modular_update_probability.density_monotone_equidistribution_zeta_properties_3 hsub
    _ ≤ probability_x (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ real_span_lie m (ℓ j) ω) +
          probability_x (fun ω => ∃ j ∈ Finset.Ioo k n,
            H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) :=
        modular_update_probability.measure_subadditivity_union fun ω h1 h2 h => h.elim h1 h2
    _ ≤ ∑ j : Fin (n + 1), ε j + ∑ j ∈ Finset.Ioo k n, w :=
        add_le_add (le_trans (union_bound_probability _ _) (Finset.sum_le_sum fun j _ => const_fn_bound j))
          (le_trans (union_bound_probability _ _) (Finset.sum_le_sum fun j hj =>
            hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2))
    _ ≤ ∑ j : Fin (n + 1), ε j + n * w := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
        gcongr
        exact_mod_cast (by omega : n - k - 1 ≤ n)

end additive_combinatorics_sieve
