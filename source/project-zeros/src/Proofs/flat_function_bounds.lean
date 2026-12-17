module

public import Proofs.flat_indicator_diophantine

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace spectral_character_approximation.flat_function_bounds

open spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {E : main_structure_spectral_character_approximation L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

theorem flat_zero_on_empty (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : E.union_of_sets_for_block j = ∅) :
    E.flat a₀ (S k) τ j = 0 := by
  simp [main_structure_spectral_character_approximation.flat, hj]

theorem flat_bound_by_log (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ E.union_of_sets_for_block j) : (E.flat a₀ (S k) τ j : ℝ) ≤ S k τ (Real.log (a₀ / μ)) := by
  have hb : BddBelow ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j) :=
    ⟨0, by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _⟩
  have h0 : 0 ≤ sInf ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j) :=
    Real.sInf_nonneg (by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _)
  exact (Nat.floor_le h0).trans (csInf_le hb ⟨μ, hμ, rfl⟩)

theorem flat_bound_by_uniform_M (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) {M : ℝ} (omega1_relation : 0 ≤ M)
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k, S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : (E.flat a₀ (S k) τ j : ℝ) ≤ M := by
  rcases (E.union_of_sets_for_block j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · rw [flat_zero_on_empty k τ j hj]
    simpa using omega1_relation
  · refine (flat_bound_by_log h k τ j hμ).trans ?_
    have hnn : ∀ (i : ℕ) (k' : κ), 0 ≤ S k' (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (Real.log (a₀ / μ) + i * Real.log E.P) :=
      fun i k' => h.nonneg _ _ _
    have h1 : S k τ (Real.log (a₀ / μ)) ≤
        ∑ k', S k' (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ (0 : ℕ) * τ) (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P) := by
      have := Finset.single_le_sum (f := fun k' => S k' (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ (0 : ℕ) * τ)
        (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P)) (fun k' _ => hnn 0 k') (Finset.mem_univ k)
      simpa using this
    have h2 := Finset.single_le_sum (f := fun i : ℕ => ∑ k', S k' (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ)
      (Real.log (a₀ / μ) + (i : ℝ) * Real.log E.P))
      (fun i _ => Finset.sum_nonneg fun k' _ => hnn i k') (Finset.mem_range.2 (Nat.succ_pos E.alg_closure_zmod_p_unitary_approximation_setup))
    exact h1.trans (h2.trans (hM τ _))

theorem flat_support_separated (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) {k k' : κ} (hk : k ≠ k') (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : E.flat a₀ (S k) τ j ≠ 0) : E.flat a₀ (S k') τ j = 0 := by
  by_contra hf'
  rcases (E.union_of_sets_for_block j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · exact hf (flat_zero_on_empty k τ j hj)
  · have h1 : (1 : ℝ) ≤ S k τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf) (flat_bound_by_log h k τ j hμ)
    have h_coeff_eq_5 : (1 : ℝ) ≤ S k' τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf') (flat_bound_by_log h k' τ j hμ)
    rcases h.disjoint_spans_preserved k k' τ (Real.log (a₀ / μ)) hk with h0 | h0 <;> linarith

open Classical in
theorem flat_sum_bounded_by_M (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k, S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (V : (L ≃ₐ[ℚ] L) × ℕ) : (E.fiber_sum (fun τ j => ∑ k, E.flat a₀ (S k) τ j) V : ℝ) ≤ M := by
  have := main_structure_spectral_character_approximation.flat_sum_bound h hM V
  unfold main_structure_spectral_character_approximation.fiber_sum
  push_cast
  rw [Finset.sum_comm]
  exact this

theorem finsum_filter_eq_subtype {ι : Type} [DecidableEq ι] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (b : ι) {M : Type*} [AddCommMonoid M]
    (g : κ → M) : ∑ k ∈ Finset.univ.filter (fun k => block_diagonal_matrix_house_bound_infrastructure k = b), g k = ∑ k : {k // block_diagonal_matrix_house_bound_infrastructure k = b}, g k.1 :=
  Finset.sum_subtype _ (by simp) g

end spectral_character_approximation.flat_function_bounds
