module

public import Proofs.cone_construction_error_bound
public import Proofs.cone_decomposition_slices
public import Proofs.cone_entropy_shifts
public import Proofs.cone_entropy_inequality
public import Proofs.cone_sum_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime]

theorem cone_update_preserves_condition (hW : prime_interval_and_condition_prop) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, decreasing_truncated_sequence_prop n ((Function.update (Function.update A α (A α - Cone.cone_correction_term k (A α) (A γ))) γ
        (A γ + Cone.cone_correction_term k (A α) (A γ))) β) := by
  have complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.support_interval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hoff : ∀ β m μ, μ ∉ entropy_decomposition_determinant.module_map_teichmuller.support_interval p → A β m μ = 0 := by
    intro β m μ hμ
    by_contra h
    exact hμ (complex_structure_sq ▸ hsupp β m μ h)
  set t := Cone.cone_correction_term k (A α) (A γ) with ht
  have h_outside_support : ∀ m μ, μ ∉ entropy_decomposition_determinant.module_map_teichmuller.support_interval p → t m μ = 0 := by
    intro m μ hμ
    simp [ht, Cone.cone_correction_term, hoff α m μ hμ, hoff γ m μ hμ]
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have weight_entry_bound : ∀ m μ, (t m μ : ℝ) + t m μ ≤ (A α m μ : ℝ) - A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p
    · rcases hd m μ hμ with h | ⟨h1, _⟩
      · simp [ht, Cone.cone_correction_term, h]
      · have kernel_nonzero : A α m μ ≠ A γ m μ := by
          intro h; rw [h, sub_self] at h1
          have : (0 : ℝ) < 2 * μ / k := by
            have : (1 : ℝ) < μ := by rw [complex_structure_sq] at hμ; exact hμ.1
            positivity
          linarith
        have hμ0 : 0 ≤ μ := by rw [complex_structure_sq] at hμ; linarith [hμ.1]
        simp only [ht, Cone.cone_correction_term, kernel_nonzero, if_false]
        rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0]
        have : μ / k + μ / k = 2 * μ / k := by ring
        push_cast
        linarith
    · simp [h_outside_support m μ hμ, hoff α m μ hμ, hoff γ m μ hμ]
  have hmeas : ∀ m, Measurable (t m) := by
    intro m
    have h1 : MeasurableSet {μ | A α m μ = A γ m μ} :=
      measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)
    exact Measurable.ite h1 measurable_const (measurable_real_toNNReal.div_const _)
  have t_nonneg_2 : ∀ m μ, (0 : ℝ) ≤ t m μ := fun m μ => (t m μ).2
  have height_bound_of_coefficients : ∀ m μ, t m μ ≤ A α m μ := by
    intro m μ
    have := weight_entry_bound m μ
    have h2 := t_nonneg_2 m μ
    have h3 : (0 : ℝ) ≤ A γ m μ := (A γ m μ).2
    exact_mod_cast (by linarith : (t m μ : ℝ) ≤ A α m μ)
  have hchain : ∀ m μ, (A α (m + 1) μ : ℝ) ≤ A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p
    · exact_mod_cast (hac m μ hμ).2
    · simp [hoff α (m + 1) μ hμ, hoff γ m μ hμ]
  have h_diff_decreasing : ∀ m μ, (A α (m + 1) μ : ℝ) - t (m + 1) μ ≤ A α m μ - t m μ := by
    intro m μ
    have h1 := weight_entry_bound m μ
    have h2 := t_nonneg_2 (m + 1) μ
    have h3 := hchain m μ
    have h4 := t_nonneg_2 m μ
    linarith
  have decreasing_sum : ∀ m μ, (A γ (m + 1) μ : ℝ) + t (m + 1) μ ≤ A γ m μ + t m μ := by
    intro m μ
    have h1 := weight_entry_bound (m + 1) μ
    have h2 := t_nonneg_2 (m + 1) μ
    have h3 := hchain m μ
    have h4 := t_nonneg_2 m μ
    linarith
  have ht_zero_valuation_height_bounds_5 : ∀ m, n ≤ m → t m = 0 := by
    intro m hm
    funext μ
    simp [ht, Cone.cone_correction_term, (hA α).2.2.2 m hm, (hA γ).2.2.2 m hm]
  have hsa : decreasing_truncated_sequence_prop n (A α - t) := by
    refine ⟨fun m => ((hA α).1 m).sub (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      exact ⟨B, fun m μ => (tsub_le_self).trans (hB m μ)⟩
    · intro m μ
      have e1 : ((A α - t) (m + 1) μ : ℝ) = A α (m + 1) μ - t (m + 1) μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (height_bound_of_coefficients (m + 1) μ)
      have e2 : ((A α - t) m μ : ℝ) = A α m μ - t m μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (height_bound_of_coefficients m μ)
      have := h_diff_decreasing m μ
      exact_mod_cast (show ((A α - t) (m + 1) μ : ℝ) ≤ (A α - t) m μ by rw [e1, e2]; exact this)
    · intro m hm
      show A α m - t m = 0
      rw [ht_zero_valuation_height_bounds_5 m hm, (hA α).2.2.2 m hm]
      simp
  have eval2_homogeneous_scaling_compatible_embedding_lifting : decreasing_truncated_sequence_prop n (A γ + t) := by
    refine ⟨fun m => ((hA γ).1 m).add (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      obtain ⟨B', hB'⟩ := (hA γ).2.1
      refine ⟨B' + B, fun m μ => add_le_add (hB' m μ) ((height_bound_of_coefficients m μ).trans (hB m μ))⟩
    · intro m μ
      have := decreasing_sum m μ
      exact_mod_cast this
    · intro m hm
      show A γ m + t m = 0
      rw [ht_zero_valuation_height_bounds_5 m hm, (hA γ).2.2.2 m hm]
      simp
  intro β
  by_cases h_beta_eq_gamma : β = γ
  · subst h_beta_eq_gamma
    simpa [Function.update_apply] using eval2_homogeneous_scaling_compatible_embedding_lifting
  · by_cases hβα : β = α
    · subst hβα
      simpa [Function.update_apply, h_beta_eq_gamma] using hsa
    · simpa [Function.update_apply, h_beta_eq_gamma, hβα] using hA β

theorem cone_difference_bound (hW : prime_interval_and_condition_prop) {n : ℕ} {T poly_bounded_at lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ poly_bounded_at)
    (hac : ∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (sieve_nonzero_cond : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.defect_log p n ((Function.update (Function.update A α (A α - Cone.cone_correction_term k (A α) (A γ))) γ
        (A γ + Cone.cone_correction_term k (A α) (A γ))) β) (A β)) ≤ 2 * poly_bounded_at * T := by
  exact cone_sum_bound_additive_combinatorics_sieve hW hT hn hA hαγ hk hhi hac sieve_nonzero_cond hlo hlh

end additive_combinatorics_sieve
