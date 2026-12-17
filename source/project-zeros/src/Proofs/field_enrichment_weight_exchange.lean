module
public import Proofs.weighted_sum_sieve_data
public import Proofs.gauss_sum_linear_comb
import Proofs.integral_support_sieve

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def field_enrichment_set {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ approximation_step_frobenius_approximation_convergence)).image fun τ'' => (some (.inr j), τ'')

open Classical in
theorem field_weight_exchange_identity (hW : prime_interval_and_condition_prop) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hle : ∀ m μ, b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≤ b (none, approximation_step_frobenius_approximation_convergence) m μ) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_is_integral_2 : .inr j ∉ A₀) {t : ℝ} (ht : 0 ≤ t) :
    cone_bound_expression p n b (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (field_enrichment_set A₀ j approximation_step_frobenius_approximation_convergence) t.toNNReal = weighted_sum_with_integral n b j approximation_step_frobenius_approximation_convergence A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have top_val_eq : ∀ α, Cone.top_val p n (b α) = single_weight_integral_sum n (b α) := by
    intro α
    unfold Cone.top_val single_weight_integral_sum
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [additive_combinatorics_sieve.eq_gamma_under_support hW (hs α m), entropy_decomposition_determinant.module_map_teichmuller.integral_single, additive_combinatorics_sieve.integral_as_Ico]
    refine additive_combinatorics_sieve.integral_Ico_to_Ioi_weighted fun μ hμ => ?_
    simp [hz α m μ hμ]
  have h_inner_product_map : ∀ m, entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => b (none, approximation_step_frobenius_approximation_convergence) m μ - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ)
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ) * min t μ / μ := by
    intro m
    rw [entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller, additive_combinatorics_sieve.integral_as_Ico, additive_combinatorics_sieve.integral_Ico_to_Ioi_weighted]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ field_enrichment_set A₀ j approximation_step_frobenius_approximation_convergence, Cone.top_val p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, single_weight_integral_sum n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ approximation_step_frobenius_approximation_convergence), single_weight_integral_sum n (b (some (.inr j), τ'')) := by
    unfold field_enrichment_set
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => top_val_eq _
        · exact Finset.sum_congr rfl fun τ _ => top_val_eq _
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, card_bound_7, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp only [Option.some.injEq] at hγ
      subst hγ
      exact h_is_integral_2 card_bound_7
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, single_weight_integral_sum n (b (some (.inr j), τ')) =
      single_weight_integral_sum n (b (some (.inr j), approximation_step_frobenius_approximation_convergence)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ approximation_step_frobenius_approximation_convergence), single_weight_integral_sum n (b (some (.inr j), τ'')) := by
    have hf : Finset.univ.filter (· ≠ approximation_step_frobenius_approximation_convergence) = Finset.univ.erase approximation_step_frobenius_approximation_convergence := by
      ext
      simp
    rw [hf]
    exact (Finset.add_sum_erase _ (fun τ => single_weight_integral_sum n (b (some (.inr j), τ))) (Finset.mem_univ approximation_step_frobenius_approximation_convergence)).symm
  unfold cone_bound_expression weighted_sum_with_integral
  rw [Real.coe_toNNReal _ ht, hA, top_val_eq, hsplit]
  rw [Finset.sum_congr rfl fun m _ => h_inner_product_map m]
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
