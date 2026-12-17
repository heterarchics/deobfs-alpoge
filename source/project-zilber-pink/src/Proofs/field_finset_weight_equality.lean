module
public import Proofs.sieve_data_structure
public import Proofs.gauss_sum_cone_definitions
import Proofs.prime_integral_sieve

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def field_finset_construction {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (scaled_ker_projection : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ scaled_ker_projection)).image fun τ'' => (none, τ'')

open Classical in
theorem weight_function_equality_sieve_extension_and_house_invariance (hW : prime_interval_and_condition_prop) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (scaled_ker_projection : L ≃ₐ[ℚ] L)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (heq : ∀ τ', τ' ≠ scaled_ker_projection → b (none, τ') = b (some (.inr j), τ'))
    (hle : ∀ m μ, b (some (.inr j), scaled_ker_projection) m μ ≤ b (none, scaled_ker_projection) m μ) (A₀ : Finset (σ₀ ⊕ σ₁)) {t : ℝ} (ht : 0 ≤ t) :
    cone_bound_expression p n b (none, scaled_ker_projection) (some (.inr j), scaled_ker_projection) (field_finset_construction A₀ scaled_ker_projection) t.toNNReal = weighted_sum_with_integral n b j scaled_ker_projection A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have top_val_eq : ∀ α, Cone.lift_sum_formula p n (b α) = single_weight_integral_sum n (b α) := by
    intro α
    unfold Cone.lift_sum_formula single_weight_integral_sum
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [additive_combinatorics_sieve.eq_gamma_under_support hW (hs α m), entropy_decomposition_determinant.module_map_teichmuller.integral_single, additive_combinatorics_sieve.integral_as_Ico]
    refine additive_combinatorics_sieve.integral_Ico_to_Ioi_weighted fun μ hμ => ?_
    simp [hz α m μ hμ]
  have h_inner_product_map : ∀ m, entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => b (none, scaled_ker_projection) m μ - b (some (.inr j), scaled_ker_projection) m μ)
      (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, scaled_ker_projection) m μ : ℝ) - b (some (.inr j), scaled_ker_projection) m μ) * min t μ / μ := by
    intro m
    rw [entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller, additive_combinatorics_sieve.integral_as_Ico, additive_combinatorics_sieve.integral_Ico_to_Ioi_weighted]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ field_finset_construction A₀ scaled_ker_projection, Cone.lift_sum_formula p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, single_weight_integral_sum n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ scaled_ker_projection), single_weight_integral_sum n (b (some (.inr j), τ'')) := by
    unfold field_finset_construction
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => top_val_eq _
        · refine Finset.sum_congr rfl fun τ hτ => ?_
          rw [top_val_eq, heq τ (Finset.mem_filter.1 hτ).2]
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, -, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp at hγ
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, single_weight_integral_sum n (b (some (.inr j), τ')) =
      single_weight_integral_sum n (b (some (.inr j), scaled_ker_projection)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ scaled_ker_projection), single_weight_integral_sum n (b (some (.inr j), τ'')) := by
    rw [Fintype.sum_eq_add_sum_compl scaled_ker_projection]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  unfold cone_bound_expression weighted_sum_with_integral
  rw [Real.coe_toNNReal _ ht, hA, top_val_eq, hsplit]
  simp only [h_inner_product_map]
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
