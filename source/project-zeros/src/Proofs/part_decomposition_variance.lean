module
public import Proofs.extended_index_valuation_weight
public import Proofs.independent_family_cone
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.finset_sum_pairing_identities
public import Proofs.good_regime_eventual_bounds
public import Proofs.convex_finsum_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_data_field_sieve_construction.part_decomposition_and_variance_identity {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {reindexed_Q : κ ⊕ ι → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.approximation_data_field_sieve_construction sc (κ ⊕ ι) reindexed_Q a o) (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (hX : uniform_random_variable (fun t γ => X γ t)) :
    Λ.def_height_bounds_and_constructions_3 X = span_of_finset_pairwise Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ⊞₂
        span_of_finset_pairwise Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      is_nonpositive_on_special_set (span_of_finset_pairwise Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      norm_from_origin (span_of_finset_pairwise Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 =
        ∑ i, norm_from_origin (Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 ∧
      norm_from_origin (Λ.def_height_bounds_and_constructions_3 X) ^ 2 = ∑ γ, norm_from_origin (Λ.part γ (X γ)) ^ 2 := by
  classical
  have hU := indep_pi_iff.1 hX
  have hx : ∀ γ, is_nonpositive_on_special_set (Λ.part γ (X γ)) ∧ stabilizer_of_coloring (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.apply_satisfies γ _ (hU.1 γ), Λ.fix γ _ (hU.1 γ)⟩
  haveI : w.W.IsDense := additive_combinatorics_sieve.Field.Ext.is_dense_field_ext w.toExt
  obtain ⟨𝒦, cone_indep_bounds, hmem, hN⟩ := exists_normed_set_containing_family hU.2 hx
  have hA : span_of_finset_pairwise Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ∈ 𝒦 :=
    cone_indep_bounds.finsum_mem_cone fun α _ => hmem _
  have hB : span_of_finset_pairwise Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∈ 𝒦 :=
    cone_indep_bounds.finsum_mem_cone fun i _ => hmem _
  have hP : Λ.def_height_bounds_and_constructions_3 X ∈ 𝒦 := cone_indep_bounds.finsum_mem_cone fun γ _ => hmem γ
  refine ⟨?_, hN _ hB, ?_, (additive_combinatorics_sieve.Field.field_galois_approximation.block_2 (h := w.tomasking_structure) hU.2 hx hx).2.1⟩
  · refine cone_indep_bounds.ext hP (cone_indep_bounds.box _ hA _ hB) fun z hz => ?_
    rw [cone_indep_bounds.add _ hA _ hB z hz, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_data_field_sieve_construction.def_height_bounds_and_constructions_3, cone_indep_bounds.pairing_finset_sum hz fun γ _ => hmem γ, cone_indep_bounds.pairing_finset_sum hz fun α _ => hmem _,
      cone_indep_bounds.pairing_finset_sum hz fun i _ => hmem _, Fintype.sum_sum_type]
  · let v : κ ⊕ ι → w.W.M.F := Sum.elim (fun _ => 0) fun i => Λ.part (Sum.inr i) (X (Sum.inr i))
    have boolean_component_weight : ∀ γ, is_nonpositive_on_special_set (v γ) ∧ stabilizer_of_coloring (X γ) (v γ) := by
      rintro (α | i)
      · exact ⟨convex_finset_sum_and_digit_independence.zero_is_in_cone, filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _⟩
      · exact hx _
    have nat_abs_bound : ∀ γ, v γ ∈ 𝒦 := by
      rintro (α | i)
      · exact cone_indep_bounds.zero
      · exact hmem _
    have h_next_component : span_of_finset_pairwise Finset.univ v = span_of_finset_pairwise Finset.univ (v ∘ Function.Embedding.inr) :=
      cone_indep_bounds.finset_sum_embedding Function.Embedding.inr nat_abs_bound (by
        rintro (α | i) h
        · rfl
        · exact absurd ⟨i, rfl⟩ h)
    have hr := (additive_combinatorics_sieve.Field.field_galois_approximation.block_2 (h := w.tomasking_structure) hU.2 boolean_component_weight boolean_component_weight).2.1
    rw [h_next_component, Fintype.sum_sum_type] at hr
    refine Eq.trans hr ?_
    simp [v, norm_from_origin]

theorem approximation_data_field_sieve_construction.part_decomposition_sum_inr {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {reindexed_Q : κ ⊕ ι → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.approximation_data_field_sieve_construction sc (κ ⊕ ι) reindexed_Q a o) (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (hX : uniform_random_variable (fun t γ => X γ t))
    {tiling_type : Type} (Z : product_finite_type → tiling_type) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i, ∃ f : tiling_type → vec_mod_q w.D (reindexed_Q (Sum.inr i)), ∀ t, X (Sum.inr i) t = f (Z t)) :
    stabilizer_of_coloring Z (span_of_finset_pairwise Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) := by
  classical
  have hU := indep_pi_iff.1 hX
  refine (fixed_set_of_cocycle_nonempty_closed Z).1.span_of_finset_pairwise fun i _ => ?_
  obtain ⟨f, hf⟩ := one_point_weighted_sum_probabilistic_independence_bounds i
  exact (Λ.fix _ _ (hU.1 _)).mono fun t t' h => by rw [hf t, hf t', h]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.step_finite_decomposition
