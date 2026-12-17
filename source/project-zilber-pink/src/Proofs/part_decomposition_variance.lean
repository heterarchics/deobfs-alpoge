module
public import Proofs.extended_index_valuation
public import Proofs.independent_family_cones
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.finset_sum_pairing_identities
public import Proofs.good_regime_eventual_bounds
public import Proofs.convex_finsum_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem compatible_family_truncated_gauge_approximation.part_decomposition_and_variance_identity {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {algebraic_closure_Q_in_C : κ ⊕ ι → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.compatible_family_truncated_gauge_approximation sc (κ ⊕ ι) algebraic_closure_Q_in_C a o) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (hX : proper_analytic_action_data (fun t γ => X γ t)) :
    Λ.scaled_y0 X = span_of_finset_pairwise Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ⊞₂
        span_of_finset_pairwise Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      is_nonpositive_on_special_set (span_of_finset_pairwise Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      p_adic_norm_formula (span_of_finset_pairwise Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 =
        ∑ i, p_adic_norm_formula (Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 ∧
      p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 = ∑ γ, p_adic_norm_formula (Λ.part γ (X γ)) ^ 2 := by
  classical
  have hU := indep_pi_iff.1 hX
  have hx : ∀ γ, is_nonpositive_on_special_set (Λ.part γ (X γ)) ∧ stabilizer_of_coloring (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.valid_implies_well_formed γ _ (hU.1 γ), Λ.fix γ _ (hU.1 γ)⟩
  haveI : w.W.IsDense := additive_combinatorics_sieve.Field.Ext.is_dense_field_ext w.toExt
  obtain ⟨𝒦, cone_indep_bounds, hmem, hN⟩ := exists_normed_set_containing_family hU.2 hx
  have hA : span_of_finset_pairwise Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ∈ 𝒦 :=
    cone_indep_bounds.finsum_mem_cone fun α _ => hmem _
  have hB : span_of_finset_pairwise Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∈ 𝒦 :=
    cone_indep_bounds.finsum_mem_cone fun i _ => hmem _
  have hP : Λ.scaled_y0 X ∈ 𝒦 := cone_indep_bounds.finsum_mem_cone fun γ _ => hmem γ
  refine ⟨?_, hN _ hB, ?_, (additive_combinatorics_sieve.Field.field_galois_approximation.butterfly_exchange_law (h := w.tomasking_structure) hU.2 hx hx).2.1⟩
  · refine cone_indep_bounds.ext hP (cone_indep_bounds.box _ hA _ hB) fun z hz => ?_
    rw [cone_indep_bounds.add _ hA _ hB z hz, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatible_family_truncated_gauge_approximation.scaled_y0, cone_indep_bounds.pairing_finset_sum hz fun γ _ => hmem γ, cone_indep_bounds.pairing_finset_sum hz fun α _ => hmem _,
      cone_indep_bounds.pairing_finset_sum hz fun i _ => hmem _, Fintype.sum_sum_type]
  · let v : κ ⊕ ι → w.W.M.F := Sum.elim (fun _ => 0) fun i => Λ.part (Sum.inr i) (X (Sum.inr i))
    have boolean_component_weight : ∀ γ, is_nonpositive_on_special_set (v γ) ∧ stabilizer_of_coloring (X γ) (v γ) := by
      rintro (α | i)
      · exact ⟨convex_finset_sum_and_digit_independence.zero_is_in_cone, chain_of_boxes.holds_for_zero_good_regime_eventual_bounds _⟩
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
    have hr := (additive_combinatorics_sieve.Field.field_galois_approximation.butterfly_exchange_law (h := w.tomasking_structure) hU.2 boolean_component_weight boolean_component_weight).2.1
    rw [h_next_component, Fintype.sum_sum_type] at hr
    refine Eq.trans hr ?_
    simp [v, p_adic_norm_formula]

theorem compatible_family_truncated_gauge_approximation.part_decomposition_sum_inr {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {algebraic_closure_Q_in_C : κ ⊕ ι → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.compatible_family_truncated_gauge_approximation sc (κ ⊕ ι) algebraic_closure_Q_in_C a o) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (hX : proper_analytic_action_data (fun t γ => X γ t))
    {tiling_type : Type} (Z : saturation_set → tiling_type) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i, ∃ f : tiling_type → uniform_ball w.D (algebraic_closure_Q_in_C (Sum.inr i)), ∀ t, X (Sum.inr i) t = f (Z t)) :
    stabilizer_of_coloring Z (span_of_finset_pairwise Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) := by
  classical
  have hU := indep_pi_iff.1 hX
  refine (fixed_set_of_cocycle_nonempty_closed Z).1.span_of_finset_pairwise fun i _ => ?_
  obtain ⟨f, hf⟩ := one_point_weighted_sum_probabilistic_independence_bounds i
  exact (Λ.fix _ _ (hU.1 _)).mono fun t t' h => by rw [hf t, hf t', h]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure
