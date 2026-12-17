module
public import Proofs.field_sieve_construction
public import Proofs.density_parameter_bound
public import Proofs.cone_difference_lift

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.concentration_distance_and_product_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

open Classical in
theorem product_expansion_with_support_restriction {ν : Type} [Fintype ν] [DecidableEq ν] (P : Nat.Primes) (n : ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i))
    (E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n)) (hE : proper_analytic_action_data fun o i => E i o)
    (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0) :
    (span_of_finset_pairwise Finset.univ fun γ => span_of_finset_pairwise Finset.univ fun τ' =>
        if (γ, τ') ∈ restrict_theta_to_j then w.omega_is_good.span_membership_set P n (a (γ, τ')) (E (γ, τ')) else 0) =
      span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P n (a i) (E i) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have fiberwise_indep := additive_combinatorics_sieve.fiberwise_independent hE
    obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (additive_combinatorics_sieve.independent_family_probabilistic_independence_bounds hE)
      (x := fun i => mollifier_function_construction (w.omega_is_good.sys P h7) n (a i) (E i))
      fun i => ⟨(additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.omega_is_good.sys P h7) (ha i)).valid_implies_well_formed _ (fiberwise_indep i),
        (additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.omega_is_good.sys P h7) (ha i)).eqv.span_implies (fiberwise_indep i)⟩
    have h_core_morphism_zero : (w.omega_is_good.core P).core_morphism_map 0 = 0 := by
      have h := additive_combinatorics_sieve.Core.core_linear_map (w.omega_is_good.core P) (∅ : Finset Unit) (fun _ => 0)
      simpa [span_of_finset_pairwise] using h
    have hif : ∀ i, (if i ∈ restrict_theta_to_j then w.omega_is_good.span_membership_set P n (a i) (E i) else 0) =
        (w.omega_is_good.core P).core_morphism_map (mollifier_function_construction (w.omega_is_good.sys P h7) n (a i) (E i)) := by
      intro i
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7]
      split_ifs with hi
      · rfl
      · rw [ha0 i hi, additive_combinatorics_sieve.Cone.cone_at_zero_is_zero (w.omega_is_good.sys P h7) (fiberwise_indep i), h_core_morphism_zero]
    have opaque_X_property_from_group_data : (fun γ => span_of_finset_pairwise Finset.univ fun τ' =>
        if (γ, τ') ∈ restrict_theta_to_j then w.omega_is_good.span_membership_set P n (a (γ, τ')) (E (γ, τ')) else 0) =
        fun γ => (w.omega_is_good.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun τ' => mollifier_function_construction (w.omega_is_good.sys P h7) n (a (γ, τ')) (E (γ, τ'))) := by
      funext γ
      rw [additive_combinatorics_sieve.Core.core_linear_map (w.omega_is_good.core P)]
      exact finite_sum_congruence_scaled_grid_lattice_3 fun τ' _ => hif (γ, τ')
    rw [opaque_X_property_from_group_data, ← additive_combinatorics_sieve.Core.core_linear_map (w.omega_is_good.core P)]
    have hr : (fun i => w.omega_is_good.span_membership_set P n (a i) (E i)) =
        fun i => (w.omega_is_good.core P).core_morphism_map (mollifier_function_construction (w.omega_is_good.sys P h7) n (a i) (E i)) := by
      funext i
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7]
    rw [hr, ← additive_combinatorics_sieve.Core.core_linear_map (w.omega_is_good.core P)]
    congr 1
    rw [← additive_combinatorics_sieve.Cone.sub_5.cone_finset_sum_product hK Finset.univ Finset.univ (fun q => hmem q),
      Finset.univ_product_univ]
  · have hz : ∀ i, w.omega_is_good.span_membership_set P n (a i) (E i) = 0 := fun i => by
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_neg h7]
    simp only [hz, ite_self, additive_combinatorics_sieve.sum_of_zero_is_zero_additive_combinatorics_sieve]

end additive_combinatorics_sieve.Field.field_galois_approximation.concentration_distance_and_product_bounds
