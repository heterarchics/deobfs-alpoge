module
public import Proofs.field_sieve_reduction_map
public import Proofs.lipschitz_approximation_predicate
public import Proofs.field_element_sum_def
public import Proofs.error_amplification_sieve
public import Proofs.cone_evaluation_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem permutation_encoding_structure.shift_error_bound {ω : prime_weight_structure} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : saturation_set → uniform_ball w.D q} {x : w.W.M.F} {e τ τ' ε T : ℝ}
    (h : w.permutation_encoding_structure ω n a β X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : saturation_set → ZMod ((P : ℕ) ^ n), w.good_reduction_condition_field_sieve_construction P n τ E (w.twisted_module_map β X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.permutation_encoding_structure ω n a β X x (e + 4 * mutual_info_fano_fintype (τ + τ') T) τ' ε := by
  unfold main_construction_data_additive_combinatorics_sieve.permutation_encoding_structure at h ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono ω h le_rfl fun P hP hQ E' h_k_exists_3 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.omega_is_good.dist_bound_nearby_mod_p P ha imaginary_part_inequality hE.equiv_extension_preserves_injectivity h_k_exists_3.equiv_extension_preserves_injectivity (hE.relation_orthogonality h_k_exists_3) hτ (hT P hP)
  calc dist (w.truncated_composition_in_kernel P x) (w.omega_is_good.span_membership_set P n a E')
      ≤ dist (w.truncated_composition_in_kernel P x) (w.omega_is_good.span_membership_set P n a E) + dist (w.omega_is_good.span_membership_set P n a E) (w.omega_is_good.span_membership_set P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * mutual_info_fano_fintype (τ + τ') T := add_le_add (hQ E hE) hd

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
