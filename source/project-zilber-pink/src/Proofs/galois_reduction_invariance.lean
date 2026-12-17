module
public import Proofs.galois_field_major_prop
public import Proofs.field_sieve_reduction_map
public import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem good_reduction_condition_field_sieve_construction.loc_action {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : saturation_set → ZMod ((P : ℕ) ^ n)} {V : saturation_set → 𝓞 L} (h : w.good_reduction_condition_field_sieve_construction P n τ E V) (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    w.good_reduction_condition_field_sieve_construction P n τ (loc_action g E) (loc_action g V) := by
  refine ⟨h.1.loc_action g, ?_⟩
  have hA : Loc fun ω => E ω ≠ w.gamma_existence_2 P n (V ω) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := left_kernel_of_one_minus_eps fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun ω => entropy_decomposition_determinant.probabilistic_independence_bounds.loc_action g E ω ≠ w.gamma_existence_2 P n (entropy_decomposition_determinant.probabilistic_independence_bounds.loc_action g V ω)) =
      entropy_decomposition_determinant.probabilistic_independence_bounds.loc_action g (fun ω => E ω ≠ w.gamma_existence_2 P n (V ω)) := rfl
  rw [e, prob_action_invariant g hA]
  exact h.2

private theorem reduction_commutes_gal_action (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative) (g : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F) :
    w.truncated_composition_in_kernel P (g • y) = g • w.truncated_composition_in_kernel P y := by
  simp only [main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel, dif_pos hP, masking_structure.field_map, reduction_data_field_valuation_galois.field_map]
  refine step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq (D := Set.univ) dense_univ fun a _ => ?_
  rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action,
    step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  simp only [w.truncation_pointwise_compatibility]
  exact w.commutes_with_action_lattice_configuration_box_element P (w.good_func_indep P hP) (w.ι P hP) g (y.step a)

theorem reduction_dist_gal_invariance (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative) (g : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico (P : ℕ) (predicate_monotone_in_radius_v2 P γ)) {e : saturation_set → ZMod (P : ℕ)} (he : proper_analytic_action_data e) :
    dist (w.truncated_composition_in_kernel P (g • y)) (w.omega_is_good.convolution_decomposition_under_partition P γ e) = dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.convolution_decomposition_under_partition P γ (loc_action g⁻¹ e)) := by
  have hb : g⁻¹ • w.omega_is_good.convolution_decomposition_under_partition P γ e = w.omega_is_good.convolution_decomposition_under_partition P γ (loc_action g⁻¹ e) := by
    unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.convolution_decomposition_under_partition
    rw [← Core.map_preserves_group_smul, (w.omega_is_good.digits P).eqv _ hγ g⁻¹ e he]
  rw [reduction_commutes_gal_action w P hP g y, ← smul_inv_smul g (w.omega_is_good.convolution_decomposition_under_partition P γ e), hb]
  exact _root_.dist_smul g _ _

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
