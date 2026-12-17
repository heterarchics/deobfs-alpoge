module
public import Proofs.p_adic_cone_construction
public import Proofs.modular_assignment_setup
import Proofs.cone_evaluation_decomposition
import Proofs.cone_decomposition_slices
import Proofs.entropy_distance_bounds
import Proofs.entropy_dependence_restriction
import Proofs.independent_family_props
import Proofs.coordinate_dependence_reindex
import Proofs.event_probability_bounds
import Proofs.renaming_agreement_properties
import Proofs.projection_renaming_subgroup
import Proofs.normed_cone_structure
import Proofs.convex_geometry_busemann

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (automorphic_data_structure_automorphic_equivariance_bounds : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem closed_ball_is_proper_additive_combinatorics_sieve_2 {X : Type*} [MetricSpace X] [katet_metric_space X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    katet_metric_space.closed_convex_nonempty (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have height_of_finite_family_nonneg : 0 ≤ t := ht.1
  have main_hypothesis_bundle_instance : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg height_of_finite_family_nonneg main_hypothesis_bundle_instance) (sq_nonneg _)
  have hsq : dist x (katet_metric_space.to_transfer_data y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 main_hypothesis_bundle_instance, mul_le_mul_of_nonneg_left hz2 height_of_finite_family_nonneg]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

private theorem cone_distance_bound_additive_combinatorics_sieve {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0}
    (h_kernel_cond : ∀ α i μ, A α i μ ≤ ϱ) {F F' : saturation_set → σ → ZMod (p ^ n)} (hF : proper_analytic_action_data F) (hF' : proper_analytic_action_data F') {τ'' : ℝ}
    (hτ : ∀ α, probability_x (fun o => F o α ≠ F' o α) ≤ τ'') :
    dist (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A F) (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A F') ≤
      4 * ϱ * Fintype.card σ * sqrt_three_tau_power_plus_tau_h τ'' (n * Real.log p) := by
  have hu := (indep_pi_iff (E := fun α o => F o α)).1 hF
  have hu' := (indep_pi_iff (E := fun α o => F' o α)).1 hF'
  have log_height_bound_2 : ∀ α, dist (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (A α) fun o => F o α) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (A α) fun o => F' o α) ≤
      4 * ϱ * sqrt_three_tau_power_plus_tau_h τ'' (n * Real.log p) := by
    intro α
    have hm := Cone.cone_lipschitz_bound (S := automorphic_data_structure_automorphic_equivariance_bounds) (hA α) (ϱ := ϱ) (fun μ _ => h_kernel_cond α 0 μ) (hu.1 α) (hu'.1 α)
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => F o α - F' o α :=
      ((hu.1 α).1.pair_height_add (hu'.1 α).1).comp fun x : ZMod (p ^ n) × ZMod (p ^ n) => x.1 - x.2
    have hH := entropy_bound_by_cardinality hloc 0
    have hpr : (probability_x fun o => F o α - F' o α ≠ 0) = probability_x fun o => F o α ≠ F' o α :=
      independent_family_measure.probability_congr fun o => sub_ne_zero
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := independent_family_measure.density_nonneg_equidistribution_zeta_properties_3 (fun o => F o α ≠ F' o α)
    have h1 := independent_family_measure.probability_at_most_one (fun o => F o α ≠ F' o α)
    have hb := binomial_entropy_power_bound h0 h1
    have hr : (probability_x fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow h0 (hτ α) (by norm_num)
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
    rw [sqrt_three_tau_power_plus_tau_h]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A F) (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A F')
      ≤ ∑ α ∈ Finset.univ, dist (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (A α) fun o => F o α) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (A α) fun o => F' o α) :=
        dist_weighted_avg_le_sum_dist _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * sqrt_three_tau_power_plus_tau_h τ'' (n * Real.log p) :=
        Finset.sum_le_sum fun α _ => log_height_bound_2 α
    _ = 4 * ϱ * Fintype.card σ * sqrt_three_tau_power_plus_tau_h τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem cone_localization_bound {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0}
    (h_kernel_cond : ∀ α i μ, A α i μ ≤ ϱ) {F : saturation_set → σ → ZMod (p ^ n)} (hF : proper_analytic_action_data F) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    {f : σ → Γ → ZMod (p ^ n)} {τ' : ℝ} (h_tau0_nonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, probability_x (fun o => F o α ≠ f α (Z o)) ≤ τ') :
    dist (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A F) (preserves_truncation Z (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A F)) ≤
      4 * ϱ * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * τ') (n * Real.log p) := by
  have hu := (indep_pi_iff (E := fun α o => F o α)).1 hF
  have h_cc_nonzero : 0 ≤ 4 * (ϱ : ℝ) * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * τ') (n * Real.log p) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have homogeneous_component_preserved_under_move : ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z → ∀ α, probability_x (fun o => F o α ≠ loc_action g F o α) ≤ 2 * τ' := by
    intro g hg α
    have hZ' : ∀ o, Z (g.1.symm o) = Z o := fun o => congrFun hg o
    have hloc : Loc (fun o => F o α ≠ f α (Z o)) :=
      modular_update_probability.loc_pair_fst_snd (hu.1 α).1 one_point_weighted_sum_probabilistic_independence_bounds (fun x y => x ≠ f α y)
    have hC : probability_x (fun o => loc_action g F o α ≠ f α (Z o)) = probability_x (fun o => F o α ≠ f α (Z o)) := by
      rw [← prob_action_invariant g hloc]
      congr 1
      funext o
      simp only [loc_action, Function.comp_apply, hZ']
    calc probability_x (fun o => F o α ≠ loc_action g F o α)
        ≤ probability_x (fun o => F o α ≠ f α (Z o)) + probability_x (fun o => loc_action g F o α ≠ f α (Z o)) :=
          modular_update_probability.measure_subadditivity_union fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ' := by rw [hC]; linarith [hf α]
  obtain ⟨I, hI⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hF.1
  have h_g_bound_2 : DependsOn F ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    left_kernel_of_one_minus_eps.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_d_exists : DependsOn Z ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    hI.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have w_mem : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A F) := (Cone.transform_output_property automorphic_data_structure_automorphic_equivariance_bounds hA hF).indep_implies_determined h_g_bound_2
  have hmem := renaming_stabilizer_and_projections.canonical_representative_in_set (I₀ := ∅) (Finset.disjoint_empty_right _) h_d_exists w_mem
    (closed_ball_is_proper_additive_combinatorics_sieve_2 (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A F) h_cc_nonzero) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.transform_preserves_validity automorphic_data_structure_automorphic_equivariance_bounds hA).eqv g F hF, dist_comm]
      exact cone_distance_bound_additive_combinatorics_sieve automorphic_data_structure_automorphic_equivariance_bounds hA h_kernel_cond hF (hF.loc_action g) (homogeneous_component_preserved_under_move g hg))
  rw [Metric.mem_closedBall] at hmem
  rw [dist_comm]
  exact hmem

end additive_combinatorics_sieve
