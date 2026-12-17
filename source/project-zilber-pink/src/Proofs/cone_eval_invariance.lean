module
public import Proofs.cone_max_gaussian_bounds
public import Proofs.projection_renaming_subgroup
public import Proofs.uniform_random_variable_equiv
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.probabilistic_independence_bounds_6

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (η : linear_recurrence_and_polynomial_bounds p W.M) (s : OnePoint (positive_valuation_set p))

theorem cone_eval_invariant_under_stabilizer {g : equiv_relabeling_as_monodromy_matrix} (hg : ∀ s', g • η.box_sum_over_finite_set s' = η.box_sum_over_finite_set s') (z : W.M.F) :
    martingale_type_via_monotone_linear_growth.derivation_image s (g • z) η = martingale_type_via_monotone_linear_growth.derivation_image s z η := by
  have hη : η.hom (W.act.hom g) (W.log_bound_invariant g Unit) = η :=
    martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s' => by rw [martingale_type_via_monotone_linear_growth.hom_app_unit]; exact hg s'
  conv_lhs => rw [← hη]
  exact martingale_type_via_monotone_linear_growth.beta_homomorphism_invariance η s z (W.act.hom g) (W.log_bound_invariant g Unit)

theorem continuous_in_second_arg : Continuous fun z : W.M.F => martingale_type_via_monotone_linear_growth.derivation_image s z η := by
  refine LipschitzWith.continuous (K := (p_adic_norm_formula η).toNNReal) (LipschitzWith.of_dist_le_mul fun z z' => ?_)
  have h1 := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z η s z z'
  have h2 := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z η s z' z
  rw [dist_comm z' z] at h2
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (show (0 : ℝ) ≤ p_adic_norm_formula η from dist_nonneg)]
  constructor <;> linarith

theorem cone_eval_monotonicity {Δ : Type} {T : saturation_set → Δ} {I : Finset pair_index_type_entropy_decomposition_determinant} (hT : DependsOn T (I : Set pair_index_type_entropy_decomposition_determinant)) {u : W.M.F}
    (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) (hinv : ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g T = T → martingale_type_via_monotone_linear_growth.derivation_image s (g • u) η = martingale_type_via_monotone_linear_growth.derivation_image s u η) :
    martingale_type_via_monotone_linear_growth.derivation_image s u η ≤ martingale_type_via_monotone_linear_growth.derivation_image s (preserves_truncation T u) η := by
  refine renaming_stabilizer_and_projections.canonical_representative_in_set (I₀ := ∅) (Finset.disjoint_empty_right _) hT hu
    (A := {w | martingale_type_via_monotone_linear_growth.derivation_image s u η ≤ martingale_type_via_monotone_linear_growth.derivation_image s w η}) ⟨isClosed_le continuous_const (continuous_in_second_arg η s), ?_, ⟨u, show martingale_type_via_monotone_linear_growth.derivation_image s u η ≤ martingale_type_via_monotone_linear_growth.derivation_image s u η from le_rfl⟩⟩ ?_
  · intro x hx y hy t ht
    have hx' : martingale_type_via_monotone_linear_growth.derivation_image s u η ≤ martingale_type_via_monotone_linear_growth.derivation_image s x η := hx
    have hy' : martingale_type_via_monotone_linear_growth.derivation_image s u η ≤ martingale_type_via_monotone_linear_growth.derivation_image s y η := hy
    refine le_trans ?_ (martingale_type_via_monotone_linear_growth.sup_norm_continuous η s x y t ht)
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hx'), mul_nonneg ht.1 (sub_nonneg.2 hy')]
  · intro g J hg _ _
    exact le_of_eq (hinv g hg).symm

end additive_combinatorics_sieve.Cone
