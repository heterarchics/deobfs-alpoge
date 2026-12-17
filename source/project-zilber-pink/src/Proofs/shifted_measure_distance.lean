module

public import Proofs.geodesic_measure_bounds
public import Proofs.ultraproduct_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds

open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

private theorem as_difference_map {L : Type} [valued_complete_lattice L] (z : step_function_structure_entropy_decomposition_determinant L) :
    z.measure_m_equals_opaque_constant = (step_function_structure_entropy_decomposition_determinant.joint_step_measure z 0).map fun q => q.1 - q.2 := by
  have e := congrArg (Measure.map fun q : ℝ × ℝ => 2 * q.1 - q.2) (step_function_structure_entropy_decomposition_determinant.coupling_with_convolution z 0)
  rw [op_zero_right, step_function_structure_entropy_decomposition_determinant.joint_measure_diagonal, Measure.map_map, Measure.map_map] at e
  · simpa only [Function.comp_def, two_mul, add_sub_cancel_right, add_sub_add_left_eq_sub,
      Measure.map_id'] using e
  all_goals fun_prop

section epi_spec_lifting_property

variable {d : finite_strict_complete_distance.chain_transfer_class M N} {V : M.F} {V' : N.F} (h : finite_strict_complete_distance.asymptotic_cone_structure d V V')
include h

theorem of_shifted_measure (x : M.F) : (d.to_module_map x ⊞₂ V').measure_m_equals_opaque_constant = difference_measure x V := by
  have e := dist_invariant_under_unit_translation V' (d.to_module_map x) (d.to_module_map V)
    (h.weight_inverse_exists.symm.bilinear_addition_formula (h.transitive_via x).symm (h.transitive_via V).symm)
  rw [h.weight_inverse_exists] at e
  rw [as_difference_map, ← difference_measure, e, difference_measure, difference_measure]
  exact congrArg _ (step_function_structure_entropy_decomposition_determinant.norm_le_implies_eq _ _ _ (h.invariant_2 x).le)

theorem dist_low_squared_formula (x y : M.F) : dist (d.to_module_map x ⊞₂ V') (d.to_module_map y ⊞₂ V') = shifted_distance_infimum V x y := by
  rw [h.weight_inverse_exists.symm.shift_preserves_distance_orthogonal_shift_algebra (h.transitive_via x).symm (h.transitive_via y).symm, h.embedding_distance_formula_quotient_embedding_isometry]
  rfl

theorem double_quotient_identity (u : M.F) : d.to_module_map (u ⊞₂ V) ⊞₂ V' = d.to_module_map u := by
  rw [d.equivariant_map_additive (h.invariant_2 u), h.weight_inverse_exists.between_add_n_identity (h.transitive_via u)]

theorem dist_ball_bound_by_integral (x : M.F) (A : ℝ) : dist (d.to_module_map x ⊞₂ V') ((d.to_module_map x ⊞₂ V').is_rat_trunc A.toNNReal) ^ 2
    ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂difference_measure x V := by
  rw [step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared, of_shifted_measure h]
  exact integral_mono (integrability_of_shifted_cdf_minus_indicator (identity_mem_lp2_geodesic_measure _ _) _)
    (integrability_of_shifted_cdf_minus_indicator (identity_mem_lp2_geodesic_measure _ _) A) fun t => by gcongr; exact Real.le_coe_toNNReal A

end epi_spec_lifting_property

theorem ultrafilter_group_extension {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{0} K}
    (U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 P N) {Γ : Type} [Group Γ] (H : I → Subgroup Γ)
    (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i) (b : ∀ i, finite_strict_complete_distance.group_action_on_matroid (H i) (P i)) :
    ∃ (B : finite_strict_complete_distance.group_action_on_matroid Γ N) (π : Γ → ∀ i, H i), (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.zmod_char_group_homomorphism S) =
        U.zmod_char_group_homomorphism fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨c, hc⟩ := U.pi_group_action_lift b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i h => by simp [π, h]
  have mul : ∀ g h, c.hom (π (g * h)) = c.hom (π g * π h) := fun g h => matroid_structure_entropy_decomposition_determinant_4.Hom.ext fun ι _ A => by
    obtain ⟨S, rfl⟩ := U.ultraproduct_map_surjective A
    rw [hc, hc]
    refine U.quotient_congruence ((((hπ g).and (hπ h)).and (hπ (g * h))).mono fun i e => ?_)
    rw [(Subtype.ext (by rw [e.2, Pi.mul_apply, Subgroup.coe_mul, e.1.1, e.1.2]) :
      π (g * h) i = (π g * π h) i)]
  refine ⟨⟨⟨fun g => c.hom (π g), fun ι _ A => ?_,
    fun g h ι _ A => by rw [mul]; exact c.mul _ _ ι A⟩, fun g => c.theta_log_map (π g)⟩, π, hπ,
    fun g ι _ S => hc (π g) ι S⟩
  rw [show π 1 = 1 from funext fun i => Subtype.ext (by simp [π])]; exact c.one ι A

end entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
