module
public import Proofs.invariant_action_approximation
public import Proofs.cone_defect_estimates
public import Proofs.renaming_group_projection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

def averaged_smoothed_function (G : Subgroup equiv_relabeling_as_monodromy_matrix) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : linear_recurrence_and_polynomial_bounds p W.M) (z : W.M.F) : ℝ :=
  𝔼 g : G, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t • ((g : equiv_relabeling_as_monodromy_matrix) • z)) w

def averaged_smoothed_function_with_offset (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (G : Subgroup equiv_relabeling_as_monodromy_matrix) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : linear_recurrence_and_polynomial_bounds p W.M)
    (θ : ℝ≥0) (u : W.M.F) : ℝ :=
  𝔼 g : G, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t • (u ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) w

variable {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : linear_recurrence_and_polynomial_bounds p W.M}

theorem averaged_smoothed_function_measurable : midpoint_convex_function (averaged_smoothed_function G s t w) := by
  intro x y τ hτ
  unfold averaged_smoothed_function
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun g _ => ?_
  have hc := martingale_type_via_monotone_linear_growth.sup_norm_continuous w (proportional_entries_from (K := positive_valuation_set p) p s) (t • ((g : equiv_relabeling_as_monodromy_matrix) • x)) (t • ((g : equiv_relabeling_as_monodromy_matrix) • y)) τ hτ
  rw [katet_metric_space.geodesic_smul_comm (g : equiv_relabeling_as_monodromy_matrix) x y hτ, normed_smul_metric_space.geodesic_smul_comm t _ _ hτ]
  exact hc

theorem averaged_smoothed_function_group_invariant {g : equiv_relabeling_as_monodromy_matrix} (hg : g ∈ G) (z : W.M.F) : averaged_smoothed_function G s t w (g • z) = averaged_smoothed_function G s t w z := by
  unfold averaged_smoothed_function
  simp_rw [smul_smul]
  refine Fintype.expect_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul]

theorem averaged_smoothed_function_lipschitz (z z' : W.M.F) :
    averaged_smoothed_function G s t w z - averaged_smoothed_function G s t w z' ≤ t * p_adic_norm_formula w * dist z z' := by
  unfold averaged_smoothed_function
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * p_adic_norm_formula w * dist z z' : ℝ) := Finset.expect_le_expect fun g _ => by
        have h := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z w (proportional_entries_from (K := positive_valuation_set p) p s) (t • ((g : equiv_relabeling_as_monodromy_matrix) • z)) (t • ((g : equiv_relabeling_as_monodromy_matrix) • z'))
        rw [normed_smul_metric_space.dist_smul_nnreal, _root_.dist_smul] at h
        calc _ ≤ (t : ℝ) * dist z z' * p_adic_norm_formula w := h
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem averaged_smoothed_function_lift_bound (z : W.M.F) : averaged_smoothed_function G s t w z ≤ averaged_smoothed_function G s t w (Lift.proj_fixed_points G z) := by
  haveI : Nonempty W.M.F := ⟨0⟩
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : equiv_relabeling_as_monodromy_matrix)⟩
  have hlip : LipschitzWith (t * (p_adic_norm_formula w).toNNReal) (averaged_smoothed_function G s t w) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := averaged_smoothed_function_lipschitz (G := G) (s := s) (t := t) (w := w) a b
    have h2 := averaged_smoothed_function_lipschitz (G := G) (s := s) (t := t) (w := w) b a
    rw [dist_comm b a] at h2
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    rw [Real.coe_toNNReal _ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 w)]
    exact ⟨h1, h2⟩
  have hK : closed_convex_nonempty {y : W.M.F | averaged_smoothed_function G s t w z ≤ averaged_smoothed_function G s t w y} := by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, show averaged_smoothed_function G s t w z ≤ averaged_smoothed_function G s t w z from le_rfl⟩⟩
    have hc := averaged_smoothed_function_measurable (G := G) (s := s) (t := t) (w := w) x y τ hτ
    have ha := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hx) (sub_nonneg.2 hτ.2)
    have hb := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hy) hτ.1
    show averaged_smoothed_function G s t w z ≤ _
    nlinarith
  have h0 : ∀ i ∈ (Finset.univ : Finset G), (0 : ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _i ∈ (Finset.univ : Finset G), (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hm := katet_metric_space.weighted_barycenter_in_convex_set Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) h0 h1 hK
    fun g _ => by
      show averaged_smoothed_function G s t w z ≤ averaged_smoothed_function G s t w ((g : equiv_relabeling_as_monodromy_matrix) • z)
      rw [averaged_smoothed_function_group_invariant g.2]
  rw [katet_metric_space.uniform_barycenter_is_fixed_point_projection] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  rw [hfix] at hm
  exact hm

theorem averaged_smoothed_offset_lipschitz (θ : ℝ≥0) (u u' : W.M.F) :
    averaged_smoothed_function_with_offset I₀ G s t w θ u - averaged_smoothed_function_with_offset I₀ G s t w θ u' ≤ t * p_adic_norm_formula w * dist u u' := by
  unfold averaged_smoothed_function_with_offset
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * p_adic_norm_formula w * dist u u' : ℝ) := Finset.expect_le_expect fun g _ => by
        set a := θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)
        have h := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z w (proportional_entries_from (K := positive_valuation_set p) p s) (t • (u ⊞₂ a)) (t • (u' ⊞₂ a))
        rw [normed_smul_metric_space.dist_smul_nnreal] at h
        have h2 := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra u a u' a
        rw [dist_self, add_zero] at h2
        calc _ ≤ (t : ℝ) * dist (u ⊞₂ a) (u' ⊞₂ a) * p_adic_norm_formula w := h
          _ ≤ (t : ℝ) * dist u u' * p_adic_norm_formula w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 t.2) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 w)
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem averaged_smoothed_offset_simplification (hG : ∀ g ∈ G, loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {u : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) u) (θ : ℝ≥0) :
    averaged_smoothed_function_with_offset I₀ G s t w θ u = averaged_smoothed_function G s t w (u ⊞₂ θ • indexed_module_construction W I₀) := by
  unfold averaged_smoothed_function_with_offset averaged_smoothed_function
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [binary_op_commutes_with_reindexing (hG g g.2) hu θ]

end additive_combinatorics_sieve
