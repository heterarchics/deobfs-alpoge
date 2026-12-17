module
public import Proofs.one_point_lattice_embedding
public import Proofs.iterated_convolution_concentration
public import Proofs.submodule_lattice_preserve

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4 finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def perturb_embedding (L : OnePoint K → filtration_structure_filtration_weight_decomposition M) (c : ℝ≥0) (s : OnePoint K) : filtration_structure_filtration_weight_decomposition (lift_additivity_formula M) :=
  lift_filter_from_submodule (linear_map_def M) rank_preserved_under_base_change (L s) ⊞₂ c • cross_rel M s

omit [IsAlgClosed K] in
private theorem one_point_has_distinct_one_point_lattice_measure_convolution (s : OnePoint K) : ∃ s', s ≠ s' := by
  by_cases h : s = OnePoint.infty
  · exact ⟨((0 : K) : OnePoint K), by rw [h]; exact (OnePoint.coe_ne_infty _).symm⟩
  · exact ⟨_, h⟩

section One
variable (hM : M.lift_sum_formula = 1) {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem scaled_points_opposite_relation (h : s ≠ s') (c : ℝ≥0) (x : filtration_structure_filtration_weight_decomposition M) :
    valid_params_probabilistic_independence_bounds (c • cross_rel M s) (c • cross_rel M s') (lift_filter_from_submodule (linear_map_def M) rank_preserved_under_base_change x) :=
  ((lattice_distinct_points_disjoint hM h).witness_equivalence_under_condition.1 (one_point_compatibility hM s s' x)).relation_smul_left c

theorem order_preservation_under_perturbation (h : s ≠ s') (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L s) (L s')) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (perturb_embedding L c s) (perturb_embedding L c s') :=
  (relation_pair_compatibility ((lattice_distinct_points_disjoint hM h).smul c) (map_preserves_relation_matroid_filtration_valuation _ _ o) (scaled_points_opposite_relation hM h c _) (scaled_points_opposite_relation hM h c _)).1

theorem scaled_order_witness (h : s ≠ s') (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L s) (L s')) {y : filtration_structure_filtration_weight_decomposition M} (k : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L s) (L s') y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (perturb_embedding L c s) (perturb_embedding L c s') (lift_filter_from_submodule (linear_map_def M) rank_preserved_under_base_change y) := by
  refine (order_preservation_under_perturbation hM h o).witness_equivalence_under_condition.2 ((relation_pair_compatibility ((lattice_distinct_points_disjoint hM h).smul c) (map_preserves_relation_matroid_filtration_valuation _ _ o)
    (scaled_points_opposite_relation hM h c _) (scaled_points_opposite_relation hM h c _)).2 _ (scaled_points_opposite_relation hM h c _) ?_)
  have e := o.witness_equivalence_under_condition.1 k
  rwa [valid_params_probabilistic_independence_bounds, map_preserves_distance_matroid_filtration_valuation, map_preserves_distance_matroid_filtration_valuation]

theorem scaled_value_multiplication_formula (hc : c ≠ 0) (s : OnePoint K) : (perturb_embedding L c s).measure_m_equals_opaque_constant = (L s).measure_m_equals_opaque_constant ∗ threshold_select_pair (c * (1 / 2)) := by
  have e : (cross_rel M s).measure_m_equals_opaque_constant = threshold_select_pair (1 / 2) := transform_eq_half (L := (lift_additivity_formula M).Sub Unit) (derived_module_dimension_one hM) (flat_subspace_measure_half hM s)
  rw [perturb_embedding, step_function_structure_entropy_decomposition_determinant.sup_convolution_marginal_sum, step_function_structure_entropy_decomposition_determinant.pair_measure_prod, isometry_preserves_norm_probabilistic_independence_bounds_3, scalar_mul_scales e hc]
  · rfl
  · intro a b
    exact indep_subspaces_measure_multiplicative (independent_family_one_point_lattice_measure_convolution hM) ⟨_, rfl⟩ ⟨s, b / c, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc _ _⟩

theorem scaled_distance_formula_one_point_lattice_measure_convolution (s : OnePoint K) : dist (lift_filter_from_submodule (linear_map_def M) rank_preserved_under_base_change (L s)) (perturb_embedding L c s) = c * (1 / 2) := by
  rw [perturb_embedding, dist_op_right, norm_smul_nnreal, cross_rel, transform_is_half (L := (lift_additivity_formula M).Sub Unit) (derived_module_dimension_one hM) (flat_subspace_measure_half hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem collinear_three_points_iff {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} {y : filtration_structure_filtration_weight_decomposition M} : triple_collinearity L y ↔
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (proportional_entries_from p (0 : ZMod p))) (L (proportional_entries_from p (1 : ZMod p))) y ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (proportional_entries_from p (0 : ZMod p))) (L (proportional_entries_from p .infty)) y ∧
        step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (proportional_entries_from p (1 : ZMod p))) (L (proportional_entries_from p .infty)) y := by
  rw [embed_zero_teichmuller_lift_aggregation, embed_one_teichmuller_lift_aggregation, ring_hom_preserves_infinity]
  rfl

omit [CharP K p] [IsAlgClosed K] in
theorem collinear_transfer {M' : finite_strict_complete_distance.{0} K} {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} {L' : OnePoint K → filtration_structure_filtration_weight_decomposition M'} {y : filtration_structure_filtration_weight_decomposition M} {y' : filtration_structure_filtration_weight_decomposition M'}
    (h : ∀ s s', s ≠ s' → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (proportional_entries_from p s)) (L (proportional_entries_from p s')) y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L' (proportional_entries_from p s)) (L' (proportional_entries_from p s')) y')
    (k : triple_collinearity L y) : triple_collinearity L' y' := by
  rw [collinear_three_points_iff p] at k ⊢
  have height_zero_one_bound_2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
  exact ⟨h _ _ height_zero_one_bound_2 k.1, h _ _ (OnePoint.coe_ne_infty _) k.2.1, h _ _ (OnePoint.coe_ne_infty _) k.2.2⟩

theorem scaled_lipschitz_preserved (hM : M.lift_sum_formula = 1) {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} (hL : separated_section_structure p L) (i : ℕ) :
    separated_section_structure p (perturb_embedding L ((p : ℝ≥0) ^ i)⁻¹) := by
  have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  refine ⟨fun s s' h => order_preservation_under_perturbation hM ((proportional_entries_from p).injective.ne h) (hL.weight_inverse_exists s s' h), fun s => ?_⟩
  have hz : ∀ v ∈ onepoint_image_finset_probabilistic_independence_bounds K, ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (Set.range ((linear_map_def M).app Unit)) Unit
      ((lift_filter_from_submodule (linear_map_def M) rank_preserved_under_base_change (L v)).step a) := fun v _ a => .gen ⟨_, rfl⟩
  have hz' : ∀ v ∈ onepoint_image_finset_probabilistic_independence_bounds K, ∀ a,
      matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive {U | ∃ s a, U = (cross_rel M s).step a} Unit ((((p : ℝ≥0) ^ i)⁻¹ • cross_rel M v).step a) :=
    fun v _ a => .gen ⟨v, _, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc _ _⟩
  have e₁ : limit_of_frobenius_twists p (onepoint_image_finset_probabilistic_independence_bounds K) L (proportional_entries_from p s) = L (proportional_entries_from p s) := hL.lift_to_non_T_sigma s
  have e₂ : limit_of_frobenius_twists p (onepoint_image_finset_probabilistic_independence_bounds K) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • cross_rel M v) (proportional_entries_from p s) =
      ((p : ℝ≥0) ^ i)⁻¹ • cross_rel M (proportional_entries_from p s) :=
    (scaling_preserves_property_one_point_lattice_measure_convolution p (satisfies_property_one_point_lattice_measure_convolution p hM) i).lift_to_non_T_sigma s
  have e := indep_sum_additivity p (onepoint_image_finset_probabilistic_independence_bounds K) _ _ (proportional_entries_from p s) (independent_family_one_point_lattice_measure_convolution hM) hz hz'
  rw [commorphism_preserves_weighted_sum, e₁, e₂] at e
  exact e

omit [IsAlgClosed K] in
theorem comp_preserves_measure {N P : finite_strict_complete_distance.{0} K} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : ∀ A, theta_log_map (M := N) (φ.app Unit A) = theta_log_map A)
    {ψ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom P.tomatroid_structure_entropy_decomposition_determinant_4} (hψ : ∀ A, theta_log_map (M := P) (ψ.app Unit A) = theta_log_map A) (A : M.Sub Unit) :
    theta_log_map (M := P) ((ψ.comp φ).app Unit A) = theta_log_map A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem map_comp_apply_x {N P : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) (hφ) (ψ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom P.tomatroid_structure_entropy_decomposition_determinant_4) (hψ) (x : filtration_structure_filtration_weight_decomposition M) :
    lift_filter_from_submodule (ψ.comp φ) (comp_preserves_measure hφ hψ) x = lift_filter_from_submodule ψ hψ (lift_filter_from_submodule φ hφ x) := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

structure partial_rref_form (L : OnePoint K → filtration_structure_filtration_weight_decomposition M) (r : ℝ) (ν : Measure ℝ) where
  N : finite_strict_complete_distance.{0} K
  mass : N.lift_sum_formula = 1
  φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4
  log_cubed_invariant_2 : ∀ A : M.Sub Unit, theta_log_map (M := N) (φ.app Unit A) = theta_log_map A
  T : OnePoint K → filtration_structure_filtration_weight_decomposition N
  indicator_invfun_summable : separated_section_structure p T
  transitive_via : ∀ s s' y, s ≠ s' → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (L (proportional_entries_from p s)) (L (proportional_entries_from p s')) y →
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (T (proportional_entries_from p s)) (T (proportional_entries_from p s')) (lift_filter_from_submodule φ log_cubed_invariant_2 y)
  dist_le : ∀ s, dist (T s) (lift_filter_from_submodule φ log_cubed_invariant_2 (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, step_function_structure_entropy_decomposition_determinant.bounded_support_step y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).is_rat_trunc A)
  law : ∀ s, (T s).measure_m_equals_opaque_constant = (L s).measure_m_equals_opaque_constant ∗ ν

variable {p} {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} {r r' : ℝ} {ν : Measure ℝ}

def partial_rref_form.integrable_zero_2 (hM : M.lift_sum_formula = 1) (hL : separated_section_structure p L) : partial_rref_form p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.identity_is_polynomial_growth _
  log_cubed_invariant_2 _ := rfl
  T := L
  indicator_invfun_summable := hL
  transitive_via _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨(L s).is_rat_trunc A, (step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps _ _).mono (add_zero _).ge, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def partial_rref_form.bounded_succ_instance [SFinite ν] (S : partial_rref_form p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    partial_rref_form p L r' (ν ∗ threshold_select_pair ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := lift_additivity_formula S.N
  mass := derived_module_dimension_one S.mass
  φ := (linear_map_def S.N).comp S.φ
  log_cubed_invariant_2 := comp_preserves_measure S.log_cubed_invariant_2 rank_preserved_under_base_change
  T := perturb_embedding S.T ((p : ℝ≥0) ^ i)⁻¹
  indicator_invfun_summable := scaled_lipschitz_preserved p S.mass S.indicator_invfun_summable i
  transitive_via s s' y ne k := by
    rw [map_comp_apply_x S.φ S.log_cubed_invariant_2 (linear_map_def S.N) rank_preserved_under_base_change]
    exact scaled_order_witness S.mass ((proportional_entries_from p).injective.ne ne) (S.indicator_invfun_summable.weight_inverse_exists s s' ne) (S.transitive_via s s' y ne k)
  dist_le s := by
    rw [map_comp_apply_x S.φ S.log_cubed_invariant_2 (linear_map_def S.N) rank_preserved_under_base_change]
    refine (dist_triangle _ (lift_filter_from_submodule (linear_map_def S.N) rank_preserved_under_base_change (S.T s)) _).trans ?_
    rw [dist_comm, scaled_distance_formula_one_point_lattice_measure_convolution S.mass, (map_is_isometry_matroid_filtration_valuation _ _).dist_eq]
    linarith [S.dist_le s]
  tail s A := by
    obtain ⟨y, hy, hd⟩ := S.tail s A
    obtain ⟨s', hs⟩ := one_point_has_distinct_one_point_lattice_measure_convolution s
    refine ⟨lift_filter_from_submodule (linear_map_def S.N) rank_preserved_under_base_change y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • cross_rel S.N s,
      (bounded_support_step.box (bounded_support_step.map_step_function _ _ _ hy) ((transform_satisfies_box_condition_at_half _).smul _)).mono (by linarith), ?_⟩
    rw [perturb_embedding, valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra ((lattice_distinct_points_disjoint S.mass hs).smul _) (scaled_points_opposite_relation S.mass hs _ _) (scaled_points_opposite_relation S.mass hs _ _),
      (map_is_isometry_matroid_filtration_valuation _ _).dist_eq]
    exact hd
  law s := by
    have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    rw [scaled_value_multiplication_formula S.mass hc, S.law, Measure.conv_assoc]

variable (p) in
def scale_factor (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem radius_sequence_positive (i₀ n : ℕ) : 0 < scale_factor p i₀ n :=
  NNReal.coe_pos.2 (inv_pos.2 (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))

theorem radius_sequence_halving (i₀ n : ℕ) : 2 * scale_factor p i₀ (n + 1) ≤ scale_factor p i₀ n := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hx : (0 : ℝ) < (p : ℝ) ^ (i₀ + n) := pow_pos (by linarith) _
  simp only [scale_factor, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, ← add_assoc, pow_succ, NNReal.coe_mul]
  rw [mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.2 hx.le)
    (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hp)

theorem lipschitz_structure_exists (hM : M.lift_sum_formula = 1) (hL : separated_section_structure p L) (i₀ n : ℕ) :
    Nonempty (partial_rref_form p L (scale_factor p i₀ 0 - scale_factor p i₀ n) (iterative_convolution_product (scale_factor p i₀) n)) := by
  induction n with
  | zero =>
    rw [sub_self]
    exact ⟨partial_rref_form.integrable_zero_2 hM hL⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih
    have h := radius_sequence_halving (p := p) i₀ n
    exact ⟨S.bounded_succ_instance (i₀ + n) (by simp only [scale_factor] at h ⊢; linarith)⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
