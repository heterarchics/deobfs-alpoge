module

public import Proofs.three_point_set_map
public import Proofs.convolution_measure_bounds
public import Proofs.lattice_valuation_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2 finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def perturb_embedding (L : OnePoint K → weight_support_and_adic_conditions M) (c : ℝ≥0) (s : OnePoint K) : weight_support_and_adic_conditions (half_module M) :=
  cone_maps_to_cone (half_module_hom M) rank_preserved_under_half_module_hom (L s) ⊞₂ c • cross_rel M s

section One
variable (hM : M.top_val = 1) {L : OnePoint K → weight_support_and_adic_conditions M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem perturbed_points_separated (h : s ≠ s') (c : ℝ≥0) (x : weight_support_and_adic_conditions M) :
    sieve_parameter_conditions (c • cross_rel M s) (c • cross_rel M s') (cone_maps_to_cone (half_module_hom M) rank_preserved_under_half_module_hom x) :=
  sieve_parameter_conditions.subrelation_scalar_mult (((lattice_distinct_points_disjoint hM h).step_decomposition_iff _).1 (meets_condition_lattices hM s s' x)) c

theorem perturbed_pair_separation (h : s ≠ s') (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L s) (L s')) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (perturb_embedding L c s) (perturb_embedding L c s') :=
  (box_product_relation (dist_zero_scalar_mul (lattice_distinct_points_disjoint hM h) c) ((preserves_order_relation _ _).2 o) (perturbed_points_separated hM h c _) (perturbed_points_separated hM h c _)).1

theorem perturbed_triple_separation (h : s ≠ s') (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L s) (L s')) {y : weight_support_and_adic_conditions M} (k : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L s) (L s') y) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (perturb_embedding L c s) (perturb_embedding L c s') (cone_maps_to_cone (half_module_hom M) rank_preserved_under_half_module_hom y) :=
  ((perturbed_pair_separation hM h o).step_decomposition_iff _).2 <|
    (box_product_relation (dist_zero_scalar_mul (lattice_distinct_points_disjoint hM h) c) ((preserves_order_relation _ _).2 o) (perturbed_points_separated hM h c _) (perturbed_points_separated hM h c _)).2 _
      (perturbed_points_separated hM h c y) ((((preserves_order_relation _ _).2 o).step_decomposition_iff _).1 (isometry_preserves_ternary_relation_iff _ _ o k))

theorem perturbed_measure_law (hc : c ≠ 0) (s : OnePoint K) : (perturb_embedding L c s).C_measure_equals = (L s).C_measure_equals ∗ threshold_select_pair (c * (1 / 2)) := by
  have prod := step_function_structure_entropy_decomposition_determinant.product_measure_of_product_measure (x := cone_maps_to_cone (half_module_hom M) rank_preserved_under_half_module_hom (L s)) (y := c • cross_rel M s) fun a b =>
    indep_meet_multiplicative (range_indep_steps hM) ⟨_, rfl⟩ ⟨s, _, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc _ b⟩
  rw [perturb_embedding, step_function_structure_entropy_decomposition_determinant.sup_convolution_vdistribution_formula, prod, cone_maps_to_cone, step_function_structure_entropy_decomposition_determinant.map_measure_preserved,
    scalar_mul_one_point_lattice_measure_convolution (x := cross_rel M s) (shifted_step_function_one_point_lattice_measure_convolution_5 (L := is_lattice (half_module M)) (transformed_M_preserves_condition hM) (one_point_map_eq_half hM s)) hc]
  rfl

theorem perturbation_distance (s : OnePoint K) : dist (cone_maps_to_cone (half_module_hom M) rank_preserved_under_half_module_hom (L s)) (perturb_embedding L c s) = c * (1 / 2) := by
  rw [perturb_embedding, dist_self_add_eq_norm, norm_smul_normed_cone_structure, cross_rel, shifted_step_function_one_point_lattice_measure_convolution_4 (L := is_lattice (half_module M)) (transformed_M_preserves_condition hM) (one_point_map_eq_half hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem triple_separation_characterization {L : OnePoint K → weight_support_and_adic_conditions M} {y : weight_support_and_adic_conditions M} : triple_collinearity L y ↔
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L (onepoint_embedding_zmodp_to_k p (0 : ZMod p))) (L (onepoint_embedding_zmodp_to_k p (1 : ZMod p))) y ∧
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L (onepoint_embedding_zmodp_to_k p (0 : ZMod p))) (L (onepoint_embedding_zmodp_to_k p .infty)) y ∧
        step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L (onepoint_embedding_zmodp_to_k p (1 : ZMod p))) (L (onepoint_embedding_zmodp_to_k p .infty)) y := by
  rw [ring_hom_preserves_zero_in_zmod, ring_hom_preserves_one_in_zmod, ring_hom_preserves_infinity, triple_collinearity]

omit [CharP K p] [IsAlgClosed K] in
theorem triple_separation_transfer {M' : finite_strict_complete_distance.{0} K} {L : OnePoint K → weight_support_and_adic_conditions M} {L' : OnePoint K → weight_support_and_adic_conditions M'} {y : weight_support_and_adic_conditions M} {y' : weight_support_and_adic_conditions M'}
    (h : ∀ s s', s ≠ s' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L (onepoint_embedding_zmodp_to_k p s)) (L (onepoint_embedding_zmodp_to_k p s')) y → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L' (onepoint_embedding_zmodp_to_k p s)) (L' (onepoint_embedding_zmodp_to_k p s')) y')
    (k : triple_collinearity L y) : triple_collinearity L' y' :=
  (triple_separation_characterization p).2 (((triple_separation_characterization p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))

theorem inverse_power_perturbation_separation (hM : M.top_val = 1) {L : OnePoint K → weight_support_and_adic_conditions M} (hL : separated_frobenius_compatible p L) (i : ℕ) :
    separated_frobenius_compatible p (perturb_embedding L ((p : ℝ≥0) ^ i)⁻¹) where
  H_dominates_image s s' h := perturbed_pair_separation hM ((onepoint_embedding_zmodp_to_k p).injective.ne h) (hL.H_dominates_image s s' h)
  lift_to_non_T_sigma s := by
    have ne : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    refine (independent_construction_additivity p (sl3_generators K) (fun v => cone_maps_to_cone (half_module_hom M) rank_preserved_under_half_module_hom (L v)) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • cross_rel M v)
      (onepoint_embedding_zmodp_to_k p s) (range_indep_steps hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ne _ a⟩).trans ?_
    rw [agg_commutes_with_hom, hL.lift_to_non_T_sigma s, (scaling_preserves_property_p p (lattice_satisfies_property_p p hM) i).lift_to_non_T_sigma s, perturb_embedding]

omit [IsAlgClosed K] in
theorem comp_preserves_measure {N P : finite_strict_complete_distance.{0} K} {φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : ∀ A, log_cubed_bound (M := N) (φ.app Unit A) = log_cubed_bound A)
    {ψ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom P.tomatroid_structure_entropy_decomposition_determinant_2} (hψ : ∀ A, log_cubed_bound (M := P) (ψ.app Unit A) = log_cubed_bound A) (A : M.Sub Unit) :
    log_cubed_bound (M := P) ((ψ.comp φ).app Unit A) = log_cubed_bound A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem comp_action_factors {N P : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (hφ) (ψ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom P.tomatroid_structure_entropy_decomposition_determinant_2) (hψ) (x : weight_support_and_adic_conditions M) :
    cone_maps_to_cone (ψ.comp φ) (comp_preserves_measure hφ hψ) x = cone_maps_to_cone ψ hψ (cone_maps_to_cone φ hφ x) := step_function_structure_entropy_decomposition_determinant.ext rfl

structure partial_rref_form (L : OnePoint K → weight_support_and_adic_conditions M) (r : ℝ) (ν : Measure ℝ) where
  N : finite_strict_complete_distance.{0} K
  mass : N.top_val = 1
  φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2
  log_cubed_invariant : ∀ A : M.Sub Unit, log_cubed_bound (M := N) (φ.app Unit A) = log_cubed_bound A
  T : OnePoint K → weight_support_and_adic_conditions N
  indicator_invfun_surjective : separated_frobenius_compatible p T
  step_bound_transfer : ∀ s s' y, s ≠ s' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (L (onepoint_embedding_zmodp_to_k p s)) (L (onepoint_embedding_zmodp_to_k p s')) y →
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (T (onepoint_embedding_zmodp_to_k p s)) (T (onepoint_embedding_zmodp_to_k p s')) (cone_maps_to_cone φ log_cubed_invariant y)
  dist_le : ∀ s, dist (T s) (cone_maps_to_cone φ log_cubed_invariant (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, step_function_structure_entropy_decomposition_determinant.bounded_support_step y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).truncate_step A)
  law : ∀ s, (T s).C_measure_equals = (L s).C_measure_equals ∗ ν

variable {p} {L : OnePoint K → weight_support_and_adic_conditions M} {r r' : ℝ} {ν : Measure ℝ}

def partial_rref_form.zero_2 (hM : M.top_val = 1) (hL : separated_frobenius_compatible p L) : partial_rref_form p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.to_nnreal_instance _
  log_cubed_invariant _ := rfl
  T := L
  indicator_invfun_surjective := hL
  step_bound_transfer _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def partial_rref_form.computable_succ_computable_function_closure_5 [SFinite ν] (S : partial_rref_form p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    partial_rref_form p L r' (ν ∗ threshold_select_pair ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := half_module S.N
  mass := transformed_M_preserves_condition S.mass
  φ := (half_module_hom S.N).comp S.φ
  log_cubed_invariant := comp_preserves_measure S.log_cubed_invariant rank_preserved_under_half_module_hom
  T := perturb_embedding S.T ((p : ℝ≥0) ^ i)⁻¹
  indicator_invfun_surjective := inverse_power_perturbation_separation p S.mass S.indicator_invfun_surjective i
  step_bound_transfer s s' y ne k := by
    rw [comp_action_factors S.φ S.log_cubed_invariant _ rank_preserved_under_half_module_hom]
    exact perturbed_triple_separation S.mass ((onepoint_embedding_zmodp_to_k p).injective.ne ne) (S.indicator_invfun_surjective.H_dominates_image s s' ne) (S.step_bound_transfer s s' y ne k)
  dist_le s := by
    rw [comp_action_factors S.φ S.log_cubed_invariant _ rank_preserved_under_half_module_hom]
    refine (dist_triangle_left _ _ (cone_maps_to_cone (half_module_hom S.N) rank_preserved_under_half_module_hom (S.T s))).trans ?_
    have := (isometry_is_isometry (half_module_hom S.N) rank_preserved_under_half_module_hom).dist_eq (S.T s) (cone_maps_to_cone S.φ S.log_cubed_invariant (L s))
    exact (add_le_add (perturbation_distance S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, of_target⟩ := S.tail s A
    refine ⟨cone_maps_to_cone (half_module_hom S.N) rank_preserved_under_half_module_hom y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • cross_rel S.N s,
      (bounded_support_step.box (bounded_support_step.ball_map _ _ _ hy) ((shifted_step_function_low_bound _).smul _)).mono (by linarith), (shift_isometry ..).trans ?_⟩
    rwa [dist_self, add_zero, (isometry_is_isometry _ _).dist_eq]
  law s := by
    rw [perturbed_measure_law S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]

variable (p) in
def scale_factor (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem scale_factor_pos (i₀ n : ℕ) : 0 < scale_factor p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold scale_factor
  positivity

theorem scale_factor_halving (i₀ n : ℕ) : 2 * scale_factor p i₀ (n + 1) ≤ scale_factor p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : scale_factor p i₀ n = p * scale_factor p i₀ (n + 1) := by
    simp only [scale_factor, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (scale_factor_pos _ _).le

theorem measure_structure_exists (hM : M.top_val = 1) (hL : separated_frobenius_compatible p L) (i₀ n : ℕ) :
    Nonempty (partial_rref_form p L (scale_factor p i₀ 0 - scale_factor p i₀ n) (iterative_convolution_product (scale_factor p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨partial_rref_form.zero_2 hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.computable_succ_computable_function_closure_5 (i₀ + n) ?_⟩
    change _ + scale_factor p i₀ n * _ ≤ _
    linarith [scale_factor_halving (p := p) i₀ n]
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
