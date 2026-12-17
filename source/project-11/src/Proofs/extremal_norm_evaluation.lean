module

public import Proofs.good_pair_structure
public import Proofs.fiber_parallel_measure
public import Proofs.admissible_valuation_limit
public import Proofs.ultrafilter_product_map
public import Proofs.val_preserving_map_projection
import Proofs.norm_expansion_orthogonality
import Proofs.gauss_sum_one_point_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open Classical in
def evaluate_at_infty (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  limit_of_frobenius_twists p (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) t
def norm_at_infty (z : OnePoint (ZMod p) → M.F) : ℝ := norm_from_origin (evaluate_at_infty z OnePoint.infty)
namespace full_equivalence_data
def star (X : full_equivalence_data a) (l : ℝ≥0) (t : OnePoint K) : M.F := evaluate_at_infty (fun s => l • X.midpoint_def s) t
def S (X : full_equivalence_data a) : ℝ := norm_from_origin (X.star 1 OnePoint.infty)
def is_extremal_condition (X : full_equivalence_data a) : Prop :=
  norm_from_origin (X.star 1 OnePoint.infty) = (p - 1) * norm_from_origin (X.midpoint_def OnePoint.infty)
def compose_with_map (X : full_equivalence_data a) : M.F := evaluate_at_infty (fun s => X.F (one_point_to_finsupp s)) OnePoint.infty
def scaled_width_nnreal (X : full_equivalence_data a) : ℝ := norm_from_origin X.compose_with_map ^ 2
def distance_p1X_2L (X L : full_equivalence_data a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.midpoint_def OnePoint.infty) ((2 : ℝ≥0) • L.midpoint_def OnePoint.infty)
structure good_pair_structure_bounded_linear_combination_extremality (X P : full_equivalence_data a) : Prop where
  compat : all_four_evals_vanish X P
  lift_to_non_T_sigma : P.is_extremal_condition
  eq : X.S = distance_p1X_2L X P
end full_equivalence_data

section indexing_map_density_and_fiber_bounds
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem invFun_of_is_identity (s : OnePoint (ZMod p)) : Function.invFun (onepoint_embedding_zmodp_to_k (K := K) p) (onepoint_embedding_zmodp_to_k p s) = s :=
  Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective s
theorem card_image : (Finset.univ.map (onepoint_embedding_zmodp_to_k (K := K) p)).card = p + 1 := by
  rw [Finset.card_map, Finset.card_univ, three_point_set_card]
theorem sum_reindex_probabilistic_independence_bounds {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (onepoint_embedding_zmodp_to_k (K := K) p), f (Function.invFun (onepoint_embedding_zmodp_to_k p) v) = ∑ s, f s := by
  simp only [Finset.sum_map, invFun_of_is_identity]
private theorem card_at_least_three : 3 ≤ (Finset.univ.map (onepoint_embedding_zmodp_to_k (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [card_image]; omega
private theorem card_minus_two_eq_p_minus_one : ((Finset.univ.map (onepoint_embedding_zmodp_to_k (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [card_image]; push_cast; ring
private theorem equal_norm_implies {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z s) (z t)) {n : ℝ}
    (hn : ∀ s, norm_from_origin (z s) = n) : pairwise_separated_equal_norm (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) n := by
  refine ⟨fun a ha b hb hab => ho _ _ ?_, fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hb
  rw [invFun_of_is_identity, invFun_of_is_identity]
  exact fun e => hab (congrArg _ e)
private theorem full_equivalence_data.sum_eq_sum_over_finite_set (X : full_equivalence_data a) : pairwise_separated_equal_norm (Finset.univ.map (onepoint_embedding_zmodp_to_k p))
    (fun v => X.midpoint_def (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (norm_from_origin (X.midpoint_def OnePoint.infty)) :=
  equal_norm_implies (fun _ _ h => X.point_subspaces_orthogonal h) fun s => X.norm_constant_across_indices s _
end indexing_map_density_and_fiber_bounds
theorem eq_sum_via_invFun (z : OnePoint (ZMod p) → M.F) :
    norm_at_infty z = norm_from_origin (limit_under_at_top_construction p (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) := (invariant_under_point p _ _ _).symm
theorem invariant_under_hom (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (h : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
    (z : OnePoint (ZMod p) → M.F) : norm_at_infty (fun s => finite_strict_complete_distance.cone_maps_to_cone φ h (z s)) = norm_at_infty z :=
  (congrArg norm_from_origin (agg_commutes_with_hom p _ _ _ φ h)).trans (isometry_preserves_norm_probabilistic_independence_bounds_2 φ h _)
theorem invariant_under_GL2 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : norm_at_infty (fun s => z (γ • s)) = norm_at_infty z := by
  classical
  set γ' : GL (Fin 2) K := γ.map (algebraMap (ZMod p) K) with hγ
  have move : ∀ s, γ' • onepoint_embedding_zmodp_to_k p s = onepoint_embedding_zmodp_to_k p (γ • s) := fun s => (OnePoint.map_smul _ γ s).symm
  have nodes : (Finset.univ.map (onepoint_embedding_zmodp_to_k p)).image (γ' • ·) = Finset.univ.map (onepoint_embedding_zmodp_to_k (K := K) p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and, move]
    exact ⟨fun ⟨s, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨γ⁻¹ • s, by rwa [smul_inv_smul]⟩⟩
  have h := agg_gl_invariant p (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (fun v => z (γ • Function.invFun (onepoint_embedding_zmodp_to_k p) v)) OnePoint.infty γ'
  rw [nodes, congr_valuation_probabilistic_independence_bounds p _ _ (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) _ fun v boolean_component_weight => ?_] at h
  · exact (congrArg norm_from_origin h).symm.trans (norm_independent_of_basepoint_probabilistic_independence_bounds_2 p _ _ _ _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm, invFun_of_is_identity, invFun_of_is_identity,
      smul_inv_smul]
theorem scales_by_p (z : OnePoint (ZMod p) → M.F) : norm_at_infty (fun s => (p : ℝ≥0) • z s) = p * norm_at_infty z := by
  have h := agg_scaled_by_prime_power_zmod p (fun v : OnePoint K => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (norm_independent_of_basepoint_probabilistic_independence_bounds_2 p _ _ _ _).trans ((congrArg norm_from_origin h).trans (norm_smul_normed_cone_structure _ _))
theorem full_equivalence_data.S_equals (X : full_equivalence_data a) : X.S = norm_at_infty X.midpoint_def := by simp only [S, star, _root_.one_smul, norm_at_infty]
theorem full_equivalence_data.S_eq_bound_iff (X : full_equivalence_data a) : X.is_extremal_condition ↔ X.S = (p - 1) * norm_from_origin (X.midpoint_def OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem monotone_under_map_probabilistic_independence_bounds (hM : M.top_val = 1) (d : finite_strict_complete_distance.submodule_morphism M N) (z : OnePoint (ZMod p) → M.F) :
    norm_at_infty z ≤ norm_at_infty fun s => d.to_module_map (z s) := weight_monotone_under_embedding p _ _ _ d _
theorem triangle_inequality_probabilistic_independence_bounds (hM : M.top_val = 1) (z z' : OnePoint (ZMod p) → M.F) :
    norm_at_infty z ≤ norm_at_infty z' + ∑ s, dist (z s) (z' s) := by
  have h := dist_agg_le_sum_dist p (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (fun v : OnePoint K => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v))
    (fun v => z' (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) OnePoint.infty
  rw [sum_reindex_probabilistic_independence_bounds fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (evaluate_at_infty z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem squared_upper_bound_probabilistic_independence_bounds (hM : M.top_val = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, norm_from_origin (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → inner_product_form (z s) (z s') = t) : norm_at_infty z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine norm_sq_bound_equal_inner_products_probabilistic_independence_bounds_2 card_image (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v boolean_component_weight v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [invFun_of_is_identity, invFun_of_is_identity]
  exact fun e => h (congrArg _ e)
theorem squared_shift_formula (hM : M.top_val = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z s)) (h0 : ∑ s, inner_product_form (z s) n = 0) :
    norm_at_infty (fun s => z s ⊞₂ n) ^ 2 = norm_at_infty z ^ 2 + (p + 1) ^ 2 * norm_from_origin n ^ 2 := by
  have h₁ := norm_sq_expansion_weighted_sum (p := p) (N := Finset.univ.map (onepoint_embedding_zmodp_to_k p))
    (z := fun v : OnePoint K => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [sum_reindex_probabilistic_independence_bounds fun s => inner_product_form (z s) n, h0] at h₁
  simpa [three_point_set_card, norm_at_infty, evaluate_at_infty] using h₁
theorem vanishes_after_scaling (hM : M.top_val = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z s) (z t)) {n : ℝ}
    (hn : ∀ s, norm_from_origin (z s) = n) (h : (p - 1) * n ≤ norm_at_infty z) : norm_at_infty (fun s => (2 / ((p : ℝ≥0) + 1)) • z s) = 0 := by
  rw [eq_sum_via_invFun] at h ⊢
  refine (equal_norm_implies ho hn).sum_vanishes_when_card_theta_eq_two card_at_least_three (by rwa [card_minus_two_eq_p_minus_one]) ?_
  rw [card_image]
  push_cast
  field_simp
namespace full_equivalence_data
variable {X Y Z L : full_equivalence_data a} (hM : M.top_val = 1)
include hM
theorem star_scaling_law_bounded_linear_combination_extremality_2 (X : full_equivalence_data a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by
  simp only [star, eval_smul_distrib, _root_.one_smul]
theorem norm_of_star_equals_S (X : full_equivalence_data a) (l : ℝ≥0) (t) : norm_from_origin (X.star l t) = (l • X).S := by
  rw [star_scaling_law_bounded_linear_combination_extremality_2 hM]
  exact norm_independent_of_basepoint_probabilistic_independence_bounds_2 p _ _ _ _
theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [full_equivalence_data.star, h.midpoint_def]
theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg norm_from_origin (h.star hM 1 _)
theorem star_commutes_with_map (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a) (l t) : (X.le_map_bounded_linear_combination_extremality_3 i).star l t = i.to_module_map (X.star l t) := by
  simp only [star, evaluate_at_infty, commute_bounded_linear_combination_extremality_2, group_compatible_matroid_morphism.to_module_map, ← isometry_preserves_smul_matroid_filtration_valuation, agg_commutes_with_hom]
theorem map_preserves_S_bounded_linear_combination_extremality (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a) : (X.le_map_bounded_linear_combination_extremality_3 i).S = X.S :=
  (congrArg norm_from_origin (star_commutes_with_map hM i X 1 _)).trans (isometry_preserves_norm_probabilistic_independence_bounds_2 _ _ _)
theorem preserves_S_bounded_linear_combination_extremality_2 (X : full_equivalence_data a) : X.global_map.S = X.S := by
  obtain ⟨γ, h⟩ := gl2_action_on (K := K) (p := p)
  rw [S_equals, S_equals, funext (h X), invariant_under_GL2]
theorem preserves_S_bounded_linear_combination_extremality_3 (X : full_equivalence_data a) (ι) : (X.project_x ι).S = X.S := by
  obtain ⟨g, h⟩ := exists_reindexing_compatibility (a := a) ι
  rw [S_equals, S_equals, funext (h X)]
  exact invariant_under_hom _ _ _
theorem domination_increases_S {d : equivariant_matroid_morphism a b} {X' : full_equivalence_data b} (h : d.perm_preserves_agreement_sets X X') : X.S ≤ X'.S := by
  rw [S_equals, S_equals, funext h.midpoint_def]
  exact monotone_under_map_probabilistic_independence_bounds hM d.tosubmodule_morphism _
theorem S_squared_formula (X : full_equivalence_data a) : X.scaled_width_nnreal = (p + 1) ^ 2 * norm_from_origin (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') := dist_zero_scalar_mul X.v_and_v_prime_orthogonal _
  have h := squared_shift_formula hM X.midpoint_def ho (fun s => (mirror_eq_alternate_char ho).2
    (((mirror_eq_alternate_char X.v_and_v_prime_orthogonal).1 (X.equiv_relation_reflexive.equiv_preserves_betweenness_with_vertices s).1).subrelation_scalar_mult _))
    (Finset.sum_eq_zero fun s _ => X.evaluation_at_half_scale_is_zero s)
  simp only [(X.point_decomposition_via_midpoint _).1] at h
  rw [norm_smul_normed_cone_structure, mul_pow, norm_V_squared_formula, ← S_equals] at h
  refine h.trans ?_
  push_cast
  ring
theorem S_upper_bound_via_half_sum (X : full_equivalence_data a) : X.S ≤ (p - 1) * norm_from_origin (X.midpoint_def OnePoint.infty) := by
  rw [S_equals, eq_sum_via_invFun, ← card_minus_two_eq_p_minus_one (K := K)]
  exact X.sum_eq_sum_over_finite_set.pairwise_separated_sum_bound (Nat.le_of_succ_le card_at_least_three)
theorem S_triangle_inequality (X Y : full_equivalence_data a) : X.S ≤ Y.S + (p + 1) * dist (X.midpoint_def OnePoint.infty) (Y.midpoint_def OnePoint.infty) := by
  have h := triangle_inequality_probabilistic_independence_bounds hM X.midpoint_def Y.midpoint_def
  rw [Finset.sum_congr rfl fun s _ => dist_independent_of_index_bounded_linear_combination_extremality X Y s OnePoint.infty, Finset.sum_const, Finset.card_univ, three_point_set_card,
    nsmul_eq_mul, Nat.cast_succ] at h
  rwa [S_equals, S_equals]
theorem scalar_mul_S (X : full_equivalence_data a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [S_equals, S_equals, funext (eval_smul_distrib _ X), scales_by_p]
omit [IsAlgClosed K] hM in
theorem distance_squared_formula_bounded_linear_combination_extremality_2 (h : all_four_evals_vanish X L) : distance_p1X_2L X L ^ 2 =
    ((p + 1) ^ 2 * norm_from_origin (X.f 0) ^ 2 - 4 * (p + 1) * f_zero_distance X L + 4 * norm_from_origin (L.f 0) ^ 2) / 2 := by
  rw [distance_p1X_2L, dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, norm_smul_normed_cone_structure, smul_distance_invariant, mul_pow, mul_pow, norm_at_s_squared_formula, norm_at_s_squared_formula, h.inner_product_halved]
  push_cast
  ring
theorem is_extremal_condition.scaled_trivial_S_zero (h : L.is_extremal_condition) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [S_equals, funext (eval_smul_distrib _ L)]
  exact vanishes_after_scaling hM L.midpoint_def (fun _ _ h => L.point_subspaces_orthogonal h) (fun s => L.norm_constant_across_indices s _) (S_equals L ▸ (S_eq_bound_iff L).1 h).ge
theorem S_le_distance (X : full_equivalence_data a) (h : L.is_extremal_condition) : X.S ≤ distance_p1X_2L X L := by
  have h₁ := S_triangle_inequality hM X ((2 / ((p : ℝ≥0) + 1)) • L)
  have h₂ := normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure ((p : ℝ≥0) + 1) (X.midpoint_def OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • L.midpoint_def OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rwa [h.scaled_trivial_S_zero hM, zero_add, eval_smul_distrib, ← h₂] at h₁
omit [IsAlgClosed K] hM in
private theorem is_extremal_condition.existence_of_w_for_L (h : X.is_extremal_condition) : ∃ w : linear_recurrence_and_polynomial_bounds p M, dual_vector_structure (Finset.univ.map (onepoint_embedding_zmodp_to_k p))
    (fun v => X.midpoint_def (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (norm_from_origin (X.midpoint_def OnePoint.infty)) w :=
  X.sum_eq_sum_over_finite_set.existence_of_w_for_L card_at_least_three (by rw [card_minus_two_eq_p_minus_one, ← eq_sum_via_invFun, ← S_equals]; exact ((S_eq_bound_iff X).1 h).ge)
theorem S_bound_implies (h : (p - 1) * norm_from_origin (X.midpoint_def OnePoint.infty) ≤ X.S) : X.is_extremal_condition := le_antisymm (S_upper_bound_via_half_sum hM X) h
theorem S_squared_bound_implies (h : (p - 1) ^ 2 * norm_from_origin (X.midpoint_def OnePoint.infty) ^ 2 ≤ X.S ^ 2) : X.is_extremal_condition :=
  S_bound_implies hM (le_of_sq_le_sq (by rwa [mul_pow]) (norm_nonneg_normed_cone_structure_2 _))
open Classical in
theorem is_extremal_condition.weighted_cardinality (h : X.is_extremal_condition) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    limit_of_frobenius_twists p (T.map (onepoint_embedding_zmodp_to_k p)) (fun v => X.midpoint_def (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s) = X.midpoint_def s := by
  obtain ⟨w, hw⟩ := h.existence_of_w_for_L
  have sub : T.map (onepoint_embedding_zmodp_to_k (K := K) p) ⊆ Finset.univ.map (onepoint_embedding_zmodp_to_k p) := Finset.map_subset_map.2 T.subset_univ
  rw [← eval_at_point_probabilistic_independence_bounds, (hw.mono sub).sum_of_scaled_weight_eq_card_minus_two_smul (X.sum_eq_sum_over_finite_set.mono sub) (by simp [hT]), Finset.card_map, hT,
    show ((3 - 2 : ℕ) : ℝ≥0) = 1 by norm_num, _root_.one_smul,
    hw.support_pair (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.norm_constant_across_indices _ _), invFun_of_is_identity]
theorem is_extremal_condition.congr (h : X.is_extremal_condition) (e : Eqv X Y) : Y.is_extremal_condition := by
  rwa [S_eq_bound_iff, ← e.S hM, ← e.midpoint_def]
theorem scalar_mul_iff_property : ((p : ℝ≥0) • X).is_extremal_condition ↔ X.is_extremal_condition := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [S_eq_bound_iff, S_eq_bound_iff, scalar_mul_S hM, eval_smul_distrib, norm_smul_normed_cone_structure, NNReal.coe_natCast, mul_left_comm,
    mul_right_inj' hp]
theorem is_extremal_condition.integer_power_smul_preserves (h : X.is_extremal_condition) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).is_extremal_condition := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have step : ∀ n : ℤ, (((p : ℝ≥0) ^ (n + 1)) • X).is_extremal_condition ↔ (((p : ℝ≥0) ^ n) • X).is_extremal_condition := fun n => by
    rw [zpow_add_one₀ hp, mul_comm, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, scalar_mul_iff_property hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
theorem zero_smul_satisfies (X : full_equivalence_data a) : ((0 : ℝ≥0) • X).is_extremal_condition := S_bound_implies hM <| by
  rw [eval_smul_distrib, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, norm_zero_normed_cone_structure_2, mul_zero]
  exact norm_nonneg_normed_cone_structure_2 _
theorem is_extremal_condition.le_of_seq_limit {X : ℕ → full_equivalence_data a} (h : ∀ n, (X n).is_extremal_condition)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.is_extremal_condition := by
  have lim : Tendsto (fun n => dist ((X n).midpoint_def OnePoint.infty) (Y.midpoint_def OnePoint.infty)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => distance_bound_by_average (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁ := ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x := (0 : M.F)))).const_mul ((p : ℝ) - 1)
  have h₂ := (lim.const_mul ((p : ℝ) + 1)).const_add Y.S
  rw [mul_zero, add_zero] at h₂
  exact S_bound_implies hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((S_eq_bound_iff _).1 (h n)).ge.trans (S_triangle_inequality hM (X n) Y))
theorem is_extremal_condition.distance_map_preserves {d : equivariant_matroid_morphism a b} {X' : full_equivalence_data b} (h : X.is_extremal_condition) (hd : d.perm_preserves_agreement_sets X X') :
    X'.is_extremal_condition := by
  have hN : N.top_val = 1 := (submodule_invariant_field d.tosubmodule_morphism).trans hM
  refine S_bound_implies hN (le_trans ?_ (domination_increases_S hM hd))
  rw [hd.midpoint_def, equivariant_matroid_morphism.to_module_map, map_preserves_norm_probabilistic_independence_bounds_3, (S_eq_bound_iff X).1 h]
theorem coordinate_iff_property (i : group_compatible_matroid_morphism a b) : (X.le_map_bounded_linear_combination_extremality_3 i).is_extremal_condition ↔ X.is_extremal_condition := by
  rw [S_eq_bound_iff, S_eq_bound_iff, map_preserves_S_bounded_linear_combination_extremality hM, commute_bounded_linear_combination_extremality_2, group_compatible_matroid_morphism.to_module_map, isometry_preserves_norm_probabilistic_independence_bounds_2]
theorem is_extremal_condition.global_map (h : X.is_extremal_condition) : X.global_map.is_extremal_condition := by
  obtain ⟨γ, hγ⟩ := gl2_action_on (K := K) (p := p)
  rwa [S_eq_bound_iff, preserves_S_bounded_linear_combination_extremality_2 hM, hγ, norm_constant_across_indices X _ OnePoint.infty]
theorem is_extremal_condition.project_x (h : X.is_extremal_condition) (ι) : (X.project_x ι).is_extremal_condition := by
  obtain ⟨g, hg⟩ := exists_reindexing_compatibility (a := a) ι
  rwa [S_eq_bound_iff, preserves_S_bounded_linear_combination_extremality_3 hM, hg, group_action_on_matroid.to_module_map, isometry_preserves_norm_probabilistic_independence_bounds_2]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem good_tuple_structure_growth_sequence_moments.norm_at_s_squared_formula (h : good_tuple_structure_growth_sequence_moments X Y Z) (h0 : full_equivalence_data.f_zero_distance X Y = 0) (s) :
    norm_from_origin (Z.midpoint_def s) ^ 2 = norm_from_origin (X.midpoint_def s) ^ 2 + norm_from_origin (Y.midpoint_def s) ^ 2 := by
  rw [h.midpoint_def, norm_add_sq_x, h.1.functional_vanishes_on_flow h0, mul_zero, add_zero]
theorem is_extremal_condition.finsum_x (h : good_tuple_structure_growth_sequence_moments X Y Z) (h0 : f_zero_distance X Y = 0) (hX : X.is_extremal_condition) (hY : Y.is_extremal_condition) :
    Z.is_extremal_condition := by
  obtain ⟨w, hw⟩ := hX.existence_of_w_for_L
  obtain ⟨w', hw'⟩ := hY.existence_of_w_for_L
  refine S_squared_bound_implies hM ?_
  rw [h.norm_at_s_squared_formula h0, S_equals, funext h.midpoint_def, eq_sum_via_invFun, ← card_minus_two_eq_p_minus_one (K := K)]
  exact hw.quadratic_bound_orthogonal_pair hw' X.sum_eq_sum_over_finite_set Y.sum_eq_sum_over_finite_set card_at_least_three fun _ _ _ _ => h.1.functional_vanishes_on_flow h0 _ _
theorem is_extremal_condition.color_indicator (h : good_tuple_structure_growth_sequence_moments X Y Z) (h0 : f_zero_distance X Y = 0) (morphism_evaluation_at_points : Z.is_extremal_condition) : X.is_extremal_condition := by
  have h₁ : norm_at_infty (fun s => X.midpoint_def s ⊞₂ Y.midpoint_def s) ^ 2 ≤ norm_at_infty X.midpoint_def ^ 2 + _ :=
    norm_sq_shifted_config_bound hM Y.sum_eq_sum_over_finite_set (Nat.le_of_succ_le card_at_least_three) (fun _ _ _ _ => h.1.functional_vanishes_on_flow h0 _ _) _
  rw [← funext h.midpoint_def, ← S_equals, ← S_equals, (S_eq_bound_iff Z).1 morphism_evaluation_at_points, mul_pow, h.norm_at_s_squared_formula h0, card_minus_two_eq_p_minus_one] at h₁
  exact S_squared_bound_implies hM (by linarith)
theorem norm_bound_implies_property (h : (p ^ 2 + 1) * norm_from_origin (X.f 0) ^ 2 ≤ X.scaled_width_nnreal) : X.is_extremal_condition := by
  rw [S_squared_formula hM] at h
  refine S_squared_bound_implies hM ?_
  rw [norm_at_s_squared_formula]
  linarith
theorem good_pair_structure_bounded_linear_combination_extremality.distance_map_preserves {d : equivariant_matroid_morphism a b} {P : full_equivalence_data a} {X' P' : full_equivalence_data b} (h : good_pair_structure_bounded_linear_combination_extremality X P) (hX : d.perm_preserves_agreement_sets X X')
    (hP : d.perm_preserves_agreement_sets P P') : good_pair_structure_bounded_linear_combination_extremality X' P' := by
  have hN : N.top_val = 1 := (submodule_invariant_field d.tosubmodule_morphism).trans hM
  obtain ⟨hc, hip⟩ := hX.Le_implies_mem hP h.compat
  have hu := h.lift_to_non_T_sigma.distance_map_preserves hM hP
  have hg : distance_p1X_2L X' P' = distance_p1X_2L X P := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change distance_p1X_2L X' P' ^ 2 = distance_p1X_2L X P ^ 2
    rw [distance_squared_formula_bounded_linear_combination_extremality_2 hc, distance_squared_formula_bounded_linear_combination_extremality_2 h.compat, hip, hX.1, hP.1, equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3]
  exact ⟨hc, hu, le_antisymm (S_le_distance hN X' hu) (by rw [hg, ← h.eq]; exact domination_increases_S hM hX)⟩
end full_equivalence_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
