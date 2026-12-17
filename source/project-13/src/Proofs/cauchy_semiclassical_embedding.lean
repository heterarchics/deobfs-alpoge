module

public import Proofs.busemann_function_bounds
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.evaluation_lipschitz_scaling

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
open asymptotic_bounds_and_scaling

variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {T : ℕ → partial_rref_form S.A}

private theorem distance_tendsto (p q : main_hypothesis_structure_main_estimates_and_descent_3 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (ultraproduct_metric_quotient.mk p) (ultraproduct_metric_quotient.mk q))) :=
  (ultraproduct_metric_quotient.distance_tendsto p q).congr fun i => inv_lam_mul_eq_div_lam S i _

private theorem exists_representative (x : S.X) : ∃ y : weighted_l1_space S, S.homogeneous_eval_membership_relation y.val x.1 ∧ x.1 = ultraproduct_metric_quotient.mk y := by
  obtain ⟨adm, b, e⟩ := S.rep_satisfies_homogeneous_polynomial_eval x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem group_action_lifts_to_representatives (g : ideal_saturation_main_theorems) (x : S.X) :
    ∃ y y' : weighted_l1_space S, x.1 = ultraproduct_metric_quotient.mk y ∧ (g • x).1 = ultraproduct_metric_quotient.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := exists_representative x
  obtain ⟨-, b, e'⟩ := (rep.map_scalar_mult g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem tendsto_inner_div_lambda_sq {x z : S.weighted_l1_ball} {y y'} (h : S.homogeneous_eval_membership_relation y x) (h' : S.homogeneous_eval_membership_relation y' z) :
    Tendsto (fun i => normed_smul_metric_space.inner_product_form (y i).shift_by_neg_mean (y' i).shift_by_neg_mean / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (normed_smul_metric_space.inner_product_form x z)) := by
  have lim := (h.inner_product_tendsto h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction (sub_unit_has_trivial_valuation S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).entropy_admissibility)
include H

private theorem embedding_commutes_with_action_busemann_bundle_construction (g : ideal_saturation_main_theorems) (x : S.X) : lipschitz_map_choice H (g • x).1 = g • lipschitz_map_choice H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := group_action_lifts_to_representatives g x
  rw [e, e', lipschitz_map_evaluates_nu, lipschitz_map_evaluates_nu, smul_mk_commutes]
  exact ultraproduct_metric_quotient.eventually_eq_implies_mk_eq (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.nu_equivariant _ _))

private theorem dist_embedding_image_from_origin (x : S.X) : dist (lipschitz_map_choice H x.1) (lipschitz_map_choice H 0) = normed_smul_metric_space.norm_from_origin x.1 := by
  obtain ⟨y, rep, e⟩ := exists_representative x
  refine tendsto_nhds_unique ?_ rep.tendsto_evaluation_at_limit.2.1
  rw [e, lipschitz_map_evaluates_nu, lipschitz_map_zero_busemann_bundle_construction_2]
  exact (distance_tendsto _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.dist_eq_norm_origin _))

private theorem seminorm_is_bounded (x : S.weighted_l1_ball) : katet_metric_space.midpoint_convex_function (distance_function x : structure_good_function S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective q
  obtain ⟨m, hm⟩ := ultraproduct_metric_quotient.ultraproduct_geodesic_existence p q ht
  rw [ultraproduct_metric_quotient.ultraproduct_geodesic_compatibility p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendsto_distance_function H y p).const_mul _).add ((tendsto_distance_function H y q).const_mul _))
    (tendsto_distance_function H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.b_is_additive _ _ _ t ht) (sq_nonneg _)

private theorem busemann_at_origin_is_zero (x : S.weighted_l1_ball) : distance_function x (lipschitz_map_choice H 0) = 0 := by
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  rw [lipschitz_map_zero_busemann_bundle_construction_2]
  refine tendsto_nhds_unique (tendsto_distance_function H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [main_hypothesis_structure_main_estimates_and_descent_3.pair_def, hi.b_at_zero_is_zero_restricted_product_l2_action, zero_div]

private theorem seminorm_scalar_mul (t : ℝ≥0) (x : S.weighted_l1_ball) (p : structure_good_function S T) : distance_function (t • x) p = t * distance_function x p := by
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  rw [ultraproduct_metric_quotient.smul_mk_commutes]
  refine tendsto_nhds_unique (tendsto_distance_function H _ p) (((tendsto_distance_function H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [ultraproduct_metric_quotient.scalar_multiply_sequence, hi.b_scalar_linearity, mul_div_assoc]

private theorem seminorm_action_invariance (g : ideal_saturation_main_theorems) (x : S.X) (p : structure_good_function S T) : distance_function (g • x).1 (g • p) = distance_function x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := group_action_lifts_to_representatives g x
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  rw [e, e', smul_mk_commutes]
  refine tendsto_nhds_unique (tendsto_distance_function H _ _) ((tendsto_distance_function H y p).congr' (H.mono fun i hi => ?_))
  simp only [main_hypothesis_structure_main_estimates_and_descent_3.map_scalar_mult, hy, hi.h_b_invariant]

private theorem seminorm_lipschitz_bound (x z : S.weighted_l1_ball) (p q : structure_good_function S T) :
    (distance_function x p - distance_function z p) - (distance_function x q - distance_function z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨y', rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective z
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective q
  refine le_of_tendsto_of_tendsto (((tendsto_distance_function H y p).sub (tendsto_distance_function H y' p)).sub
    ((tendsto_distance_function H y q).sub (tendsto_distance_function H y' q))) ((ultraproduct_metric_quotient.distance_tendsto y y').mul (distance_tendsto p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, inv_lam_mul_eq_div_lam, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.bilinear_form_difference_bound_restricted_product_l2_action _ _ _ _) (sq_nonneg _)

private theorem inner_le_seminorm_pairing (x z : S.X) : normed_smul_metric_space.inner_product_form x.1 z.1 ≤ distance_function x.1 (lipschitz_map_choice H z.1) := by
  obtain ⟨y, rep, e⟩ := exists_representative x
  obtain ⟨y', aeval_support_subset_expansion, e'⟩ := exists_representative z
  refine le_of_tendsto_of_tendsto (tendsto_inner_div_lambda_sq rep aeval_support_subset_expansion) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', lipschitz_map_evaluates_nu]
    exact tendsto_distance_function H y (nu_point_construction H y')
  · exact div_le_div_of_nonneg_right (hi.inner_product_inequality _ _) (sq_nonneg _)

private theorem dist_squared_inequality (x : S.weighted_l1_ball) (p : structure_good_function S T) :
    dist p (lipschitz_map_choice H x) ^ 2 ≤ dist p (lipschitz_map_choice H 0) ^ 2 + normed_smul_metric_space.norm_from_origin x ^ 2 - 2 * distance_function x p := by
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  rw [lipschitz_map_evaluates_nu, lipschitz_map_zero_busemann_bundle_construction_2]
  refine le_of_tendsto_of_tendsto ((distance_tendsto p _).pow 2) ((((distance_tendsto p main_hypothesis_structure_main_estimates_and_descent_3.pair_def).pow 2).add
    ((ultraproduct_metric_quotient.tendsto_evaluation_at_limit y).pow 2)).sub ((tendsto_distance_function H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [inv_lam_mul_eq_div_lam, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.dist_sq_bound _ _) (sq_nonneg _)

theorem instance_main_construction : (metric_space_construction H).entropy_admissibility where
  nu_equivariant := embedding_commutes_with_action_busemann_bundle_construction H
  lipschitz_2 x y := ((exists_lipschitz_map H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  dist_eq_norm_origin := dist_embedding_image_from_origin H
  b_is_additive x := seminorm_is_bounded H x.1
  b_at_zero_is_zero_restricted_product_l2_action x := busemann_at_origin_is_zero H x.1
  b_scalar_linearity t x := seminorm_scalar_mul H t x.1
  h_b_invariant := seminorm_action_invariance H
  bilinear_form_difference_bound_restricted_product_l2_action x y := seminorm_lipschitz_bound H x.1 y.1
  inner_product_inequality := inner_le_seminorm_pairing H
  dist_sq_bound x := dist_squared_inequality H x.1

end entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
