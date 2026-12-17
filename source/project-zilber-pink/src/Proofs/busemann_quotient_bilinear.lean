module
public import Proofs.busemann_bilinear_form
import Proofs.asymptotic_big_o_bounds
import Proofs.step_function_lipschitz_2

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
open asymptotic_bounds_and_scaling

variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {T : ℕ → partial_rref_form S.A}

private theorem lam_div_inequality {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  calc a / (S.lam i : ℝ) ^ 2 ≤ b * c / (S.lam i : ℝ) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [abs_inv_mul_eq_div, abs_inv_mul_eq_div]; ring

private theorem exists_representative_with_components {x : S.weighted_l1_ball} {y : ℕ → S.A.M.F} (h : S.structure_lt_m y x) :
    ∃ c : weighted_l1_space S, (∀ i, c.val i = (y i).is_rat_of) ∧ ultraproduct_metric_quotient.mk c = x := by
  have e := h.tendsto_norm_smul_seq.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  refine ⟨⟨fun i => (y i).is_rat_of, C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩,
    fun _ => rfl, ultraproduct_metric_quotient.eq_iff_tendsto_zero.2 (e.congr fun i => ?_)⟩
  · have d := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (sub_unit_trivial S.A) (y i) 0
    rwa [step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps] at d
  · rw [abs_inv_mul_eq_div, dist_comm]

private theorem tendsto_pairwise_ratio_to_inner {x z : S.weighted_l1_ball} {y y'} (h : S.structure_lt_m y x) (h' : S.structure_lt_m y' z) :
    Tendsto (fun i => normed_smul_metric_space.fin_sum_inclusion (y i).is_rat_of (y' i).is_rat_of / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (normed_smul_metric_space.fin_sum_inclusion x z)) := by
  obtain ⟨c, hc, rfl⟩ := exists_representative_with_components h
  obtain ⟨c', hc', rfl⟩ := exists_representative_with_components h'
  refine (ultraproduct_metric_quotient.binary_op_continuous c c').congr fun i => ?_
  rw [hc, hc']; ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).entropy_admissibility)
include H

private theorem proj_equivariance (g : ideal_saturation_main_theorems) (x : S.X) : lipschitz_selection_map H (g • x).1 = g • lipschitz_selection_map H x.1 := by
  obtain ⟨-, b, e⟩ := S.rep_satisfies_relation x
  obtain ⟨-, b', e'⟩ := ((S.rep_satisfies_relation x).map_submodule_by_linear g).1
  change lipschitz_selection_map H (S.asymptotic_lipschitz_map g x.1) = _
  rw [e', e, lipschitz_map_on_mk, lipschitz_map_on_mk, smul_mk_commutes]
  exact ultraproduct_metric_quotient.mk_eq_of_eventually_eq (H.mono fun i hi => hi.nu_equivariant (g i) _)

private theorem dist_proj_to_zero_equals_norm (x : S.X) : dist (lipschitz_selection_map H x.1) (lipschitz_selection_map H 0) = normed_smul_metric_space.p_adic_norm_formula x.1 := by
  have h := S.rep_satisfies_relation x
  have lim := h.tendsto_norm_smul_seq.2.1
  obtain ⟨-, b, e⟩ := h
  rw [e] at lim ⊢
  rw [lipschitz_map_on_mk, lipschitz_map_zero_busemann_bundle_construction_3]
  refine tendsto_nhds_unique (ultraproduct_metric_quotient.lift_distance_convergence _ _) (lim.congr' (H.mono fun i hi => ?_))
  simp only [pointwise_nu_selection, main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index]
  rw [abs_inv_mul_eq_div, hi.dist_eq_norm_origin]

private theorem geodesic_has_image_in_target (x : S.weighted_l1_ball) : katet_metric_space.midpoint_convex_function (quotient_bilinear_form x : structure_good_function S T → ℝ) := by
  intro p q t ht
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective q
  obtain ⟨z, hz⟩ := ultraproduct_metric_quotient.ultraproduct_convex_comb_exists p q ht
  rw [ultraproduct_metric_quotient.ultraproduct_convex_comb p q z ht hz]
  refine le_of_tendsto_of_tendsto (((bilinear_form_tendsto H y p).const_mul _).add ((bilinear_form_tendsto H y q).const_mul _))
    (bilinear_form_tendsto H y z) (H.mono fun i hi => ?_)
  dsimp only
  rw [hz, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hi.bilinear_form_is_continuous _ _ _ t ht) (sq_nonneg _)

private theorem vanishes_at_zero (x : S.weighted_l1_ball) : quotient_bilinear_form x (lipschitz_selection_map H 0) = 0 := by
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  rw [lipschitz_map_zero_busemann_bundle_construction_3]
  exact tendsto_nhds_unique (bilinear_form_tendsto H y main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index)
    (tendsto_const_nhds.congr' (H.mono fun i hi => by simp [main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index, hi.bilinear_form_vanishes_at_origin]))

private theorem norm_smul_eq_inner (t : ℝ≥0) (x : S.weighted_l1_ball) (p : structure_good_function S T) : quotient_bilinear_form (t • x) p = t * quotient_bilinear_form x p := by
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  rw [ultraproduct_metric_quotient.smul_mk_commutes]
  refine tendsto_nhds_unique (bilinear_form_tendsto H _ q)
    (((bilinear_form_tendsto H y q).const_mul (t : ℝ)).congr' (H.mono fun i hi => ?_))
  simp only [ultraproduct_metric_quotient.scalar_multiply_sequence, hi.b_scales_linearly, mul_div_assoc]

private theorem group_invariant_busemann_bundle_construction (g : ideal_saturation_main_theorems) (x : S.X) (p : structure_good_function S T) : quotient_bilinear_form (g • x).1 (g • p) = quotient_bilinear_form x.1 p := by
  obtain ⟨-, b, e⟩ := S.rep_satisfies_relation x
  obtain ⟨-, b', e'⟩ := ((S.rep_satisfies_relation x).map_submodule_by_linear g).1
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  change quotient_bilinear_form (S.asymptotic_lipschitz_map g x.1) _ = _
  rw [e', e, smul_mk_commutes]
  exact tendsto_nhds_unique (bilinear_form_tendsto H _ _)
    ((bilinear_form_tendsto H _ q).congr' (H.mono fun i hi => congrArg (· / _) (hi.h_b_invariant (g i) _ _).symm))

private theorem lipschitz_busemann_bundle_construction (x z : S.weighted_l1_ball) (p q : structure_good_function S T) :
    (quotient_bilinear_form x p - quotient_bilinear_form z p) - (quotient_bilinear_form x q - quotient_bilinear_form z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨y', rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective z
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective q
  refine le_of_tendsto_of_tendsto
    (((bilinear_form_tendsto H y p).sub (bilinear_form_tendsto H y' p)).sub ((bilinear_form_tendsto H y q).sub (bilinear_form_tendsto H y' q)))
    ((ultraproduct_metric_quotient.lift_distance_convergence y y').mul (ultraproduct_metric_quotient.lift_distance_convergence p q)) (H.mono fun i hi => ?_)
  dsimp only
  rw [← sub_div, ← sub_div, ← sub_div]
  exact lam_div_inequality i (hi.bilinear_lipschitz_bound _ _ _ _)

private theorem inner_le (x z : S.X) : normed_smul_metric_space.fin_sum_inclusion x.1 z.1 ≤ quotient_bilinear_form x.1 (lipschitz_selection_map H z.1) := by
  have hx := S.rep_satisfies_relation x
  have hz := S.rep_satisfies_relation z
  have lim := tendsto_pairwise_ratio_to_inner hx hz
  obtain ⟨-, b, e⟩ := hx
  obtain ⟨-, b', e'⟩ := hz
  rw [e, e'] at lim ⊢
  rw [lipschitz_map_on_mk]
  exact le_of_tendsto_of_tendsto lim (bilinear_form_tendsto H _ _)
    (H.mono fun i hi => div_le_div_of_nonneg_right (hi.inner_product_inequality_bound _ _) (sq_nonneg _))

private theorem squared_distance_inequality (x : S.weighted_l1_ball) (p : structure_good_function S T) :
    dist p (lipschitz_selection_map H x) ^ 2 ≤ dist p (lipschitz_selection_map H 0) ^ 2 + normed_smul_metric_space.p_adic_norm_formula x ^ 2 - 2 * quotient_bilinear_form x p := by
  obtain ⟨y, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
  rw [lipschitz_map_on_mk, lipschitz_map_zero_busemann_bundle_construction_3]
  refine le_of_tendsto_of_tendsto ((ultraproduct_metric_quotient.lift_distance_convergence q (pointwise_nu_selection H y)).pow 2)
    ((((ultraproduct_metric_quotient.lift_distance_convergence q main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index).pow 2).add ((ultraproduct_metric_quotient.tendsto_norm_smul_seq y).pow 2)).sub
      ((bilinear_form_tendsto H y q).const_mul 2)) (H.mono fun i hi => ?_)
  have h := div_le_div_of_nonneg_right (hi.dist_sq_bound (y.val i) (q.val i)) (sq_nonneg (S.lam i : ℝ))
  have e : ∀ a : ℝ, (|1 / (S.lam i : ℝ)| * a) ^ 2 = a ^ 2 / (S.lam i : ℝ) ^ 2 := fun a => by
    rw [abs_inv_mul_eq_div]; ring
  simp only [pointwise_nu_selection, main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index, e]
  rwa [sub_div, add_div, mul_div_assoc] at h

theorem structure_instance_construction_busemann_bundle_construction : (metric_space_construction H).entropy_admissibility where
  nu_equivariant g x := proj_equivariance H g x
  lipschitz_2 x z := by
    have h := (exists_lipschitz_selection H).choose_spec.1.dist_le_mul x.1 z.1
    rwa [NNReal.coe_one, one_mul] at h
  dist_eq_norm_origin x := dist_proj_to_zero_equals_norm H x
  bilinear_form_is_continuous x := geodesic_has_image_in_target H x.1
  bilinear_form_vanishes_at_origin x := vanishes_at_zero H x.1
  b_scales_linearly t x p := norm_smul_eq_inner H t x.1 p
  h_b_invariant g x p := group_invariant_busemann_bundle_construction H g x p
  bilinear_lipschitz_bound x z p q := lipschitz_busemann_bundle_construction H x.1 z.1 p q
  inner_product_inequality_bound x z := inner_le H x z
  dist_sq_bound x p := squared_distance_inequality H x.1 p

end entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
