module

public import Proofs.probabilistic_independence_bounds_3
public import Proofs.cone_pair_additivity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}

section composite_algebraic_properties_structure
variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
@[simp] theorem invFun_of_is_identity (v : OnePoint (ZMod p)) : Function.invFun (lattice_span_set (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) (lattice_span_set p v) = v :=
  Function.leftInverse_invFun (lattice_span_set p).injective v
theorem sum_congr_left (h : ∀ v ∈ N, z v = z' v) : map_fiber_function p N z s = map_fiber_function p N z' s :=
  congr_valuation_probabilistic_independence_bounds p _ _ _ _ (Finset.forall_mem_map.2 fun v frame_derivative_formula => by simpa using h v frame_derivative_formula)
theorem distance_triangle_inequality_sum : dist (map_fiber_function p N z s) (map_fiber_function p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (dist_agg_le_sum_dist p _ _ _ _).trans_eq (by simp)
theorem zero_map_x : map_fiber_function p N (fun _ => (0 : M.F)) s = 0 := agg_zero_eq_zero p _ _
theorem independent_of_choice (s') : norm_from_origin (map_fiber_function p N z s) = norm_from_origin (map_fiber_function p N z s') := norm_independent_of_basepoint_probabilistic_independence_bounds_2 p _ _ _ _
variable {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, sieve_parameter_conditions n n' (z v))
include hn hk
theorem orthogonality_of_sum : sieve_parameter_conditions n n' (map_fiber_function p N z s) :=
  (hn.step_decomposition_iff _).1 (distance_preserved_under_construction p _ _ _ hn (Finset.forall_mem_map.2 fun v frame_derivative_formula => by
    simpa using (hn.step_decomposition_iff _).2 (hk v frame_derivative_formula)))
theorem sum_shift_by_scalar (c : ℝ≥0) : map_fiber_function p N (fun v => z v ⊞₂ c • n) s = map_fiber_function p N z s ⊞₂ (N.card * c) • n := by
  have := shift_linearity_of_construction p (N.map (lattice_span_set p)) (fun v => z (Function.invFun (lattice_span_set p) v)) (lattice_span_set p s) hn
    (Finset.forall_mem_map.2 fun v frame_derivative_formula => by simpa using (hn.step_decomposition_iff _).2 (hk v frame_derivative_formula)) fun _ => c
  simpa [map_fiber_function] using this
end composite_algebraic_properties_structure

section good_family_preservation
variable {s t : OnePoint (ZMod p)}
theorem first_coord_times_third_eq_zero (s : OnePoint (ZMod p)) : one_point_to_dual s (one_point_to_finsupp s) = 0 := bilinear_form_vanishes_iff_eq_public.2 rfl
theorem pairwise_nonzero (h : s ≠ t) : one_point_to_dual s (one_point_to_finsupp t) ≠ 0 := mt bilinear_form_vanishes_iff_eq_public.1 h
theorem pair_linear_independent_lipschitz_homomorphism_fiber_function_2 (h : s ≠ t) : LinearIndependent (ZMod p) ![one_point_to_finsupp s, one_point_to_finsupp t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (one_point_to_dual s) e
    have h₂ := congrArg (one_point_to_dual t) e
    simp only [map_add, _root_.map_smul, first_coord_times_third_eq_zero, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (pairwise_nonzero h.symm), (mul_eq_zero.1 h₁).resolve_right (pairwise_nonzero h)⟩
theorem pair_linear_independent_lipschitz_homomorphism_fiber_function_3 (h : s ≠ t) : LinearIndependent (ZMod p) ![one_point_to_dual s, one_point_to_dual t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (one_point_to_finsupp s)
    have h₂ := LinearMap.congr_fun e (one_point_to_finsupp t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, first_coord_times_third_eq_zero, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (pairwise_nonzero h), (mul_eq_zero.1 h₁).resolve_right (pairwise_nonzero h.symm)⟩
end good_family_preservation

variable (B : admissible_data_probabilistic_independence_bounds p M)
abbrev valuation_eventually_max (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (one_point_to_finsupp s)
abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (one_point_to_dual s)
def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)
def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (dual_eval_map p 0) ⊞₂ B.H γ (dual_eval_map p 1)
def midpoint_def (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (valuation_eventually_max B γ s ⊞₂ hyp B γ s)
abbrev embed_lipschitz_homomorphism_fiber_function (x : B.M₀.F) : M.F := finite_strict_complete_distance.cone_maps_to_cone B.φ (B.neg_log Unit) x
include B in
theorem sub_unit_has_trivial_valuation : M.top_val = 1 := by
  rw [← B.mass, finite_strict_complete_distance.top_val, finite_strict_complete_distance.top_val, ← B.neg_log Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') {s t : OnePoint (ZMod p)}
include hγ
theorem F_eq_via_subtype (d) : B.F γ d = embed_lipschitz_homomorphism_fiber_function B ((B.B.invariant_extends_to_all_levels ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem H_eq_via_subtype (φ) : B.H γ φ = embed_lipschitz_homomorphism_fiber_function B ((B.B.invariant_extends_to_all_levels ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
theorem V_unique : V B γ = embed_lipschitz_homomorphism_fiber_function B (B.B.invariant_extends_to_all_levels ⟨γ, hγ⟩).V := by rw [V, F_eq_via_subtype B hγ, F_eq_via_subtype B hγ, ← isometry_preserves_addition_matroid_filtration_valuation]; rfl
theorem V_prime_equals : V' B γ = embed_lipschitz_homomorphism_fiber_function B (B.B.invariant_extends_to_all_levels ⟨γ, hγ⟩).V' := by rw [V', H_eq_via_subtype B hγ, H_eq_via_subtype B hγ, ← isometry_preserves_addition_matroid_filtration_valuation]; rfl
theorem eq_transformed (s) : midpoint_def B γ s = embed_lipschitz_homomorphism_fiber_function B ((B.B.invariant_extends_to_all_levels ⟨γ, hγ⟩).midpoint_def s) := by
  rw [midpoint_def, valuation_eventually_max, hyp, F_eq_via_subtype B hγ, H_eq_via_subtype B hγ, ← isometry_preserves_addition_matroid_filtration_valuation, ← isometry_preserves_smul_matroid_filtration_valuation]; rfl
theorem v_and_v_prime_orthogonal : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (V B γ) (V' B γ) := by
  rw [V_unique B hγ, V_prime_equals B hγ]
  exact (isometry_preserves_relation_iff _ _).2 (full_equivalence_data.v_and_v_prime_orthogonal _)
theorem distinct_independent (h : s ≠ t) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (midpoint_def B γ s) (midpoint_def B γ t) := by
  rw [eq_transformed B hγ, eq_transformed B hγ]
  exact (isometry_preserves_relation_iff _ _).2 (full_equivalence_data.point_subspaces_orthogonal _ h)
theorem point_decomposition_via_midpoint (s) : midpoint_def B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = valuation_eventually_max B γ s ∧
    midpoint_def B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [eq_transformed B hγ, V_unique B hγ, V_prime_equals B hγ, valuation_eventually_max, hyp, F_eq_via_subtype B hγ, H_eq_via_subtype B hγ, ← isometry_preserves_smul_matroid_filtration_valuation, ← isometry_preserves_smul_matroid_filtration_valuation, ← isometry_preserves_addition_matroid_filtration_valuation,
    ← isometry_preserves_addition_matroid_filtration_valuation, (full_equivalence_data.point_decomposition_via_midpoint _ s).1, (full_equivalence_data.point_decomposition_via_midpoint _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
theorem triple_independent (s) : sieve_parameter_conditions (V B γ) (V' B γ) (midpoint_def B γ' s) ∧ sieve_parameter_conditions (V B γ) (V' B γ) (valuation_eventually_max B γ' s) ∧
    sieve_parameter_conditions (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.Le_implies_mem ⟨γ', hγ'⟩ ⟨γ, hγ⟩).equiv_preserves_betweenness_with_vertices s
  simp only [sieve_parameter_conditions, ← (v_and_v_prime_orthogonal B hγ).step_decomposition_iff]
  rw [V_unique B hγ, V_prime_equals B hγ, eq_transformed B hγ', valuation_eventually_max, hyp, F_eq_via_subtype B hγ', H_eq_via_subtype B hγ']
  exact ⟨(isometry_preserves_ternary_relation_iff _ _).2 h.1, (isometry_preserves_ternary_relation_iff _ _).2 h.2.1, (isometry_preserves_ternary_relation_iff _ _).2 h.2.2⟩
theorem V_decomposition_for_distinct (h : s ≠ t) : V B γ = valuation_eventually_max B γ s ⊞₂ valuation_eventually_max B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have o : V B γ ⊞₂ V' B γ = 0 := v_and_v_prime_orthogonal B hγ
  have o' : V' B γ ⊞₂ V B γ = 0 := (add2_comm _ _).trans o
  have sum_type_family : midpoint_def B γ s ⊞₂ midpoint_def B γ t = 0 := distinct_independent B hγ h
  have frame_deriv_sum := (triple_independent B hγ hγ s).1
  have kt := (triple_independent B hγ hγ t).1
  rw [← (point_decomposition_via_midpoint B hγ s).1, ← (point_decomposition_via_midpoint B hγ t).1, ← (point_decomposition_via_midpoint B hγ s).2, ← (point_decomposition_via_midpoint B hγ t).2,
    translation_composition _ _ _ (sieve_parameter_conditions.norm_add_distrib o frame_deriv_sum kt), translation_composition _ _ _ (sieve_parameter_conditions.norm_add_distrib o' frame_deriv_sum.symm kt.symm), sum_type_family]
  norm_num

section Products
open Classical
include hγ'
theorem inner_product_lipschitz_homomorphism_fiber_function (s t) :
    inner_product_form (valuation_eventually_max B γ s) (valuation_eventually_max B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.f_f_invariant_under_relation hγ hγ' (one_point_map_nonzero_probabilistic_independence_bounds s), B.pairing_f_f_orthogonal hγ hγ' (pair_linear_independent_lipschitz_homomorphism_fiber_function_2 h)]
theorem inner_product_hyp (s t) :
    inner_product_form (valuation_eventually_max B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.pairing_f_h_zero_when_phi_vanishes hγ hγ' (bilinear_form_is_unit t) (one_point_map_nonzero_probabilistic_independence_bounds s) (bilinear_form_vanishes_iff_eq_public.2 h.symm),
    B.f_h_cross_invariant hγ hγ' (bilinear_form_is_unit t) (pairwise_nonzero (Ne.symm h))]
theorem inner_product_hyp_hyp (s t) :
    inner_product_form (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.h_h_invariant_under_relation hγ hγ' (bilinear_form_is_unit s),
    B.pairing_h_h_orthogonal hγ hγ' (bilinear_form_is_unit s) (bilinear_form_is_unit t) (pair_linear_independent_lipschitz_homomorphism_fiber_function_3 h)]
theorem orthogonality_all_pairs (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : inner_product_form (valuation_eventually_max B γ s) (valuation_eventually_max B γ' t) = 0 ∧
    inner_product_form (valuation_eventually_max B γ s) (hyp B γ' t) = 0 ∧ inner_product_form (hyp B γ s) (hyp B γ' t) = 0 := by
  have : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [inner_product_lipschitz_homomorphism_fiber_function B hγ hγ', inner_product_hyp B hγ hγ', inner_product_hyp_hyp B hγ hγ', this]
end Products

omit hγ in
def nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ inner_product_form y (valuation_eventually_max B γ s) ∧ 0 ≤ inner_product_form y (hyp B γ s)
variable {B} {y y' : M.F}
theorem nonneg_pairing_from_positive (h : B.is_invariant y) : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ y := fun s =>
  ⟨((h.invariant_extends_to_all_levels hγ).1 _ (one_point_map_nonzero_probabilistic_independence_bounds s)).ge, ((h.invariant_extends_to_all_levels hγ).2.1 _ (bilinear_form_is_unit s)).ge⟩
include hγ' in
theorem has_nonneg_pairing (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ' (valuation_eventually_max B γ s) := fun t =>
  ⟨(orthogonality_all_pairs B hγ hγ' h0 s t).1.ge, (orthogonality_all_pairs B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2.box (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ y) (h' : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ y') : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ (y ⊞₂ y') := fun s => by
  simp only [dist_symm_normed_cone_structure (y ⊞₂ y')]
  exact ⟨nonneg_of_nonneg_add (dist_symm_normed_cone_structure y _ ▸ (h s).1) (dist_symm_normed_cone_structure y' _ ▸ (h' s).1),
    nonneg_of_nonneg_add (dist_symm_normed_cone_structure y _ ▸ (h s).2) (dist_symm_normed_cone_structure y' _ ▸ (h' s).2)⟩
theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2.triple_independent (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ y) : sieve_parameter_conditions (V B γ) (V' B γ) y := by
  have pair := V_decomposition_for_distinct B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine additive_on_inverse_pair (v_and_v_prime_orthogonal B hγ) ?_ ?_
  · rw [pair.1]; exact nonneg_of_nonneg_add (h _).1 (h _).1
  · rw [pair.2]; exact nonneg_of_nonneg_add (h _).2 (h _).2
theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2.eval_at_s_eq_eval_at_t_plus_offset (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ y) (hst : t ≠ s) : sieve_parameter_conditions (valuation_eventually_max B γ s) (hyp B γ t) y :=
  additive_on_inverse_pair (B.H_dominates_image hγ (bilinear_form_is_unit t) (pairwise_nonzero hst)) (h s).1 (h t).2
theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2.eval_s_minus_eval_t (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ y) (hst : s ≠ t) : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (midpoint_def B γ s) (midpoint_def B γ t) y := by
  have pos : ∀ u, 0 ≤ inner_product_form y (midpoint_def B γ u) := fun u => by
    rw [midpoint_def, bregman_smul_right]
    exact mul_nonneg (NNReal.coe_nonneg _) (nonneg_of_nonneg_add (h u).1 (h u).2)
  exact ((distinct_independent B hγ hst).step_decomposition_iff y).2 (additive_on_inverse_pair (distinct_independent B hγ hst) (pos s) (pos t))

theorem indicator_invfun_surjective {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    separated_frobenius_compatible p fun v => midpoint_def B γ (Function.invFun (lattice_span_set p) v) where
  H_dominates_image s s' h := by simpa only [invFun_of_is_identity] using distinct_independent B hγ h
  lift_to_non_T_sigma s := by
    classical
    let T : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    have card : T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.indicator_is_extremal I ⟨γ, hγ⟩ (congrFun hI)).main_comparison B.mass T card s
    simp only [invFun_of_is_identity, eq_transformed B hγ]
    rw [agg_commutes_with_hom, ← three]
    congr 2
    ext v
    simp [T, lattice_span_set]
theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2.invfun_eval_range (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ y) : triple_collinearity (fun v => midpoint_def B γ (Function.invFun (lattice_span_set p) v)) y := by
  have h₀ : ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = lattice_span_set p (0 : ZMod p) := by simp [lattice_span_set]
  have h₁ : ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = lattice_span_set p (1 : ZMod p) := by simp [lattice_span_set]
  have h₂ : (OnePoint.infty : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = lattice_span_set p OnePoint.infty := by simp [lattice_span_set]
  simp only [triple_collinearity, h₀, h₁]
  rw [h₂]
  simp only [invFun_of_is_identity]
  exact ⟨h.eval_s_minus_eval_t hγ (by simp), h.eval_s_minus_eval_t hγ (by simp), h.eval_s_minus_eval_t hγ (by simp)⟩

omit hγ in
theorem confluence_add_scalar_commute {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hy : sieve_parameter_conditions n n' y) (hy' : sieve_parameter_conditions n n' y') (c : ℝ≥0) :
    y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [add2_comm _ y', add2_comm y y', sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul hn c) (hy'.B_smul_left c) (hy.B_smul_left c)]

theorem weighted_sum_decomposition_lipschitz_homomorphism_fiber_function_2 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 B γ (y v)) (s) :
    map_fiber_function p N (fun v => ω • valuation_eventually_max B γ v ⊞₂ y v) s =
      ((N.card * ω - limit_delta_constant_weight N ω) / 2) • V B γ ⊞₂ limit_delta_constant_weight N ω • valuation_eventually_max B γ (jac_times_prod N ω s) ⊞₂ map_fiber_function p N y s := by
  have o := v_and_v_prime_orthogonal B hγ
  have lqlam_eq_j := fun v => (triple_independent B hγ hγ v).1
  have span_decomposition_modular := fun v frame_derivative_formula => (hy v frame_derivative_formula).triple_independent hγ
  have split : ∀ (c : ℝ≥0) v, c • valuation_eventually_max B γ v = c • midpoint_def B γ v ⊞₂ (c / 2) • V B γ := fun c v => by
    rw [← (point_decomposition_via_midpoint B hγ v).1, smul_sup_x, ← mul_smul, mul_one_div]
  have pair_from_finset : ∀ v ∈ N, ω • valuation_eventually_max B γ v ⊞₂ y v = ω • midpoint_def B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ := fun v frame_derivative_formula => by
    rw [split, confluence_add_scalar_commute o ((lqlam_eq_j v).smul ω) (span_decomposition_modular v frame_derivative_formula)]
  have S : map_fiber_function p N (fun v => ω • midpoint_def B γ v ⊞₂ y v) s = limit_delta_constant_weight N ω • midpoint_def B γ (jac_times_prod N ω s) ⊞₂ map_fiber_function p N y s := by
    have := measure_decomposition_over_finset p (sub_unit_has_trivial_valuation B) (indicator_invfun_surjective hγ hI) N (fun v => y (Function.invFun (lattice_span_set p) v))
      (fun v frame_derivative_formula => by simpa using (hy v frame_derivative_formula).invfun_eval_range hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [invFun_of_is_identity, map_fiber_function] using this
  have weights : limit_delta_constant_weight N ω / 2 + (N.card * ω - limit_delta_constant_weight N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using limit_sum_bound N fun _ => ω), mul_div_assoc]
  rw [sum_congr_left N s pair_from_finset, sum_shift_by_scalar N s o fun v frame_derivative_formula => sieve_parameter_conditions.box o ((lqlam_eq_j v).smul ω) (span_decomposition_modular v frame_derivative_formula), S,
    ← confluence_add_scalar_commute o ((lqlam_eq_j _).smul _) (orthogonality_of_sum N s o span_decomposition_modular), split, add2_comm (_ • V B γ), translation_additivity, weights]

end entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
