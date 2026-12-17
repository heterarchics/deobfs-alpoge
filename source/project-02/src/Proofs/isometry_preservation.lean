module

public import Proofs.filtration_rho_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

structure isometry_2 {X Y : Type*} [normed_lattice_class X] [MetricSpace Y] [normed_smul_metric_space Y] (ι : X → Y) : Prop where
  inner_product_form : ∀ x z, normed_smul_metric_space.inner_product_form (ι x) (ι z) = inner_product_form x z

namespace isometry_2
variable {X Y : Type*} [normed_lattice_class X] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {ι : X → Y} (h : isometry_2 ι)
include h

omit [katet_metric_space Y] in
theorem rep_norm_squared (x : X) : normed_smul_metric_space.norm_from_origin (ι x) ^ 2 = normed_lattice_class.inner_product_form x x := by rw [← dist_self_eq_norm_sq, h.inner_product_form]

omit [katet_metric_space Y] in
theorem norm_from_origin (x : X) : normed_smul_metric_space.norm_from_origin (ι x) = norm_from_origin x := by
  rw [← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) dist_nonneg, h.rep_norm_squared, normed_lattice_class.rep_norm_squared]

omit [katet_metric_space Y] in
theorem dist_preserved (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_formula_geodesic_square_embedding, h.rep_norm_squared, h.rep_norm_squared, h.inner_product_form, normed_lattice_class.rep_distance_squared]

omit [katet_metric_space Y] in
theorem zero_2 : ι 0 = 0 := norm_eq_zero_iff_normed_cone_structure.1 (by rw [h.norm_from_origin, measure_minkowski_constructions.norm_from_origin, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, mul_pow, bregman_smul_right, h.rep_norm_squared,
    h.rep_norm_squared, h.inner_product_form, normed_lattice_class.inner_smul_right_inner_product_identities_2_2, normed_lattice_class.smul_distance_invariant]
  ring

theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have e : normed_smul_metric_space.norm_from_origin (ι x ⊞₂ ι z) ^ 2 = normed_lattice_class.inner_product_form (x ⊞ z) (x ⊞ z) := by
    rw [norm_add_sq_x, h.rep_norm_squared, h.rep_norm_squared, h.inner_product_form, normed_lattice_class.box_inner_product]
  refine midpoint_eq_of_diam_bound ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 (by rw [e, h.rep_norm_squared])) ?_
  rw [e, h.inner_product_form, h.inner_product_form, normed_lattice_class.box_inner_product, normed_lattice_class.dist_symm_normed_cone_structure (x ⊞ z), normed_lattice_class.dist_symm_normed_cone_structure (x ⊞ z)]
  linarith [normed_lattice_class.subadditivity x x z, normed_lattice_class.subadditivity z x z, normed_lattice_class.dist_symm_normed_cone_structure x z]
end isometry_2

namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {u : ℕ → ℕ} (P : S.d.ultrafilter_limit_structure_height_and_prime_bounds R.U u S.lam)

theorem cls_distance_preserved {x z : S.weighted_l1_ball} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.homogeneous_eval_membership_relation y x) (h' : S.homogeneous_eval_membership_relation y' z)
    (sl : S.A.cubic_dominated S.lam c y) (sl' : S.A.cubic_dominated S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.scaled_dist_limit_convergence (max c c') y y' 1 (monotonicity_and_action_preservation.filtration_monotone_in_degree sl (le_max_left _ _))
    (monotonicity_and_action_preservation.filtration_monotone_in_degree sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.distance_tendsto h')

theorem exists_isometry_to_cls : ∃ ι : S.X → step_function_structure_entropy_decomposition_determinant P.𝔏, isometry_2 ι ∧ (∀ x, (ι x).shift_by_neg_mean = ι x) ∧
    ∀ (x : S.X) c y, S.homogeneous_eval_membership_relation y x.1 → S.A.cubic_dominated S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.bounded_function_subalgebra a), ∃ y c, S.homogeneous_eval_membership_relation y x.1.1 ∧ S.A.cubic_dominated S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := pair_filtration_witness x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have realized_L_lipschitz : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (cls_distance_preserved P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.union_of_sets_is_dense.lipschitzWith_extend realized_L_lipschitz).continuous
  have val : ∀ (x : S.X) c y, S.homogeneous_eval_membership_relation y x.1 → S.A.cubic_dominated S.lam c y →
      S.union_of_sets_is_dense.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := filtration_witness_implies_membership h sl'
    rw [S.union_of_sets_is_dense.extend_eq realized_L_lipschitz.continuous ⟨x, mem⟩, ← dist_eq_zero, cls_distance_preserved P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine continuous_pair_functions_agree_via_filtration (f := fun p => normed_smul_metric_space.inner_product_form (S.union_of_sets_is_dense.extend _ p.1) (S.union_of_sets_is_dense.extend _ p.2))
      (g := fun p => inner_product_form p.1 p.2) (inner_continuous_normed_cone_structure_2.comp (cont.prodMap cont)) normed_lattice_class.inner_continuous_normed_cone_structure_2
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.inner_product_limit_convergence c y y' sl sl') (h.inner_product_tendsto h')
  · have mean : Continuous (step_function_structure_entropy_decomposition_determinant.step_mean : step_function_structure_entropy_decomposition_determinant P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, step_function_structure_entropy_decomposition_determinant.dist_sq_projection_decomposition P.v.sub_unit_has_trivial_valuation a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.union_of_sets_is_dense.extend (fun x => P.cls (r x)) x).step_mean = 0 := by
      refine continuous_functions_agree_via_filtration (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.limit_convergence_lattice_data_construction c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, zero, neg_zero, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
