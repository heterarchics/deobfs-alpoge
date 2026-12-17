module
public import Proofs.admissible_group_action
public import Proofs.realization_type_nonempty
public import Proofs.matroid_lift_structure
public import Proofs.height_limit_bound
import Proofs.lattice_measure_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem ring_like_structure_on_relation.exists_continuous_lub_selector (T : ring_like_structure_on_relation) {𝔏 : Type} [valued_complete_lattice 𝔏] (hm : top_val 𝔏 = 1) (stab_preserved_under : 𝔏 →o T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit)
    (pure : ∀ S, T.is_admissible_sub (stab_preserved_under S)) (h_rank_eq_val : ∀ S, T.rank_in_subset (stab_preserved_under S) = val S) :
    ∃ step_function_map : step_function_structure_entropy_decomposition_determinant 𝔏 → T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, Continuous step_function_map ∧ ∀ y : step_function_structure_entropy_decomposition_determinant 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.power_2 (-β) (stab_preserved_under (y.step β))) (step_function_map y).pt.1 :=
  ring_like_structure_on_relation.pure_filter_structure.exists_continuous_lub_selector ⟨hm, stab_preserved_under, pure, h_rank_eq_val⟩

structure theory_with_continuous_lub (𝔏 : Type) [valued_complete_lattice 𝔏] where
  T : ring_like_structure_on_relation
  sub_unit_trivial : top_val 𝔏 = 1
  stab_preserved_under : 𝔏 →o T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit
  pure : ∀ S, T.is_admissible_sub (stab_preserved_under S)
  h_rank_eq_val : ∀ S, T.rank_in_subset (stab_preserved_under S) = val S
  B : Set T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X
  closed_convex_cone_implies_closed_convex_nonempty : closed_convex_nonempty B
  step_function_map : step_function_structure_entropy_decomposition_determinant 𝔏 → T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X
  point_first_coord_in_unit_ball : ∀ y, step_function_map y ∈ B
  continuous_map_x : Continuous step_function_map
  range_finite_x : ∀ y : step_function_structure_entropy_decomposition_determinant 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.power_2 (-β) (stab_preserved_under (y.step β))) (step_function_map y).pt.1

namespace theory_with_continuous_lub
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)
def lub_value (n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : ℝ := v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value n.pt.1
def base_point (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X := v.step_function_map y.is_rat_of
def b (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : ℝ := eval_right_branch (fun ξ : ℝ≥0 => v.base_point (ξ • y)) n
def mk_theory_with_continuous_lub (T : ring_like_structure_on_relation) (hm : top_val 𝔏 = 1) (stab_preserved_under : 𝔏 →o T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit)
    (pure : ∀ S, T.is_admissible_sub (stab_preserved_under S)) (h_rank_eq_val : ∀ S, T.rank_in_subset (stab_preserved_under S) = val S) : theory_with_continuous_lub 𝔏 where
  T := T
  sub_unit_trivial := hm
  stab_preserved_under := stab_preserved_under
  pure := pure
  h_rank_eq_val := h_rank_eq_val
  B := Set.univ
  closed_convex_cone_implies_closed_convex_nonempty := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨filtration_data_field_galois_approximation.o, trivial⟩⟩
  step_function_map := (T.exists_continuous_lub_selector hm stab_preserved_under pure h_rank_eq_val).choose
  point_first_coord_in_unit_ball _ := trivial
  continuous_map_x := (T.exists_continuous_lub_selector hm stab_preserved_under pure h_rank_eq_val).choose_spec.1
  range_finite_x := (T.exists_continuous_lub_selector hm stab_preserved_under pure h_rank_eq_val).choose_spec.2

open ring_like_structure_on_relation.pure_filter_structure

private def pre : v.T.pure_filter_structure 𝔏 := ⟨v.sub_unit_trivial, v.stab_preserved_under, v.pure, v.h_rank_eq_val⟩

private theorem pre_satisfies_step_condition {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite) : v.pre.integral_as_lub y.step (v.step_function_map y).pt.1 :=
  v.range_finite_x y hy

private theorem continuous_agreement_on_dense {Y : Type} [MetricSpace Y] {f g : step_function_structure_entropy_decomposition_determinant 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : step_function_structure_entropy_decomposition_determinant 𝔏, (Set.range y.step).Finite → f y = g y) (y : step_function_structure_entropy_decomposition_determinant 𝔏) : f y = g y :=
  congrFun (hf.ext_on step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_3 hg h) y

theorem top_equals_T_o : v.stab_preserved_under ⊤ = v.T.o := ring_like_structure_on_relation.pure_filter_structure.top_equals_T_o v.pre
theorem bot_eq_bot : v.stab_preserved_under ⊥ = ⊥ := ring_like_structure_on_relation.pure_filter_structure.bot_eq_bot v.pre

theorem lipschitz_one : LipschitzWith 1 v.step_function_map :=
  LipschitzWith.mk_one <| isClosed_property2 (p := fun a a' => dist (v.step_function_map a) (v.step_function_map a') ≤ dist a a')
    step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_3.denseRange_val
    (isClosed_le ((v.continuous_map_x.comp continuous_fst).dist (v.continuous_map_x.comp continuous_snd)) continuous_dist)
    fun a a' => (v.pre_satisfies_step_condition a.2).limit_is_lipschitz (v.pre_satisfies_step_condition a'.2) (step_function_structure_entropy_decomposition_determinant.finite_range_step_implies a.2) (step_function_structure_entropy_decomposition_determinant.finite_range_step_implies a'.2)

private theorem nonexpansive (a b : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.step_function_map a) (v.step_function_map b) ≤ dist a b := by
  simpa using v.lipschitz_one.dist_le_mul a b

private theorem zero_maps_to_origin : v.step_function_map 0 = filtration_data_field_galois_approximation.o :=
  injectivity_of_point_map ((IsLUB.unique (v.pre_satisfies_step_condition step_function_structure_entropy_decomposition_determinant.zero_step_finite_range_orthogonal_pair_lattice_steps_3) zero_has_witness).trans point_projection_of_identity.symm)

private theorem dist_to_origin (y : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.step_function_map y) filtration_data_field_galois_approximation.o = norm_from_origin y :=
  continuous_agreement_on_dense (v.continuous_map_x.dist continuous_const)
    (continuous_id.dist continuous_const) (fun _ hy => (v.pre_satisfies_step_condition hy).distance_to_origin_equals_measure (step_function_structure_entropy_decomposition_determinant.finite_range_step_implies hy)) y

private theorem scaled_path_continuous_image_at_norm (y : step_function_structure_entropy_decomposition_determinant 𝔏) : lipschitz_path (fun ξ : ℝ≥0 => v.step_function_map (ξ • y)) (norm_from_origin y) := fun s t => by
  refine le_antisymm ((v.nonexpansive _ _).trans_eq (normed_smul_metric_space.norm_one_scalar_multiple y s t)) ?_
  have h := abs_dist_sub_le (v.step_function_map (s • y)) (v.step_function_map (t • y)) filtration_data_field_galois_approximation.o
  rwa [v.dist_to_origin, v.dist_to_origin, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.norm_smul_nnreal, ← sub_mul, abs_mul,
    abs_of_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 y), mul_comm] at h

private theorem pl_action_and_bilinear_form (ξ : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.base_point (ξ • y) = v.step_function_map (ξ • y.is_rat_of) :=
  congrArg v.step_function_map (step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps ξ y)

private theorem normalized_path_has_continuous_image (y : step_function_structure_entropy_decomposition_determinant 𝔏) : lipschitz_path (fun ξ : ℝ≥0 => v.base_point (ξ • y)) (norm_from_origin y.is_rat_of) := by
  simpa only [v.pl_action_and_bilinear_form] using v.scaled_path_continuous_image_at_norm y.is_rat_of

private theorem g_at_zero_is_origin (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.base_point ((0 : ℝ≥0) • y) = filtration_data_field_galois_approximation.o := by
  rw [v.pl_action_and_bilinear_form, normed_smul_metric_space.zero_smul', v.zero_maps_to_origin]

private theorem b_equals_f_integral_coefficient (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    v.b y n = eval_right_branch (fun ξ : ℝ≥0 => v.step_function_map (ξ • y.is_rat_of)) n :=
  congrArg (eval_right_branch · n) (funext fun ξ => v.pl_action_and_bilinear_form ξ y)

theorem f_of_f_is_identity (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.lub_value (v.step_function_map y) = y.step_mean :=
  continuous_agreement_on_dense (f := fun y => v.lub_value (v.step_function_map y)) (filtration_data_field_galois_approximation.mean_map_continuous.comp v.continuous_map_x) step_function_structure_entropy_decomposition_determinant.norm_on_step_function_is_continuous
    (fun y hy => by rw [lub_value, (v.pre_satisfies_step_condition hy).lub_value (step_function_structure_entropy_decomposition_determinant.finite_range_step_implies hy), (step_function_structure_entropy_decomposition_determinant.finite_range_step_implies hy).eq_integral_step]) y

theorem translation_conjugates_f (y : step_function_structure_entropy_decomposition_determinant 𝔏) (c : ℝ) : (v.step_function_map (y.translate_step c)).pt.1 = v.T.power_2 (-c) (v.step_function_map y).pt.1 := by
  have e : v.step_function_map (y.translate_step c) = (v.step_function_map y).shift c := by
    refine continuous_agreement_on_dense (f := fun y => v.step_function_map (y.translate_step c)) (g := fun y => (v.step_function_map y).shift c)
      (v.continuous_map_x.comp (step_function_structure_entropy_decomposition_determinant.translation_is_isometry c).continuous)
      ((Isometry.of_dist_eq fun F G => filtration_data_field_galois_approximation.dist_shift_invariant_coupling_measure_entropy_3 c F G).continuous.comp v.continuous_map_x) (fun y hy => ?_) y
    refine injectivity_of_point_map (IsLUB.unique (v.pre_satisfies_step_condition (step_function_structure_entropy_decomposition_determinant.step_range_finite_of_scaled hy c)) ?_)
    rw [filtration_data_field_galois_approximation.shift_pt_simp, shift_inverse_relation]
    exact (v.pre_satisfies_step_condition hy).power_2 (step_function_structure_entropy_decomposition_determinant.finite_range_step_implies hy) c
  rw [e, filtration_data_field_galois_approximation.shift_pt_simp, shift_inverse_relation]

theorem g_first_coord_via_T (y : step_function_structure_entropy_decomposition_determinant 𝔏) : (v.base_point y).pt.1 = v.T.power_2 y.step_mean (v.step_function_map y).pt.1 := by
  show (v.step_function_map (y.translate_step (-y.step_mean))).pt.1 = _
  rw [translation_conjugates_f, neg_neg]

theorem zero_equals_origin : v.base_point 0 = filtration_data_field_galois_approximation.o := (congrArg v.step_function_map step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps).trans v.zero_maps_to_origin

theorem g_maps_into_B (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.base_point y ∈ v.B := v.point_first_coord_in_unit_ball _

theorem rank_zero_eq_zero : v.lub_value filtration_data_field_galois_approximation.o = 0 := by rw [← v.zero_maps_to_origin, f_of_f_is_identity, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]

theorem b_as_integral_over_steps (y : step_function_structure_entropy_decomposition_determinant 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.lub_value n = 0) :
    v.b y n = ∫ β, v.T.limit_under_at_top_def (v.stab_preserved_under (y.step β)) n.pt.1 := by
  have hc : (Set.range y.is_rat_of.step).Finite := step_function_structure_entropy_decomposition_determinant.step_range_finite_of_scaled hy _
  have k_nonneg : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value n.pt.1 = 0 := h0
  rw [v.b_equals_f_integral_coefficient, integral_representation_main (P := v.pre) hc (fun ξ => v.pre_satisfies_step_condition (step_function_structure_entropy_decomposition_determinant.finite_range_preserved_under_smul hc ξ))
    (v.scaled_path_continuous_image_at_norm y.is_rat_of) (by rw [normed_smul_metric_space.zero_smul', v.zero_maps_to_origin]) n]
  simp only [step_integral_kernel, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, k_nonneg, ite_self, sub_zero]
  exact integral_sub_right_eq_self (fun β => v.T.limit_under_at_top_def (v.stab_preserved_under (y.step β)) n.pt.1) (-y.step_mean)

theorem g_lipschitz_and_bilinear_bound (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.base_point y) (v.base_point y') ≤ dist y.is_rat_of y'.is_rat_of ∧ v.lub_value (v.base_point y) = 0 ∧
    lipschitz_path (fun ξ : ℝ≥0 => v.base_point (ξ • y)) (norm_from_origin y.is_rat_of) ∧ v.base_point ((0 : ℝ≥0) • y) = filtration_data_field_galois_approximation.o ∧
    ∀ n n', v.lub_value n = 0 → v.lub_value n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.is_rat_of y'.is_rat_of * dist n n' := by
  refine ⟨v.nonexpansive _ _, (v.f_of_f_is_identity _).trans (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero v.sub_unit_trivial _), v.normalized_path_has_continuous_image y, v.g_at_zero_is_origin y,
    fun n n' _ _ => (v.normalized_path_has_continuous_image y).busemann_lipschitz_convex_geometry_busemann_3 (v.normalized_path_has_continuous_image y') (fun t => ?_) n n'⟩
  rw [v.pl_action_and_bilinear_form, v.pl_action_and_bilinear_form, mul_comm, ← normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
  exact v.nonexpansive _ _

theorem b_at_origin_is_zero (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.b y filtration_data_field_galois_approximation.o = 0 := by
  rw [b, ← v.g_at_zero_is_origin y]
  exact busemann_at_origin_zero _

theorem b_scales_linearly (ξ : ℝ≥0) (c : ℝ) (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n) : v.b ((ξ • y).translate_step c) n = ξ * v.b y n := by
  rw [v.b_equals_f_integral_coefficient, v.b_equals_f_integral_coefficient, step_function_structure_entropy_decomposition_determinant.valuation_scalar_invariant v.sub_unit_trivial, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps,
    ← lipschitz_path.lipschitz_scaling (v.scaled_path_continuous_image_at_norm y.is_rat_of) ξ n]
  simp only [mul_smul]

theorem b_satisfies_property (y : step_function_structure_entropy_decomposition_determinant 𝔏) : midpoint_convex_function (v.b y) := by
  unfold b
  exact geodesic_has_image_in_target (v.normalized_path_has_continuous_image y)

theorem bilinear_form_bounded_by_norm_times_distance (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n) : |v.b y n| ≤ norm_from_origin y.is_rat_of * dist n filtration_data_field_galois_approximation.o := by
  simpa only [← b.eq_1, b_at_origin_is_zero, sub_zero] using (v.normalized_path_has_continuous_image y).lipschitz_bound_convex_geometry_busemann n filtration_data_field_galois_approximation.o

theorem dist_projection_to_origin_eq_norm (y : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.base_point y) filtration_data_field_galois_approximation.o = norm_from_origin y.is_rat_of := v.dist_to_origin y.is_rat_of

theorem level_set_zero_is_nonempty : closed_convex_nonempty {n ∈ v.B | v.lub_value n = 0} :=
  v.closed_convex_cone_implies_closed_convex_nonempty.convex_inter (filtration_data_field_galois_approximation.level_set_zero_is_nonempty ⟨filtration_data_field_galois_approximation.o, v.rank_zero_eq_zero⟩)
    ⟨filtration_data_field_galois_approximation.o, v.zero_equals_origin ▸ v.g_maps_into_B 0, v.rank_zero_eq_zero⟩

private theorem inner_product_le_scaled_sup (u w : step_function_structure_entropy_decomposition_determinant 𝔏) : inner_product_form u w ≤ eval_right_branch (fun ξ : ℝ≥0 => v.step_function_map (ξ • u)) (v.step_function_map w) := by
  have upper_set := v.scaled_path_continuous_image_at_norm u
  have lim := (const_over_t_tendsto_zero (norm_from_origin w ^ 2)).const_sub (inner_product_form u w)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (upper_set.busemann_convergence _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have sq := pow_le_pow_left₀ dist_nonneg (v.nonexpansive w (t • u)) 2
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure w, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_symm_normed_cone_structure w u] at sq
  rw [busemann_approx, lipschitz_path.boolean_flip_distance upper_set, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith

theorem inner_product_and_distance_inequality (y z : step_function_structure_entropy_decomposition_determinant 𝔏) : inner_product_form y.is_rat_of z.is_rat_of ≤ v.b y (v.base_point z) ∧ ∀ n, v.lub_value n = 0 →
    dist n (v.base_point y) ^ 2 ≤ dist n filtration_data_field_galois_approximation.o ^ 2 + norm_from_origin y.is_rat_of ^ 2 - 2 * v.b y n :=
  ⟨v.b_equals_f_integral_coefficient y _ ▸ v.inner_product_le_scaled_sup _ _, fun n _ => by
    simpa only [one_smul, v.g_at_zero_is_origin, ← b.eq_1] using (v.normalized_path_has_continuous_image y).busemann_endpoint_inequality_convex_geometry_busemann_3 n⟩

theorem isometry_preserves_projection_and_bilinear_form (g : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X → v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (hg : Isometry g) (γ : step_function_structure_entropy_decomposition_determinant 𝔏 → step_function_structure_entropy_decomposition_determinant 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.is_rat_of = (γ y).is_rat_of)
    (h : ∀ y, (Set.range y.step).Finite → v.step_function_map (γ y) = g (v.step_function_map y)) (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n) :
    v.base_point (γ y) = g (v.base_point y) ∧ v.b (γ y) (g n) = v.b y n := by
  have hu : ∀ w, v.base_point (γ w) = g (v.base_point w) := fun w => (congrArg v.step_function_map (hc w)).symm.trans
    (continuous_agreement_on_dense (v.continuous_map_x.comp hγ) (hg.continuous.comp v.continuous_map_x) h _)
  refine ⟨hu y, ?_⟩
  simp only [b, ← hs, hu]
  exact busemann_isometry_invariant_convex_geometry_busemann_3 hg _ n
end theory_with_continuous_lub

end entropy_decomposition_determinant
