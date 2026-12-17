module

public import Proofs.admissible_group_action
public import Proofs.matroid_realization
public import Proofs.matroid_lift_construction
public import Proofs.ball_limit_convexity
import Proofs.rank_lipschitz_modularity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem ring_like_structure_on_relation.continuous_step_to_tree_map (T : ring_like_structure_on_relation) {𝔏 : Type} [valued_complete_lattice 𝔏] (hm : top_val 𝔏 = 1) (d_minus : 𝔏 →o T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit)
    (pure : ∀ S, T.is_admissible_sub (d_minus S)) (h_rank_eq_val : ∀ S, T.rank_in_subset (d_minus S) = val S) :
    ∃ step_function_map : step_function_structure_entropy_decomposition_determinant 𝔏 → T.tonorm_structure_entropy_decomposition_determinant.X, Continuous step_function_map ∧ ∀ y : step_function_structure_entropy_decomposition_determinant 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.power_sum_product_bound (-β) (d_minus (y.step β))) (step_function_map y).pt.1 :=
  ring_like_structure_on_relation.pure_filter_structure.continuous_step_to_tree_map ⟨hm, d_minus, pure, h_rank_eq_val⟩

structure surjective_valuation_structure (𝔏 : Type) [valued_complete_lattice 𝔏] where
  T : ring_like_structure_on_relation
  sub_unit_has_trivial_valuation : top_val 𝔏 = 1
  d_minus : 𝔏 →o T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit
  pure : ∀ S, T.is_admissible_sub (d_minus S)
  h_rank_eq_val : ∀ S, T.rank_in_subset (d_minus S) = val S
  B : Set T.tonorm_structure_entropy_decomposition_determinant.X
  cone_is_star_convex : closed_convex_nonempty B
  step_function_map : step_function_structure_entropy_decomposition_determinant 𝔏 → T.tonorm_structure_entropy_decomposition_determinant.X
  point_first_coord_in_unit_ball : ∀ y, step_function_map y ∈ B
  continuous_map_x : Continuous step_function_map
  range_finite_x : ∀ y : step_function_structure_entropy_decomposition_determinant 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.power_sum_product_bound (-β) (d_minus (y.step β))) (step_function_map y).pt.1

namespace surjective_valuation_structure
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : surjective_valuation_structure 𝔏)
def atom_2 (n : v.T.tonorm_structure_entropy_decomposition_determinant.X) : ℝ := v.T.tonorm_structure_entropy_decomposition_determinant.atom_2 n.pt.1
def nonunit_iff_has_zero (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.T.tonorm_structure_entropy_decomposition_determinant.X := v.step_function_map y.shift_by_neg_mean
def b (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n : v.T.tonorm_structure_entropy_decomposition_determinant.X) : ℝ := eval_right_branch (fun ξ : ℝ≥0 => v.nonunit_iff_has_zero (ξ • y)) n
def mk_theory_with_continuous_lub (T : ring_like_structure_on_relation) (hm : top_val 𝔏 = 1) (d_minus : 𝔏 →o T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit)
    (pure : ∀ S, T.is_admissible_sub (d_minus S)) (h_rank_eq_val : ∀ S, T.rank_in_subset (d_minus S) = val S) : surjective_valuation_structure 𝔏 where
  T := T
  sub_unit_has_trivial_valuation := hm
  d_minus := d_minus
  pure := pure
  h_rank_eq_val := h_rank_eq_val
  B := Set.univ
  cone_is_star_convex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨chain_of_boxes.o, trivial⟩⟩
  step_function_map := (T.continuous_step_to_tree_map hm d_minus pure h_rank_eq_val).choose
  point_first_coord_in_unit_ball _ := trivial
  continuous_map_x := (T.continuous_step_to_tree_map hm d_minus pure h_rank_eq_val).choose_spec.1
  range_finite_x := (T.continuous_step_to_tree_map hm d_minus pure h_rank_eq_val).choose_spec.2

open ring_like_structure_on_relation.pure_filter_structure
private def pre : v.T.pure_filter_structure 𝔏 := ⟨v.sub_unit_has_trivial_valuation, v.d_minus, v.pure, v.h_rank_eq_val⟩
private theorem step_finite_pre_image {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite) : v.pre.integral_as_lub y.step (v.step_function_map y).pt.1 :=
  v.range_finite_x y hy
private theorem continuous_agreement_on_dense {Y : Type} [MetricSpace Y] {f g : step_function_structure_entropy_decomposition_determinant 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : step_function_structure_entropy_decomposition_determinant 𝔏, (Set.range y.step).Finite → f y = g y) (y : step_function_structure_entropy_decomposition_determinant 𝔏) : f y = g y :=
  congrFun (hf.ext_on step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_2 hg h) y

theorem colon_top_eq_top : v.d_minus ⊤ = v.T.o := v.pre.colon_top_eq_top
theorem lattice_map_bot_is_bot : v.d_minus ⊥ = ⊥ := v.pre.lattice_map_bot_is_bot
theorem embedding_is_lipschitz_one : LipschitzWith 1 v.step_function_map := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏 | dist (v.step_function_map p.1) (v.step_function_map p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.continuous_map_x.comp continuous_fst).dist (v.continuous_map_x.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_2.prod step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_2 (y, y'))
  exact (v.step_finite_pre_image hp.1).tree_dist_le_step_dist (v.step_finite_pre_image hp.2) (step_function_structure_entropy_decomposition_determinant.finite_range_implies_step_function hp.1) (step_function_structure_entropy_decomposition_determinant.finite_range_implies_step_function hp.2)
theorem inverse_of_embedding_continuous_lub_embedding (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.atom_2 (v.step_function_map y) = y.step_mean :=
  continuous_agreement_on_dense (chain_of_boxes.continuous_coupling_measure_entropy.comp v.continuous_map_x) step_function_structure_entropy_decomposition_determinant.continuous_orthogonal_pair_lattice_steps_2 (fun _ hz =>
    ((v.step_finite_pre_image hz).atom_2 (step_function_structure_entropy_decomposition_determinant.finite_range_implies_step_function hz)).trans (step_function_structure_entropy_decomposition_determinant.finite_range_implies_step_function hz).F_image_has_zero_mean.symm) y
theorem scaling_negation (y : step_function_structure_entropy_decomposition_determinant 𝔏) (c : ℝ) : (v.step_function_map (y.is_unit_translation c)).pt.1 = v.T.power_sum_product_bound (-c) (v.step_function_map y).pt.1 := by
  have iso : Isometry (chain_of_boxes.shift c : v.T.tonorm_structure_entropy_decomposition_determinant.X → _) := Isometry.of_dist_eq (chain_of_boxes.dist_shift_invariant_coupling_measure_entropy_2 c)
  have e : v.step_function_map (y.is_unit_translation c) = (v.step_function_map y).shift c := by
    refine continuous_agreement_on_dense (v.continuous_map_x.comp (step_function_structure_entropy_decomposition_determinant.translation_is_isometry c).continuous) (iso.continuous.comp v.continuous_map_x)
      (fun z hz => injectivity_of_point_map ?_) y
    exact ((v.step_finite_pre_image (step_function_structure_entropy_decomposition_determinant.translation_preserves_finite_range hz c)).unique ((v.step_finite_pre_image hz).power_sum_product_bound (step_function_structure_entropy_decomposition_determinant.finite_range_implies_step_function hz) c)).trans
      (shift_inverse_relation c _).symm
  rw [e, chain_of_boxes.shift_pt_simp, shift_inverse_relation]
theorem via_negation (y : step_function_structure_entropy_decomposition_determinant 𝔏) : (v.nonunit_iff_has_zero y).pt.1 = v.T.power_sum_product_bound y.step_mean (v.step_function_map y).pt.1 := by
  rw [nonunit_iff_has_zero, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, scaling_negation, neg_neg]
private theorem embedding_zero_is_origin : v.step_function_map 0 = chain_of_boxes.o :=
  injectivity_of_point_map (((v.step_finite_pre_image step_function_structure_entropy_decomposition_determinant.zero_step_finite_range_orthogonal_pair_lattice_steps_2).unique step_bound_zero).trans point_projection_of_identity.symm)
theorem zero_is_origin : v.nonunit_iff_has_zero 0 = chain_of_boxes.o := by rw [nonunit_iff_has_zero, step_function_structure_entropy_decomposition_determinant.zero_eq_zero_orthogonal_pair_lattice_steps, embedding_zero_is_origin]
theorem in_ball (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.nonunit_iff_has_zero y ∈ v.B := v.point_first_coord_in_unit_ball _
theorem rank_of_zero_is_zero : v.atom_2 chain_of_boxes.o = 0 := v.T.tonorm_structure_entropy_decomposition_determinant.rank_of_zero_is_zero Unit

private theorem dist_embedding_to_origin (y : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.step_function_map y) chain_of_boxes.o = hermitian_norm y :=
  continuous_agreement_on_dense (v.continuous_map_x.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.step_finite_pre_image hz).dist_to_origin_eq_step_norm (step_function_structure_entropy_decomposition_determinant.finite_range_implies_step_function hz)) y
private theorem radial_path_property (y : step_function_structure_entropy_decomposition_determinant 𝔏) : lipschitz_path (fun ξ : ℝ≥0 => v.step_function_map (ξ • y)) (hermitian_norm y) := fun s t => by
  refine le_antisymm ((v.embedding_is_lipschitz_one.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, ray_param_by_norm y s t]
  · have := abs_dist_sub_le (v.step_function_map (s • y)) (v.step_function_map (t • y)) chain_of_boxes.o
    rwa [dist_embedding_to_origin, dist_embedding_to_origin, gauss_valuation_smul, gauss_valuation_smul, ← sub_mul, abs_mul, abs_of_nonneg (sup_det_nonneg y),
      mul_comm] at this
private theorem embed_equivariant (ξ : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.nonunit_iff_has_zero (ξ • y) = v.step_function_map (ξ • y.shift_by_neg_mean) := by rw [nonunit_iff_has_zero, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
private theorem norm_map_is_continuous (y : step_function_structure_entropy_decomposition_determinant 𝔏) : lipschitz_path (fun ξ : ℝ≥0 => v.nonunit_iff_has_zero (ξ • y)) (hermitian_norm y.shift_by_neg_mean) := by
  simp only [embed_equivariant]
  exact v.radial_path_property y.shift_by_neg_mean
private theorem norm_zero_scalar_mul (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.nonunit_iff_has_zero ((0 : ℝ≥0) • y) = chain_of_boxes.o := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, zero_is_origin]

theorem bilinear_form_integral_representation (y : step_function_structure_entropy_decomposition_determinant 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.atom_2 n = 0) :
    v.b y n = ∫ β, v.T.limit_under_at_top_def (v.d_minus (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.shift_by_neg_mean.step).Finite := step_function_structure_entropy_decomposition_determinant.translation_preserves_finite_range hy _
  rw [b, height_as_integral_general (P := v.pre) hy' (fun ξ => ?_) (v.norm_map_is_continuous y) (v.norm_zero_scalar_mul y),
    ← integral_sub_right_eq_self (fun β => v.T.limit_under_at_top_def (v.d_minus (y.step β)) n.pt.1) (-y.step_mean)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [step_integral_kernel, show v.T.tonorm_structure_entropy_decomposition_determinant.atom_2 n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [embed_equivariant]
    exact v.step_finite_pre_image (step_function_structure_entropy_decomposition_determinant.scalar_mult_preserves_finite_range hy' ξ)
theorem norm_map_lipschitz_and_bilinear_bounds (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.nonunit_iff_has_zero y) (v.nonunit_iff_has_zero y') ≤ dist y.shift_by_neg_mean y'.shift_by_neg_mean ∧ v.atom_2 (v.nonunit_iff_has_zero y) = 0 ∧
    lipschitz_path (fun ξ : ℝ≥0 => v.nonunit_iff_has_zero (ξ • y)) (hermitian_norm y.shift_by_neg_mean) ∧ v.nonunit_iff_has_zero ((0 : ℝ≥0) • y) = chain_of_boxes.o ∧
    ∀ n n', v.atom_2 n = 0 → v.atom_2 n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.shift_by_neg_mean y'.shift_by_neg_mean * dist n n' := by
  refine ⟨by simpa [nonunit_iff_has_zero] using v.embedding_is_lipschitz_one.dist_le_mul y.shift_by_neg_mean y'.shift_by_neg_mean, by rw [nonunit_iff_has_zero, inverse_of_embedding_continuous_lub_embedding, step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps v.sub_unit_has_trivial_valuation],
    v.norm_map_is_continuous y, v.norm_zero_scalar_mul y, fun n n' _ _ => ?_⟩
  refine (v.norm_map_is_continuous y).busemann_absolute_difference_bound (v.norm_map_is_continuous y') (fun t => ?_) n n'
  refine (v.embedding_is_lipschitz_one.dist_le_mul _ _).trans_eq ?_
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_one, one_mul, mul_comm]
theorem bilinear_form_at_zero (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.b y chain_of_boxes.o = 0 := by
  rw [← v.norm_zero_scalar_mul y]
  exact busemann_at_origin_is_zero fun ξ : ℝ≥0 => v.nonunit_iff_has_zero (ξ • y)
theorem b_scalar_linearity (ξ : ℝ≥0) (c : ℝ) (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n) : v.b ((ξ • y).is_unit_translation c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.nonunit_iff_has_zero (t • (ξ • y).is_unit_translation c)) = fun t : ℝ≥0 => v.nonunit_iff_has_zero ((t * ξ) • y) := funext fun t => by
    rw [v.embed_equivariant t, v.embed_equivariant (t * ξ), step_function_structure_entropy_decomposition_determinant.invariant_under_scaling_orthogonal_pair_lattice_steps v.sub_unit_has_trivial_valuation, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.norm_map_is_continuous y).scaling_property_of_path_functional ξ n
theorem b_is_additive (y : step_function_structure_entropy_decomposition_determinant 𝔏) : midpoint_convex_function (v.b y) := fun n n' t ht => by
  simp only [b]
  exact seminorm_is_bounded (v.norm_map_is_continuous y) n n' t ht
theorem busemann_b_abs_bound (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n) : |v.b y n| ≤ hermitian_norm y.shift_by_neg_mean * dist n chain_of_boxes.o := by
  have := (v.norm_map_is_continuous y).busemann_lipschitz_convex_geometry_busemann_2 n chain_of_boxes.o
  rwa [show eval_right_branch (fun ξ : ℝ≥0 => v.nonunit_iff_has_zero (ξ • y)) chain_of_boxes.o = 0 from v.bilinear_form_at_zero y, sub_zero] at this
theorem norm_map_distance_to_origin (y : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.nonunit_iff_has_zero y) chain_of_boxes.o = hermitian_norm y.shift_by_neg_mean := v.dist_embedding_to_origin y.shift_by_neg_mean
theorem level_set_is_closed : closed_convex_nonempty {n ∈ v.B | v.atom_2 n = 0} :=
  v.cone_is_star_convex.stab_inter (chain_of_boxes.level_set_is_closed ⟨chain_of_boxes.o, v.rank_of_zero_is_zero⟩) ⟨v.nonunit_iff_has_zero 0, v.in_ball 0, v.zero_is_origin ▸ v.rank_of_zero_is_zero⟩
theorem parallelogram_and_inner_product_inequality (y z : step_function_structure_entropy_decomposition_determinant 𝔏) : inner_product_def y.shift_by_neg_mean z.shift_by_neg_mean ≤ v.b y (v.nonunit_iff_has_zero z) ∧ ∀ n, v.atom_2 n = 0 →
    dist n (v.nonunit_iff_has_zero y) ^ 2 ≤ dist n chain_of_boxes.o ^ 2 + hermitian_norm y.shift_by_neg_mean ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← seminorm_scalar_mul]
    refine le_of_tendsto_of_tendsto' ((ray_param_by_norm y.shift_by_neg_mean).busemann_convergence z.shift_by_neg_mean) ((v.norm_map_is_continuous y).busemann_convergence (v.nonunit_iff_has_zero z))
      fun t => ?_
    have short : dist (v.nonunit_iff_has_zero z) (v.nonunit_iff_has_zero (t • y)) ≤ dist z.shift_by_neg_mean (t • y.shift_by_neg_mean) := step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps t y ▸ (v.norm_map_lipschitz_and_bilinear_bounds z (t • y)).1
    rw [bregman_divergence_proxy, bregman_divergence_proxy, (ray_param_by_norm y.shift_by_neg_mean).ghost_pair_boolean_flip_distance, (v.norm_map_is_continuous y).ghost_pair_boolean_flip_distance]
    gcongr
  · intro n _
    have := (v.norm_map_is_continuous y).busemann_endpoint_inequality_convex_geometry_busemann_2 n
    rwa [one_smul, norm_zero_scalar_mul] at this
theorem isometry_equivariance_of_bilinear_form (g : v.T.tonorm_structure_entropy_decomposition_determinant.X → v.T.tonorm_structure_entropy_decomposition_determinant.X) (hg : Isometry g) (γ : step_function_structure_entropy_decomposition_determinant 𝔏 → step_function_structure_entropy_decomposition_determinant 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.shift_by_neg_mean = (γ y).shift_by_neg_mean)
    (h : ∀ y, (Set.range y.step).Finite → v.step_function_map (γ y) = g (v.step_function_map y)) (y : step_function_structure_entropy_decomposition_determinant 𝔏) (n) :
    v.nonunit_iff_has_zero (γ y) = g (v.nonunit_iff_has_zero y) ∧ v.b (γ y) (g n) = v.b y n := by
  have product_measure_restriction_identity : ∀ z, v.nonunit_iff_has_zero (γ z) = g (v.nonunit_iff_has_zero z) := fun z => by
    rw [nonunit_iff_has_zero, ← hc]
    exact continuous_agreement_on_dense (v.continuous_map_x.comp hγ) (hg.continuous.comp v.continuous_map_x) h z.shift_by_neg_mean
  refine ⟨product_measure_restriction_identity y, ?_⟩
  simp only [b, ← hs, product_measure_restriction_identity]
  exact busemann_isometry_invariant_convex_geometry_busemann_2 hg _ n
end surjective_valuation_structure

end entropy_decomposition_determinant
