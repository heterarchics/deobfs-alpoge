module

public import Proofs.jacobian_normalization_convergence
import Proofs.weighted_combination_maps
import Proofs.convolution_bilinear_form
import Proofs.polynomial_eval_construction
import Proofs.gaussian_measure_approximation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

private theorem dist_butterfly_double {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, dist_comm, mid, geodesic_dist_from_start x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace valuation_model_structure_entropy_decomposition_determinant
variable (P : valuation_model_structure_entropy_decomposition_determinant) (W : ℕ → weighted_finset_structure) (𝒰 : Ultrafilter ℕ)
theorem exists_J_delta_satisfying_property : ∃ J Δ, P.convergence_property_convolution_measure_ultrafilter_convergence W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => ultrafilter_limit_ennreal 𝒰 fun i => P.Δ ℓ (s.map_tuples (W i).frame_sum), fun s hs =>
    ⟨(P.limit_exists_for_bounded_f P.model.derivative_region 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.limit_exists_for_bounded_f (P.model.prime_power_valuation_bound hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem measure_compatibility_with_embedding (W : weighted_finset_structure) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F (W.frame_sum x)) (P.F (W.frame_sum x')) = W.C_measure_equals (step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.weight_decomposition_entropy_decomposition_determinant, W.weight_decomposition_entropy_decomposition_determinant, weighted_finset_structure.C_measure_equals]
  exact P.map_sum_coordinates (I := I ∪ I') (hI.support_monotone_admissible_path_inner_product Finset.subset_union_left) (hI'.support_monotone_admissible_path_inner_product Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem exists_solution_with_leading_bound (hW : weighted_finset_structure.approximation_conditions_one_point_action_gl_transform W) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F ((W i).frame_sum x)) (P.F ((W i).frame_sum x'))) atTop
          (𝓝 (∫ z, f z ∂gaussian_triangular_measure p q r)) := by
  have h2 : MemLp id 2 (step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨step_function_structure_entropy_decomposition_determinant.fst_memLp2_coupling _ _, step_function_structure_entropy_decomposition_determinant.snd_memLp2_coupling _ _⟩
  have h0 : ∫ z, z ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 P.model hx).1]
    nth_rw 2 [(P.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 P.model hx).1]
    rw [← (P.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 P.model hx').1, step_function_structure_entropy_decomposition_determinant.x_mean_via_measure _ (P.F x'), step_function_structure_entropy_decomposition_determinant.y_mean_via_measure (P.F x),
      ← integral_pair (step_function_structure_entropy_decomposition_determinant.pair_fst_integrable _ _) (step_function_structure_entropy_decomposition_determinant.pair_snd_integrable _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.weierstrass_approximation_theorem _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (step_function_structure_entropy_decomposition_determinant.fst_memLp2_coupling (P.F x) (P.F x')).integrable_sq
    have sq₂ := (step_function_structure_entropy_decomposition_determinant.snd_memLp2_coupling (P.F x) (P.F x')).integrable_sq
    have weighted_sum_over_extensions := (step_function_structure_entropy_decomposition_determinant.product_coord_integrable (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub weighted_sum_over_extensions
    rw [step_function_structure_entropy_decomposition_determinant.rep_distance_squared]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ weighted_sum_over_extensions, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.measure_compatibility_with_embedding _ hx hx', gaussian_triangular_integral_change_of_vars p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : functional_on_states_type pair_index_type_entropy_decomposition_determinant} {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hl : P.convergence_property_convolution_measure_ultrafilter_convergence W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : weighted_finset_structure.approximation_conditions_one_point_action_gl_transform W)
include hl h𝒰 hW

private theorem convergence_property_convolution_measure_ultrafilter_convergence.shifted_pair {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (ϑ : ℝ) :
    J (zeta_function_structure.shifted_pair x x' ϑ) = ϑ + gaussian_truncated_expectation (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.exists_solution_with_leading_bound hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have defect_at_b := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [call_option_integral_formula hd] at defect_at_b
  have valid : (zeta_function_structure.shifted_pair x x' ϑ).is_basis_x path_x.is_admissible_path_admissible_path_inner_product :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) defect_at_b
  rw [(W i).map_commutes_with_pair_op]
  exact P.rep.J_integral_formula is_closed_entropy_decomposition_determinant_3 P.model ((W i).property_preserved_under_map_weighted_combination_maps hx) ((W i).property_preserved_under_map_weighted_combination_maps hx') ϑ

theorem convergence_property_convolution_measure_ultrafilter_convergence.J_delta_satisfy : entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product J Δ :=
  have lim : ultrafilter_limit_structure_entropy_decomposition_determinant 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { f_is_additive := lim.f_is_additive P.model.f_is_additive
    limit_of_primewise_limit := lim.limit_of_primewise_limit P.model.limit_of_primewise_limit fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).support_preserved_under_map hs) ((W i).support_preserved_under_map hs')
    scale := fun s _ hξ hs => lim.loc_scale P.model s hξ hs
    convex := fun s hs => lim.limit_convex_on P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.distance_equals_finite_sum is_closed_entropy_decomposition_determinant_3 P.model hx hx' hc]
      exact hl.shifted_pair h𝒰 hW hx hx' ϑ }
variable {M : finite_strict_complete_distance.{0} ℚ} {F : path_x pair_index_type_entropy_decomposition_determinant → M.F} (r : homogeneous_eval_membership_relation path_x.is_admissible_path_admissible_path_inner_product J M F)
include r

private theorem convergence_property_convolution_measure_ultrafilter_convergence.polynomial_eval_tendsto {ι : Type} [Fintype ι] (w : SubmoduleExpression ℚ ({x : path_x pair_index_type_entropy_decomposition_determinant // x.is_admissible_path_admissible_path_inner_product} × ℝ) ι) :
    Tendsto (fun i => finite_strict_complete_distance.log_cubed_bound (M := P.M) (w.eval (step_of_pair path_x.is_admissible_path_admissible_path_inner_product fun x => P.F ((W i).frame_sum x)))) 𝒰
      (𝓝 (finite_strict_complete_distance.log_cubed_bound (M := M) (w.eval (step_of_pair path_x.is_admissible_path_admissible_path_inner_product F)))) := by
  refine r.polynomial_eval_tendsto is_closed_entropy_decomposition_determinant_3 (hl.J_delta_satisfy h𝒰 hW) _ path_x.is_admissible_path_admissible_path_inner_product (fun _ h => h) is_closed_entropy_decomposition_determinant_3.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).weighted_identity_is_identity, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).support_preserved_under_map hs), integral_equiv_reindex, integral_equiv_reindex]
  rfl

private theorem convergence_property_convolution_measure_ultrafilter_convergence.flat_pair_map_eq {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x') = gaussian_triangular_measure p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.exists_solution_with_leading_bound hW hx hx'
  refine ⟨p, q, s, hd, measure_uniqueness_by_quadrant_and_integral (l := 𝒰)
    (fun i => step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F ((W i).frame_sum x)) (P.F ((W i).frame_sum x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula]
    have word := hl.polynomial_eval_tendsto h𝒰 hW r ((SubmoduleExpression.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [SubmoduleExpression.eval, step_of_pair] at word
    exact word
  · have bound_sq : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf bound_sq).mono_left h𝒰

theorem convergence_property_convolution_measure_ultrafilter_convergence.lift_dist_eq_dist {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.flat_pair_map_eq h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, step_function_structure_entropy_decomposition_determinant.rep_distance_squared, law, variance_of_difference]
theorem convergence_property_convolution_measure_ultrafilter_convergence.normal_form (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) : ∃ p q r, ∀ a b,
    finite_strict_complete_distance.log_cubed_bound (M := M) ((F x).step a ⊓ (F x').step b) = bivariate_gaussian_probability p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.flat_pair_map_eq h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← quadrant_measure_formula, ← law, step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula]; rfl⟩
theorem convergence_property_convolution_measure_ultrafilter_convergence.finset_prod_x : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_polynomial_realizing_submodule hS
  obtain ⟨w', rfl, h_valid_index⟩ := exists_polynomial_realizing_submodule hT
  obtain ⟨v, boolean_component_weight⟩ := w.exists_submodule_span_smul w'
  have step : ∀ i {A : Finset pair_index_type_entropy_decomposition_determinant} (x : path_x pair_index_type_entropy_decomposition_determinant) (a : ℝ), x.is_admissible_path_admissible_path_inner_product → x.is_valid_path A →
      (P.F ((W i).frame_sum x)).step a ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product P.F ((W i).identity_basis A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).property_preserved_under_map_weighted_combination_maps hx, (W i).frame_sum_support hA, rfl⟩
  have lim := hl.polynomial_eval_tendsto h𝒰 hW r v
  rw [boolean_component_weight M.tomatroid_structure_entropy_decomposition_determinant_2] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.polynomial_eval_tendsto h𝒰 hW r w).mul (hl.polynomial_eval_tendsto h𝒰 hW r w'))
  rw [boolean_component_weight P.M.tomatroid_structure_entropy_decomposition_determinant_2]
  exact P.prod _ _ ((W i).image_disjoint hd) _ _ (on _ _ _ (step i)) (h_valid_index _ _ _ (step i))

private theorem convergence_property_convolution_measure_ultrafilter_convergence.midpoint_eq_of_diam_bound {y x x' : path_x pair_index_type_entropy_decomposition_determinant} (hy : y.is_admissible_path_admissible_path_inner_product) (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_admissible_path_admissible_path_inner_product → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 (hl.J_delta_satisfy h𝒰 hW) hz two_ne_zero,
        ← P.rep.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 P.model hz two_ne_zero]
      exact hl.lift_dist_eq_dist h𝒰 hW r hy (is_closed_entropy_decomposition_determinant_3.scale hz (by norm_num))
  refine midpoint_characterization_entropy_decomposition_determinant_2 ?_ ?_
  · rw [double hx, h, dist_butterfly_double, hl.lift_dist_eq_dist h𝒰 hW r hx hx']
  · rw [double hx', h, add2_comm, dist_butterfly_double, hl.lift_dist_eq_dist h𝒰 hW r hx hx', dist_comm]

theorem convergence_property_convolution_measure_ultrafilter_convergence.add (I I' : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) (hx' : x'.is_valid_path I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.midpoint_eq_of_diam_bound h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem convergence_property_convolution_measure_ultrafilter_convergence.lift (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) :
    F (x.lift ϱ I) = (ϱ • F (path_x.F (setoid_ker_on_subset I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.lift_zero_eq_self, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, midpoint_zero_left]
  have top : (path_x.F (setoid_ker_on_subset I)).is_admissible_path_admissible_path_inner_product := ⟨I, path_x.F_preserves_support le_rfl⟩
  rw [← r.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 (hl.J_delta_satisfy h𝒰 hW) top ne]
  refine hl.midpoint_eq_of_diam_bound h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (is_closed_entropy_decomposition_determinant_3.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 P.model top ne, P.lift ϱ I x hx]
theorem convergence_property_convolution_measure_ultrafilter_convergence.lift_distance_preserved (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.lift_dist_eq_dist h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.lift_distance_preserved ϱ I x x' hx hx').trans (hl.lift_dist_eq_dist h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end valuation_model_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
