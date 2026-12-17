module

public import Proofs.valuation_model_lift
import Proofs.lift_chain_cauchy_limit

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace mass_distribution_structure_entropy_decomposition_determinant_3
variable (m : mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant)
theorem exists_jordan_and_delta : ∃ (J : functional_on_states_type pair_index_type_entropy_decomposition_determinant) (Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant), m.tendsto_lift_limit J ∧ entropy_axioms_full path_x.exact_normal_structure J Δ :=
  ⟨_, _, fun _ _ => (lift_chain_limit.cauchy_sequence_at_top m).tendsto, lift_chain_limit.ultrafilter_limit_compatibility m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def defect_at_b (f : functional_on_states_type pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (ϑ : ℝ) : ℝ :=
  (f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) - ϑ) + (f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x' x ϑ) - ϑ)

private theorem pythagorean_distance_disjoint_F {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x y x' y' : path_x pair_index_type_entropy_decomposition_determinant} (embed_real_to_complex_complex_exponential_fundamentals : x.chain_of_boxes) (cayley_transform_cayley_transform_exponential : y.chain_of_boxes)
    (h_chain_boxes : x'.chain_of_boxes) (y_chain_of_boxes : y'.chain_of_boxes) (hx : x.is_valid_path I) (hy : y.is_valid_path I) (hx' : x'.is_valid_path I') (hy' : y'.is_valid_path I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : path_x pair_index_type_entropy_decomposition_determinant} (hz : z.chain_of_boxes) => (m.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_2 m.J_delta_satisfy hz).1
  rw [m.add I I' x x' embed_real_to_complex_complex_exponential_fundamentals h_chain_boxes hx hx' hd, m.add I I' y y' cayley_transform_cayley_transform_exponential y_chain_of_boxes hy hy' hd]
  exact finite_strict_complete_distance.Indep.indep_distance_pythagorean (m.prod.indep_pair_indep hd) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) m.mass
    (fun a => .gen ⟨x, a, embed_real_to_complex_complex_exponential_fundamentals, hx, rfl⟩) (fun a => .gen ⟨x', a, h_chain_boxes, hx', rfl⟩) (fun a => .gen ⟨y, a, cayley_transform_cayley_transform_exponential, hy, rfl⟩)
    (fun a => .gen ⟨y', a, y_chain_of_boxes, hy', rfl⟩) ((mean embed_real_to_complex_complex_exponential_fundamentals).trans (mean cayley_transform_cayley_transform_exponential).symm)

private theorem lift_monotonicity_feasible_set_lift_approximation {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} {j_lower_bound ϱ : ℝ}
    (h : lift_chain_limit.lift_chain_structure j_lower_bound I fun b : Bool => if b then x' else x) (h_kernel_cond : j_lower_bound ≤ ϱ) (ϑ : ℝ) :
    integrated_step_function m.F (zeta_function_structure.computable_pair_computable_function_closure_5_2 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integrated_step_function m.F (zeta_function_structure.computable_pair_computable_function_closure_5_2 (x.lift j_lower_bound I) (x'.lift j_lower_bound I) ϑ) - ϑ) := by
  have low := m.J_delta_satisfy.f_is_additive.sum_beta_le_f _ (fun _ => true)
    (lift_chain_limit.intermediate_point_in_set (h.chain ϱ h_kernel_cond false) (h.chain ϱ h_kernel_cond true) ϑ) fun _ _ => rfl
  have h_degree_bound_33 := lift_chain_limit.antitone_on_lift m (s := zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici h_kernel_cond h_kernel_cond
  simp only [lift_chain_limit.up_commutes_with_lift_chain_limit_3] at h_degree_bound_33
  exact ⟨sub_nonneg.2 (by simpa [zeta_function_structure.computable_pair_computable_function_closure_5_2] using low), sub_le_sub_right h_degree_bound_33 ϑ⟩

variable {m} {J : functional_on_states_type pair_index_type_entropy_decomposition_determinant} {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : m.tendsto_lift_limit J) (h : entropy_axioms_full path_x.exact_normal_structure J Δ)
  {M : finite_strict_complete_distance.{0} ℚ} {F : path_x pair_index_type_entropy_decomposition_determinant → M.F} (r : homogeneous_eval_membership_relation path_x.exact_normal_structure J M F)

include left_kernel_of_one_minus_eps in
private theorem tendsto_lift_limit.lift_tendsto_j {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) (hx' : x'.is_valid_path I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => integrated_step_function m.F (zeta_function_structure.computable_pair_computable_function_closure_5_2 (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ))) := by
  simpa only [lift_chain_limit.up_commutes_with_lift_chain_limit_3] using left_kernel_of_one_minus_eps _ I (lift_chain_limit.intermediate_point_in_set ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (lift_chain_limit.supported_on_common_index_shift hx hx' ϑ)

include left_kernel_of_one_minus_eps h r
theorem tendsto_lift_limit.distance_tendsto {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨j_lower_bound, start⟩ := lift_chain_limit.exists_lift_threshold (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : lift_chain_limit.lift_chain_structure j_lower_bound I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ h_kernel_cond => by
      rintro (_ | _)
      exacts [start.chain ϱ h_kernel_cond true, start.chain ϱ h_kernel_cond false]⟩
  have formula := fun ϱ h_kernel_cond =>
    m.rep.dist_sq_formula_geodesic_square_embedding is_closed_entropy_decomposition_determinant_2 m.J_delta_satisfy (start.chain ϱ h_kernel_cond false) (start.chain ϱ h_kernel_cond true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, defect_at_b (integrated_step_function m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, defect_at_b J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (defect_at_b (integrated_step_function m.F) (x.lift j_lower_bound I) (x'.lift j_lower_bound I))
      ((eventually_ge_atTop j_lower_bound).mono fun ϱ h_kernel_cond => (formula ϱ h_kernel_cond).1.aestronglyMeasurable)
      ((eventually_ge_atTop j_lower_bound).mono fun ϱ h_kernel_cond => .of_forall fun ϑ => ?_) (formula j_lower_bound le_rfl).1
      (.of_forall fun ϑ => ((left_kernel_of_one_minus_eps.lift_tendsto_j hx hx' ϑ).sub_const ϑ).add ((left_kernel_of_one_minus_eps.lift_tendsto_j hx' hx ϑ).sub_const ϑ))
    have left := m.lift_monotonicity_feasible_set_lift_approximation start h_kernel_cond ϑ
    have right := m.lift_monotonicity_feasible_set_lift_approximation start' h_kernel_cond ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, defect_at_b J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.dist_sq_formula_geodesic_square_embedding is_closed_entropy_decomposition_determinant_3 h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop j_lower_bound).mono fun ϱ h_kernel_cond => ?_)
  exact (congrArg _ (formula ϱ h_kernel_cond).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem tendsto_lift_limit.lift_distance_preserved (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := left_kernel_of_one_minus_eps.distance_tendsto h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.lift_add_height, hx'.lift_add_height] at lim
  exact tendsto_nhds_unique lim ((left_kernel_of_one_minus_eps.distance_tendsto h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem tendsto_lift_limit.pythagorean_distance_disjoint_F {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x y x' y' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) (hy : y.is_valid_path I)
    (hx' : x'.is_valid_path I') (hy' : y'.is_valid_path I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((left_kernel_of_one_minus_eps.distance_tendsto h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((left_kernel_of_one_minus_eps.distance_tendsto h r hx hy).pow 2).add ((left_kernel_of_one_minus_eps.distance_tendsto h r hx' hy').pow 2))
  filter_upwards [hx.lift_eventually_satisfies, hy.lift_eventually_satisfies, hx'.lift_eventually_satisfies,
    hy'.lift_eventually_satisfies, eventually_ge_atTop 0] with ϱ embed_real_to_complex_complex_exponential_fundamentals cayley_transform_cayley_transform_exponential h_chain_boxes y_chain_of_boxes h_kernel_cond
  rw [path_x.lift_add_disjoint_admissible_path_inner_product_2 hx hx' hd h_kernel_cond, path_x.lift_add_disjoint_admissible_path_inner_product_2 hy hy' hd h_kernel_cond]
  exact m.pythagorean_distance_disjoint_F embed_real_to_complex_complex_exponential_fundamentals cayley_transform_cayley_transform_exponential h_chain_boxes y_chain_of_boxes (hx.lift h_kernel_cond) (hy.lift h_kernel_cond) (hx'.lift h_kernel_cond) (hy'.lift h_kernel_cond) hd

private theorem tendsto_lift_limit.distance_to_scaled_F {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) (hx' : x'.is_valid_path I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := left_kernel_of_one_minus_eps.pythagorean_distance_disjoint_F h r hx (hx.loc_scale (ξ := (2 : ℝ≥0)) (by norm_num)) hx' path_x.is_mono hd
  have reduced_matrix_construction := left_kernel_of_one_minus_eps.pythagorean_distance_disjoint_F h r hx path_x.is_mono path_x.is_mono hx' hd
  have upper_set : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using normed_smul_metric_space.dist_smul_eq 1 2 (F x)
  rw [path_x.add_zero_right, r.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 h ⟨I, hx⟩ two_ne_zero, upper_set, r.zero] at double
  rw [path_x.add_zero_right, path_x.add_comm', path_x.add_zero_right, r.zero, dist_comm 0] at reduced_matrix_construction
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans reduced_matrix_construction.symm)

theorem tendsto_lift_limit.add (I I' : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) (hx' : x'.is_valid_path I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  midpoint_characterization_entropy_decomposition_determinant_2 (left_kernel_of_one_minus_eps.distance_to_scaled_F h r hx hx' hd)
    (by rw [path_x.add_comm', left_kernel_of_one_minus_eps.distance_to_scaled_F h r hx' hx hd.symm, dist_comm])

omit left_kernel_of_one_minus_eps in
private theorem equals_feasible_set_lift_approximation {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hc : path_x.comparable_admissible_path_inner_product I x x') :
    inner_product_form (F x) (F x') = path_x.step_repr_inner_product_formula I x x' := by
  rw [inner_product_form, (r.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 h ⟨I, hc.1⟩).2, (r.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 h ⟨I, hc.2.1⟩).2,
    r.distance_equals_finite_sum is_closed_entropy_decomposition_determinant_3 h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, path_x.inner_polarization_admissible_path_inner_product hc.1 hc.2.1, hc.1.norm_sq_eq_inner_admissible_path_inner_product, hc.2.1.norm_sq_eq_inner_admissible_path_inner_product]
  ring

theorem tendsto_lift_limit.lift (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) :
    F (x.lift ϱ I) = (ϱ • F (path_x.F (setoid_ker_on_subset I))) ⊞₂ F x := by
  have top : (path_x.F (setoid_ker_on_subset I)).is_valid_path I := path_x.F_preserves_support le_rfl
  have up : (x.lift ϱ I).is_valid_path I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_valid_path I → norm_from_origin (F z) ^ 2 = path_x.step_repr_inner_product_formula I z z := fun hz => by
    rw [(r.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 h ⟨I, hz⟩).2, hz.norm_sq_eq_inner_admissible_path_inner_product]
  have up_top := equals_feasible_set_lift_approximation h r (hx.lift_self_relation_and_properties ϱ.coe_nonneg le_rfl).2.1
  have lift_approximation := equals_feasible_set_lift_approximation h r (hx.lift_self_relation_and_properties ϱ.coe_nonneg le_rfl).1
  have h_feasible_lift := equals_feasible_set_lift_approximation h r (hx.lift_self_relation_and_properties le_rfl le_rfl).2.1
  rw [hx.lift_zero_eq_self] at lift_approximation h_feasible_lift
  have expand := fun {z : path_x pair_index_type_entropy_decomposition_determinant} (hz : z.is_valid_path I) => path_x.inner_lift_linearity hx hz ϱ.coe_nonneg
  have self : norm_from_origin (F (x.lift ϱ I)) ^ 2 =
      inner_product_form (F (x.lift ϱ I)) (ϱ • F (path_x.F (setoid_ker_on_subset I))) + inner_product_form (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, bregman_smul_right, up_top, lift_approximation, path_x.inner_symmetric I _ (x.lift ϱ I),
      path_x.inner_symmetric I x]
  have box : norm_from_origin (ϱ • F (path_x.F (setoid_ker_on_subset I)) ⊞₂ F x) ^ 2 = norm_from_origin (F (x.lift ϱ I)) ^ 2 := by
    rw [self, norm_add_sq_x, norm_smul_normed_cone_structure, mul_pow, sq top, sq hx, bregman_smul_left, bregman_smul_right, dist_symm_normed_cone_structure _ (F x), h_feasible_lift, up_top,
      lift_approximation, expand top, expand hx, path_x.inner_symmetric I x (path_x.F _)]
    ring
  exact midpoint_eq_of_diam_bound ((sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 box).ge (box.trans self).le
end mass_distribution_structure_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
