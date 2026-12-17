module
public import Proofs.jacobian_normalization_convergence
import Proofs.weighted_combination_maps
import Proofs.convolution_pairing_lattice
import Proofs.eval_realizes_submodule
import Proofs.quadrant_measure_gaussian

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace valuation_model_structure_entropy_decomposition_determinant
variable (P : valuation_model_structure_entropy_decomposition_determinant) (W : ℕ → weighted_finset_structure) (𝒰 : Ultrafilter ℕ)
theorem existence_of_J_and_delta : ∃ J Δ, P.convergence_property_convolution_measure_ultrafilter_convergence W 𝒰 J Δ :=
  ⟨fun s => ultrafilter_limit_ennreal 𝒰 fun i => P.J (s.map_tuples (W i).frame_sum), fun ℓ => fun s => ultrafilter_limit_ennreal 𝒰 fun i => P.Δ ℓ (s.map_tuples (W i).frame_sum),
    fun s hs => ⟨(P.ultrafilter_limit_exists_convolution_measure_ultrafilter_convergence P.model.derivative_region 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.ultrafilter_limit_exists_convolution_measure_ultrafilter_convergence (P.model.relation_Q_J_Delta_prime_holds hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem measure_compatibility_under_W (W : weighted_finset_structure) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F (W.frame_sum x)) (P.F (W.frame_sum x')) = W.pushforward_measure (step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.weighted_sum_decomposition_entropy_decomposition_determinant, W.weighted_sum_decomposition_entropy_decomposition_determinant]
  exact P.measure_map_sum_coordinates (hI.support_mono_union Finset.subset_union_left) (hI'.support_mono_union Finset.subset_union_right)
    (c := fun c : W.s => (c : ℕ)) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) _

private theorem validity_of_transformed_pair {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (ϑ : ℝ) :
    (zeta_measure_structure.shifted_pair x x' ϑ).is_basis_x path_x.is_admissible_path_admissible_path_inner_product :=
  ⟨fun b => by cases b <;> simpa [zeta_measure_structure.shifted_pair], fun _ => ⟨true, fun _ => by simp [zeta_measure_structure.shifted_pair]⟩⟩

variable {W} in
private theorem measure_convergence_to_standard_form (hW : weighted_finset_structure.field_sieve_data W) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F ((W i).frame_sum x)) (P.F ((W i).frame_sum x'))) atTop
          (𝓝 (∫ z, f z ∂gaussian_triangular_measure p q r)) := by
  set μ := step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')
  have h2 : MemLp id 2 μ := memLp_prod_iff.2 ⟨step_function_structure_entropy_decomposition_determinant.fst_memLp_two_product_measure _ _, step_function_structure_entropy_decomposition_determinant.snd_memLp_two_product_measure _ _⟩
  have m1 : ∫ z, z.1 ∂μ = 0 := by
    rw [← (P.rep.eq_integral_step is_entropy_decomposition_determinant_3 P.model hx).1, step_function_structure_entropy_decomposition_determinant.step_mean, ← step_function_structure_entropy_decomposition_determinant.joint_measure_fst_marginal_eq _ (P.F x'),
      integral_map (by fun_prop) (by fun_prop)]
  have double_poly_map : ∫ z, z.2 ∂μ = 0 := by
    rw [← (P.rep.eq_integral_step is_entropy_decomposition_determinant_3 P.model hx').1, step_function_structure_entropy_decomposition_determinant.step_mean, ← step_function_structure_entropy_decomposition_determinant.product_measure_snd_eq_second (P.F x),
      integral_map (by fun_prop) (by fun_prop)]
  have alpha_plus_three_le_two_pow_i_two := h2.integrable one_le_two
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ :=
    hW.multivariate_clt μ h2 (Prod.ext ((fst_integral alpha_plus_three_le_two_pow_i_two).trans m1) ((snd_integral alpha_plus_three_le_two_pow_i_two).trans double_poly_map))
  refine ⟨p, q, r, ?_, fun f C hf hC => ?_⟩
  · have f1 := step_function_structure_entropy_decomposition_determinant.fst_memLp_two_product_measure (P.F x) (P.F x')
    have f2 := step_function_structure_entropy_decomposition_determinant.snd_memLp_two_product_measure (P.F x) (P.F x')
    have e : ∫ z, (z.1 - z.2) ^ 2 ∂μ = ∫ z, z.1 ^ 2 ∂μ - 2 * ∫ z, z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
      simp_rw [sub_sq, mul_assoc]
      have A : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ := f1.integrable_sq
      have B : Integrable (fun z : ℝ × ℝ => 2 * (z.1 * z.2)) μ := (f1.integrable_mul f2).const_mul 2
      rw [integral_add (f := fun z => z.1 ^ 2 - 2 * (z.1 * z.2)) (A.sub B) f2.integrable_sq,
        integral_sub (f := fun z => z.1 ^ 2) A B, integral_const_mul]
    rw [step_function_structure_entropy_decomposition_determinant.dist_squared_integral, e, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.measure_compatibility_under_W _ hx hx', linear_transform_gaussian_integral p q r hf] using lim f C hf hC

variable {P W 𝒰} {J : functional_on_states_type pair_index_type_entropy_decomposition_determinant} {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hl : P.convergence_property_convolution_measure_ultrafilter_convergence W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : weighted_finset_structure.field_sieve_data W)
include hl h𝒰 hW

private theorem convergence_property_convolution_measure_ultrafilter_convergence.shifted_pair {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (ϑ : ℝ) :
    J (zeta_measure_structure.shifted_pair x x' ϑ) = ϑ + gaussian_truncated_expectation (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.measure_convergence_to_standard_form hW hx hx'
  have sum_elim_reindex : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    have := mul_nonneg (abs_nonneg ϑ) (norm_nonneg z)
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    exact max_le (by linarith [le_abs_self z.1, neg_abs_le z.2, neg_abs_le ϑ]) (by positivity)
  have t := (hl _ (validity_of_transformed_pair hx hx' ϑ)).1
  simp only [weighted_finset_structure.map_commutes_with_weighted_combination_maps_4, P.rep.delta_equals_jacobian is_entropy_decomposition_determinant_3 P.model ((W _).map_preserves_property_weighted_combination_maps_2 hx) ((W _).map_preserves_property_weighted_combination_maps_2 hx')] at t
  rw [← max_difference_integral_formula hd]
  exact tendsto_nhds_unique t (((lim _ _ (by fun_prop) sum_elim_reindex).mono_left h𝒰).const_add ϑ)

theorem convergence_property_convolution_measure_ultrafilter_convergence.J_delta_satisfy_property : entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product J Δ := by
  have h_ideal_le_bound : ultrafilter_limit_structure_entropy_decomposition_determinant 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  refine ⟨h_ideal_le_bound.f_prime_additive P.model.f_prime_additive, h_ideal_le_bound.limit_of_primewise_limit P.model.limit_of_primewise_limit fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩,
    fun s i q hq hs hs' => h_ideal_le_bound.eq hs' hs fun n => P.model.unit (s.map_tuples (W n).frame_sum) i q hq
      ((W n).map_preserves_property_weighted_combination_maps_3 hs) ((W n).map_preserves_property_weighted_combination_maps_3 hs'),
    fun s ξ hξ hs => h_ideal_le_bound.scaling P.model s hξ hs, fun s hs => h_ideal_le_bound.J_prime_convex P.model s hs, fun I x x' ϑ hx hx' hc => ?_⟩
  rw [hl.shifted_pair h𝒰 hW hx hx', P.rep.dist_via_support is_entropy_decomposition_determinant_3 P.model hx hx' hc]
variable {M : finite_strict_complete_distance.{0} ℚ} {F : path_x pair_index_type_entropy_decomposition_determinant → M.F} (r : homogeneous_eval_membership_relation path_x.is_admissible_path_admissible_path_inner_product J M F)
include r

private theorem convergence_property_convolution_measure_ultrafilter_convergence.tendsto_eval_convergence {ι : Type} [Fintype ι] (w : SubmoduleExpression ℚ ({x : path_x pair_index_type_entropy_decomposition_determinant // x.is_admissible_path_admissible_path_inner_product} × ℝ) ι) :
    Tendsto (fun i => finite_strict_complete_distance.is_pow_of_succ (M := P.M) (w.eval (step_of_pair path_x.is_admissible_path_admissible_path_inner_product fun x => P.F ((W i).frame_sum x)))) 𝒰
      (𝓝 (finite_strict_complete_distance.is_pow_of_succ (M := M) (w.eval (step_of_pair path_x.is_admissible_path_admissible_path_inner_product F)))) :=
  r.tendsto_eval_convergence is_entropy_decomposition_determinant_3 (hl.J_delta_satisfy_property h𝒰 hW) _ path_x.is_admissible_path_admissible_path_inner_product (fun _ h => h) is_entropy_decomposition_determinant_3.zero (fun _ => P.M)
    (fun _ => P.rep.mass) (fun i x => P.F ((W i).frame_sum x)) (fun i => by rw [(W i).cylinder_map_zero_is_zero, P.rep.zero])
    (fun s hs => (hl s hs).1.congr fun i => (P.rep.deg _ ((W i).map_preserves_property_weighted_combination_maps_3 hs)).symm) w

private theorem convergence_property_convolution_measure_ultrafilter_convergence.flat_pair_map {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x') = gaussian_triangular_measure p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.measure_convergence_to_standard_form hW hx hx'
  refine ⟨p, q, s, hd, weak_convergence_Ici_implies_measure_eq (l := (𝒰 : Filter ℕ))
    (fun i => step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F ((W i).frame_sum x)) (P.F ((W i).frame_sum x'))) (fun a b => ?_)
    (fun f hf hb => (lim f 1 hf fun z => (hb z).trans (by linarith [norm_nonneg z])).mono_left h𝒰)⟩
  simp only [step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula]
  exact hl.tendsto_eval_convergence h𝒰 hW r (.inf (.gen (⟨x, hx⟩, a)) (.gen (⟨x', hx'⟩, b)))

theorem convergence_property_convolution_measure_ultrafilter_convergence.dist_low_eq_up {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, e⟩ := hl.flat_pair_map h𝒰 hW r hx hx'
  have := step_function_structure_entropy_decomposition_determinant.dist_squared_integral (F x) (F x')
  rw [e, difference_second_moment, ← hd] at this
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
theorem convergence_property_convolution_measure_ultrafilter_convergence.normal_form_exists (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) : ∃ p q r, ∀ a b,
    finite_strict_complete_distance.is_pow_of_succ (M := M) ((F x).step a ⊓ (F x').step b) = bivariate_gaussian_probability p q r a b := by
  obtain ⟨p, q, s, -, e⟩ := hl.flat_pair_map h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => (step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula (F x) (F x') a b).symm.trans (by rw [e, Ici_measure_formula])⟩
theorem convergence_property_convolution_measure_ultrafilter_convergence.prod_finite : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := exists_eval_realizes_sub hS
  obtain ⟨w', rfl, hw'⟩ := exists_eval_realizes_sub hT
  obtain ⟨v, boolean_component_weight⟩ := SubmoduleExpression.exists_eval_eq_product.{0} w w'
  have lim := hl.tendsto_eval_convergence h𝒰 hW r v
  simp only [boolean_component_weight] at lim
  refine tendsto_nhds_unique (lim.congr fun i => P.prod _ _ ((W i).image_finset_disjoint hd) _ _ (hw _ _ _ ?_) (hw' _ _ _ ?_))
    ((hl.tendsto_eval_convergence h𝒰 hW r w).mul (hl.tendsto_eval_convergence h𝒰 hW r w'))
  all_goals exact fun y a hy hyI => ⟨_, a, (W i).map_preserves_property_weighted_combination_maps_2 hy, (W i).cylinder_map_support hyI, rfl⟩

private theorem convergence_property_convolution_measure_ultrafilter_convergence.eq_norm_x {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) : norm_from_origin (F x) = norm_from_origin (P.F x) :=
  (r.eq_integral_step is_entropy_decomposition_determinant_3 (hl.J_delta_satisfy_property h𝒰 hW) hx).2.trans (P.rep.eq_integral_step is_entropy_decomposition_determinant_3 P.model hx).2.symm

private theorem convergence_property_convolution_measure_ultrafilter_convergence.op_characterization {y x x' : path_x pair_index_type_entropy_decomposition_determinant} (hy : y.is_admissible_path_admissible_path_inner_product) (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have n := fun {z : path_x pair_index_type_entropy_decomposition_determinant} (hz : z.is_admissible_path_admissible_path_inner_product) => hl.eq_norm_x h𝒰 hW r hz
  have h_inner_prod_eq : ∀ {a b : path_x pair_index_type_entropy_decomposition_determinant}, a.is_admissible_path_admissible_path_inner_product → b.is_admissible_path_admissible_path_inner_product → inner_product_form (F a) (F b) = inner_product_form (P.F a) (P.F b) := fun ha hb => by
    rw [inner_product_form, inner_product_form, n ha, n hb, hl.dist_low_eq_up h𝒰 hW r ha hb]
  have nb : norm_from_origin (F x ⊞₂ F x') ^ 2 = norm_from_origin (P.F y) ^ 2 := by
    rw [norm_sq_expansion, h, norm_sq_expansion, n hx, n hx', h_inner_prod_eq hx hx']
  have e1 : dist (P.F x ⊞₂ P.F x') (P.F x) = norm_from_origin (P.F x') := by rw [dist_comm, dist_op_right]
  have e2 : dist (P.F x ⊞₂ P.F x') (P.F x') = norm_from_origin (P.F x) := by rw [op_commutativity, dist_comm, dist_op_right]
  refine normed_smul_metric_space.op_characterization ((n hy).trans ((sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1 nb).symm).le ?_
  rw [nb, h_inner_prod_eq hy hx, h_inner_prod_eq hy hx', h, inner_product_form, inner_product_form, e1, e2]
  linarith
theorem convergence_property_convolution_measure_ultrafilter_convergence.add (I I' : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) (hx' : x'.is_valid_path I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.op_characterization h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨_, hx⟩ ⟨_, hx'⟩ (P.add I I' x x' hx hx' hd)
theorem convergence_property_convolution_measure_ultrafilter_convergence.lift (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) :
    F (x.lift ϱ I) = (ϱ • F (path_x.F (rescaled_eta I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | h_kernel_cond
  · rw [NNReal.coe_zero, hx.lift_zero_x, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, midpoint_zero_left]
  have hT : (path_x.F (rescaled_eta I)).is_admissible_path_admissible_path_inner_product := ⟨I, path_x.map_F_preserves_support le_rfl⟩
  have e := P.lift ϱ I x hx
  rw [← P.rep.F_map_scaling is_entropy_decomposition_determinant_3 P.model hT h_kernel_cond] at e
  rw [← r.F_map_scaling is_entropy_decomposition_determinant_3 (hl.J_delta_satisfy_property h𝒰 hW) hT h_kernel_cond]
  exact hl.op_characterization h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ (is_entropy_decomposition_determinant_3.scale hT (by positivity)) ⟨I, hx⟩ e
theorem convergence_property_convolution_measure_ultrafilter_convergence.lift_distance_isometry (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  rw [hl.dist_low_eq_up h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩, hl.dist_low_eq_up h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩,
    P.lift_distance_isometry ϱ I x x' hx hx']
end valuation_model_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
