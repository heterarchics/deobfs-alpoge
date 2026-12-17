module
public import Proofs.valuation_model_lift
import Proofs.energy_critical_point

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
theorem exists_filter_and_sequence : ∃ (J : functional_on_states_type pair_index_type_entropy_decomposition_determinant) (Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant), m.tendsto_lift_limit J ∧ entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product J Δ := by
  refine ⟨_, _, ?_, lift_chain_limit.energy_delta_liminf_limsup_relation m (Ultrafilter.of_le (atTop : Filter ℝ))⟩
  exact fun _ _ hs on => (lift_chain_limit.energy_liminf_limsup_exist m).tendsto hs on

private theorem metric_space_binary_op_identity {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {w a b : X}
    (hn : norm_from_origin w ^ 2 = norm_from_origin (a ⊞₂ b) ^ 2) (hi : inner_product_form w a + inner_product_form w b = norm_from_origin (a ⊞₂ b) ^ 2) : w = a ⊞₂ b :=
  op_characterization ((pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 hn.le) hi.ge

private theorem lift_distance_interval_bound {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} {j_lower_bound ϱ : ℝ} (h0 : 0 ≤ j_lower_bound)
    (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) (hc : ∀ ϱ, j_lower_bound ≤ ϱ → (x.lift ϱ I).filtration_data_field_galois_approximation ∧ (x'.lift ϱ I).filtration_data_field_galois_approximation)
    (h_kernel_cond : j_lower_bound ≤ ϱ) (ϑ : ℝ) :
    integrated_step_function m.F (zeta_measure_structure.shifted_pair (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integrated_step_function m.F (zeta_measure_structure.shifted_pair (x.lift j_lower_bound I) (x'.lift j_lower_bound I) ϑ) - ϑ) := by
  have hf : lift_chain_limit.lift_chain_structure j_lower_bound I (zeta_measure_structure.shifted_pair x x' ϑ).x :=
    ⟨h0, fun b => by cases b <;> simpa [zeta_measure_structure.shifted_pair],
      fun t ht b => by cases b <;> simp [zeta_measure_structure.shifted_pair, hc t ht]⟩
  have boolean_component_weight : has_standard_column_property (zeta_measure_structure.shifted_pair x x' ϑ).v := fun _ => ⟨true, fun _ => by simp [zeta_measure_structure.shifted_pair]⟩
  have le := lift_chain_limit.energy_antitone_above_critical m hf boolean_component_weight (Set.mem_Ici.2 le_rfl) h_kernel_cond h_kernel_cond
  simp only [lift_chain_limit.up_commutes_with_pairing_lift_chain_limit] at le
  refine ⟨?_, by linarith⟩
  rw [m.rep.delta_equals_jacobian is_entropy_decomposition_determinant_2 m.J_delta_satisfy_property (hc ϱ h_kernel_cond).1 (hc ϱ h_kernel_cond).2, add_sub_cancel_left]
  exact integral_nonneg fun _ => le_max_right _ _

private theorem disjoint_lift_pythagorean {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x y x' y' : path_x pair_index_type_entropy_decomposition_determinant} (tau_to_symplectic : x.filtration_data_field_galois_approximation) (cayley_transform_cayley_transform_exponential : y.filtration_data_field_galois_approximation)
    (h_chain_boxes : x'.filtration_data_field_galois_approximation) (y_chain_of_boxes : y'.filtration_data_field_galois_approximation) (hx : x.is_valid_path I) (hy : y.is_valid_path I) (hx' : x'.is_valid_path I') (hy' : y'.is_valid_path I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have w : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant} {K : Finset pair_index_type_entropy_decomposition_determinant}, z.filtration_data_field_galois_approximation → z.is_valid_path K →
      ∀ a, (m.F z).step a ∈ {S | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.filtration_data_field_galois_approximation m.F K) Unit S} :=
    fun c o a => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨_, a, c, o, rfl⟩
  have mean : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant}, z.filtration_data_field_galois_approximation → (m.F z).step_mean = 0 :=
    fun c => (m.rep.eq_integral_step is_entropy_decomposition_determinant_2 m.J_delta_satisfy_property c).1
  rw [m.add I I' x x' tau_to_symplectic h_chain_boxes hx hx' hd, m.add I I' y y' cayley_transform_cayley_transform_exponential y_chain_of_boxes hy hy' hd]
  exact finite_strict_complete_distance.Indep.indep_dist_pythagorean (m.prod.indep_2 hd) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) m.mass
    (w tau_to_symplectic hx) (w h_chain_boxes hx')
    (w cayley_transform_cayley_transform_exponential hy) (w y_chain_of_boxes hy') ((mean tau_to_symplectic).trans (mean cayley_transform_cayley_transform_exponential).symm)

variable {m} {J : functional_on_states_type pair_index_type_entropy_decomposition_determinant} {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : m.tendsto_lift_limit J) (h : entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product J Δ)
  {M : finite_strict_complete_distance.{0} ℚ} {F : path_x pair_index_type_entropy_decomposition_determinant → M.F} (r : homogeneous_eval_membership_relation path_x.is_admissible_path_admissible_path_inner_product J M F)

include left_kernel_of_one_minus_eps h r
theorem tendsto_lift_limit.lift_distance_convergence {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨j_lower_bound, h_eventually_bound_3⟩ := eventually_atTop.1
    ((hx.lift_eventually_has_property.and hx'.lift_eventually_has_property).and (eventually_ge_atTop (0 : ℝ)))
  have hc : ∀ ϱ, j_lower_bound ≤ ϱ → (x.lift ϱ I).filtration_data_field_galois_approximation ∧ (x'.lift ϱ I).filtration_data_field_galois_approximation := fun ϱ h_kernel_cond => (h_eventually_bound_3 ϱ h_kernel_cond).1
  have h0 : 0 ≤ j_lower_bound := (h_eventually_bound_3 j_lower_bound le_rfl).2
  have quotient_module_def_quotient_projection_lift := fun ϱ (h_kernel_cond : j_lower_bound ≤ ϱ) =>
    m.rep.dist_sq_expansion_normed_cone_structure is_entropy_decomposition_determinant_2 m.J_delta_satisfy_property (hc ϱ h_kernel_cond).1 (hc ϱ h_kernel_cond).2
  have lim : ∀ {y y' : path_x pair_index_type_entropy_decomposition_determinant}, y.is_valid_path I → y'.is_valid_path I → ∀ ϑ : ℝ,
      Tendsto (fun ϱ : ℝ => integrated_step_function m.F (zeta_measure_structure.shifted_pair (y.lift ϱ I) (y'.lift ϱ I) ϑ)) atTop
        (𝓝 (J (zeta_measure_structure.shifted_pair y y' ϑ))) :=
    fun hy hy' ϑ => (left_kernel_of_one_minus_eps (zeta_measure_structure.shifted_pair _ _ ϑ) I (lift_chain_limit.scaled_pair_preserves_Q ⟨I, hy⟩ ⟨I, hy'⟩ ϑ)
      (lift_chain_limit.common_kernel_support_exists hy hy' ϑ)).congr fun ϱ => by rw [← lift_chain_limit.up_commutes_with_pairing_lift_chain_limit]
  have hsq : Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I)) ^ 2) atTop
      (𝓝 (dist (F x) (F x') ^ 2)) := by
    have hint : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0,
        (integrated_step_function m.F (zeta_measure_structure.shifted_pair (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ +
          (integrated_step_function m.F (zeta_measure_structure.shifted_pair (x'.lift ϱ I) (x.lift ϱ I) ϑ) - ϑ))) atTop
        (𝓝 (∫ ϑ in Set.Ioi 0, (J (zeta_measure_structure.shifted_pair x x' ϑ) - ϑ + (J (zeta_measure_structure.shifted_pair x' x ϑ) - ϑ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (quotient_module_def_quotient_projection_lift j_lower_bound le_rfl).1 ?_
      · filter_upwards [eventually_ge_atTop j_lower_bound] with ϱ h_kernel_cond using (quotient_module_def_quotient_projection_lift ϱ h_kernel_cond).1.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop j_lower_bound] with ϱ h_kernel_cond
        refine Eventually.of_forall fun ϑ => ?_
        have a := lift_distance_interval_bound m h0 hx hx' hc h_kernel_cond ϑ
        have b := lift_distance_interval_bound m h0 hx' hx (fun t ht => (hc t ht).symm) h_kernel_cond ϑ
        rw [Real.norm_of_nonneg (by linarith [a.1, b.1])]
        linarith [a.2, b.2]
      · exact Eventually.of_forall fun ϑ =>
          ((lim hx hx' ϑ).sub_const ϑ).add ((lim hx' hx ϑ).sub_const ϑ)
    rw [(r.dist_sq_expansion_normed_cone_structure is_entropy_decomposition_determinant_3 h ⟨I, hx⟩ ⟨I, hx'⟩).2]
    refine (hint.const_mul 2).congr' ?_
    filter_upwards [eventually_ge_atTop j_lower_bound] with ϱ h_kernel_cond using (quotient_module_def_quotient_projection_lift ϱ h_kernel_cond).2.symm
  simpa only [Real.sqrt_sq dist_nonneg] using hsq.sqrt

theorem tendsto_lift_limit.lift_distance_isometry (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have shift := (left_kernel_of_one_minus_eps.lift_distance_convergence h r hx hx').comp
    (tendsto_atTop_add_const_left atTop (ϱ : ℝ) tendsto_id)
  refine tendsto_nhds_unique (left_kernel_of_one_minus_eps.lift_distance_convergence h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)) ?_
  exact shift.congr fun t => by simp only [Function.comp, id, hx.lift_add_admissible_path_inner_product, hx'.lift_add_admissible_path_inner_product]

omit left_kernel_of_one_minus_eps in
private theorem lift_inner_product_identity {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hc : path_x.comparable_admissible_path_inner_product I x x') :
    inner_product_form (F x) (F x') = path_x.pairing_formula_via_coefficients I x x' := by
  have n : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_valid_path I → norm_from_origin (F z) ^ 2 = path_x.pairing_formula_via_coefficients I z z := fun hz => by
    rw [(r.eq_integral_step is_entropy_decomposition_determinant_3 h ⟨I, hz⟩).2, hz.norm_sq_eq_inner_self_admissible_path_inner_product]
  have e := dist_sq_expansion_normed_cone_structure (F x) (F x')
  rw [n hc.1, n hc.2.1, r.dist_via_support is_entropy_decomposition_determinant_3 h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc,
    path_x.squared_expansion_admissible_path_inner_product hc.1 hc.2.1] at e
  linarith

private theorem tendsto_lift_limit.dist_sq_add_decomposition {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x y x' y' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I)
    (hy : y.is_valid_path I) (hx' : x'.is_valid_path I') (hy' : y'.is_valid_path I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique
    (((left_kernel_of_one_minus_eps.lift_distance_convergence h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((left_kernel_of_one_minus_eps.lift_distance_convergence h r hx hy).pow 2).add ((left_kernel_of_one_minus_eps.lift_distance_convergence h r hx' hy').pow 2))
  filter_upwards [eventually_ge_atTop 0, hx.lift_eventually_has_property, hy.lift_eventually_has_property,
    hx'.lift_eventually_has_property, hy'.lift_eventually_has_property] with ϱ h0 c c' d d'
  rw [path_x.lift_add_disjoint_admissible_path_inner_product_3 hx hx' hd h0, path_x.lift_add_disjoint_admissible_path_inner_product_3 hy hy' hd h0]
  exact disjoint_lift_pythagorean m c c' d d' (hx.lift h0) (hy.lift h0) (hx'.lift h0) (hy'.lift h0) hd

theorem tendsto_lift_limit.add (I I' : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) (hx' : x'.is_valid_path I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' := by
  have z : (path_x.zero_2 : path_x pair_index_type_entropy_decomposition_determinant).is_valid_path I := path_x.monotone_on_empty
  have z' : (path_x.zero_2 : path_x pair_index_type_entropy_decomposition_determinant).is_valid_path I' := path_x.monotone_on_empty
  have sq := fun {y y' : path_x pair_index_type_entropy_decomposition_determinant} (hy : y.is_valid_path I) (hy' : y'.is_valid_path I') =>
    left_kernel_of_one_minus_eps.dist_sq_add_decomposition h r hx hy hx' hy' hd
  have d0 := sq z z'
  have d1 := sq hx z'
  have d2 := sq z hx'
  have d3 := left_kernel_of_one_minus_eps.dist_sq_add_decomposition h r hx z z' hx' hd
  have variable_radius_two : path_x.zero_2.add x' = x' := by rw [path_x.add_comm', path_x.add_zero_eq]
  simp only [path_x.add_zero_eq, variable_radius_two, r.zero, dist_self, ← norm_from_origin.eq_1, dist_comm (0 : M.F)] at d0 d1 d2 d3
  have e1 := dist_sq_expansion_normed_cone_structure (F (x.add x')) (F x)
  have e2 := dist_sq_expansion_normed_cone_structure (F (x.add x')) (F x')
  have eval_rename_sum_inr_eq_aeval_map := dist_sq_expansion_normed_cone_structure (F x) (F x')
  refine metric_space_binary_op_identity ?_ ?_ <;> rw [norm_sq_expansion] <;> linarith

theorem tendsto_lift_limit.lift (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_valid_path I) :
    F (x.lift ϱ I) = (ϱ • F (path_x.F (rescaled_eta I))) ⊞₂ F x := by
  have hL : (x.lift ϱ I).is_valid_path I := hx.lift ϱ.coe_nonneg
  have supported_by_K_only := hx.lift_properties ϱ.coe_nonneg ϱ.coe_nonneg
  have c0 := hx.lift_properties ϱ.coe_nonneg le_rfl
  have c1 := hx.lift_properties le_rfl le_rfl
  rw [hx.lift_zero_x] at c0 c1
  have hT : (path_x.F (rescaled_eta I)).is_valid_path I := supported_by_K_only.2.1.2.1
  have n : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_valid_path I → norm_from_origin (F z) ^ 2 = path_x.pairing_formula_via_coefficients I z z := fun hz => by
    rw [(r.eq_integral_step is_entropy_decomposition_determinant_3 h ⟨I, hz⟩).2, hz.norm_sq_eq_inner_self_admissible_path_inner_product]
  have n1 := n hL
  have composite_ceil := n hT
  have degree_triple := n hx
  have alpha_plus_three_le_two_pow_i_two := lift_inner_product_identity h r supported_by_K_only.2.1
  have index_type_d_lower_bound_one := lift_inner_product_identity h r c0.1
  have choice_cubic_bound := lift_inner_product_identity h r c1.2.1.symm
  have l1 := path_x.lift_linearity hx hL ϱ.coe_nonneg
  have choice_q_H_pi_bound := path_x.lift_linearity hx hT ϱ.coe_nonneg
  have choice_H_pi_plus_terms_le_2T := path_x.lift_linearity hx hx ϱ.coe_nonneg
  have ceiling_quotient_formula := path_x.symmetry_admissible_path_inner_product I (path_x.F (rescaled_eta I)) (x.lift ϱ I)
  have degree_formula_local_embedding_approximation := path_x.symmetry_admissible_path_inner_product I x (x.lift ϱ I)
  have unit_shift_lemma := path_x.symmetry_admissible_path_inner_product I x (path_x.F (rescaled_eta I))
  refine metric_space_binary_op_identity ?_ ?_ <;>
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_left_nnreal] <;> try rw [inner_smul_right_normed_cone_structure]
  · linear_combination n1 + l1 + (ϱ : ℝ) * ceiling_quotient_formula + degree_formula_local_embedding_approximation + (ϱ : ℝ) * choice_q_H_pi_bound + choice_H_pi_plus_terms_le_2T + (ϱ : ℝ) * unit_shift_lemma
      - (ϱ : ℝ) ^ 2 * composite_ceil - degree_triple - 2 * (ϱ : ℝ) * choice_cubic_bound
  · linear_combination (ϱ : ℝ) * alpha_plus_three_le_two_pow_i_two + index_type_d_lower_bound_one + (ϱ : ℝ) * choice_q_H_pi_bound + choice_H_pi_plus_terms_le_2T + (ϱ : ℝ) * unit_shift_lemma
      - (ϱ : ℝ) ^ 2 * composite_ceil - degree_triple - 2 * (ϱ : ℝ) * choice_cubic_bound
end mass_distribution_structure_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
