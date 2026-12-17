module

public import Proofs.step_diff_embedding_bounds
import Proofs.convolution_step_sums
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.approximation_height_bounds
import Proofs.valuation_subadditivity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.degree_bound_structure}

theorem step_sum_additivity_witness_weighted_valuation {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ')
    (hc : def_step_comparable y y') (φ : S.A.M.Sub Unit → ℝ) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', step_refinement_convolution.step_sum_additive h h' hc φ⟩

theorem homogeneous_eval_membership_relation.height_additivity_witness_weighted_valuation (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), def_step_comparable (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y + S.ht y' := by
  obtain ⟨ρ, approximation_step_frobenius_approximation_convergence, -⟩ := h.1.range
  obtain ⟨ρ', extend_indexed_option, -⟩ := h'.1.range
  refine ultrafilter_val_eq_of_equiv (((ext_is_good.ht_well_defined_and_nonneg h.1).1.add (ext_is_good.ht_well_defined_and_nonneg h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [step_refinement_convolution.depth_triangle_inequality S.d (h.1.fin i) (h'.1.fin i) (approximation_step_frobenius_approximation_convergence i) (extend_indexed_option i) hi, add_div]

private theorem homogeneous_eval_membership_relation.approximate_scaled_projection (h : S.homogeneous_eval_membership_relation y x.1) (a : ℕ) : ∃ w, S.homogeneous_eval_membership_relation w (S.is_unit_dilation a x).1 ∧
    (∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (2 * a * S.lam i)) ∧ ∀ i, step_refinement_convolution.step_in_W_iff (w i) (y i) := by
  obtain ⟨ρ, approximation_step_frobenius_approximation_convergence, -⟩ := h.1.range
  obtain ⟨v, frame_derivative_formula, le, close, -⟩ := homogeneous_eval_membership_relation.is_unit_dilation h a
  choose w fin hD of_target int steps using fun i => step_refinement_convolution.approximate_scaled_projection S.d (h.1.fin i) (approximation_step_frobenius_approximation_convergence i) (a * S.lam i)
  have pair_snd_has_int_bound : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (approximation_height.approximation_height_bound_approximation_height frame_derivative_formula fin pair_snd_has_int_bound ?_ (asymptotic_bounds_and_scaling.bounded_seq_div_lambda_tendsto_zero S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, pair_snd_has_int_bound, steps⟩
  · simpa only [Nat.cast_mul] using (asymptotic_bounds_and_scaling.lam_is_O_j_pow_one_tenth S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).is_unit_dilation (a * S.lam i)).shift_by_neg_mean, close i, of_target i]
  · filter_upwards [(ext_is_good.ht_well_defined_and_nonneg h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), asymptotic_bounds_and_scaling.eventually_pos_lambda_times_J S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem density_limit_formula {w : ℕ → S.A.M.F} (h : S.homogeneous_eval_membership_relation y x.1) (hw : S.homogeneous_eval_membership_relation w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i)) (pair_snd_has_int_bound : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.cross_entropy_sum (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.pairing_with_nu x z)) := by
  have ok : (P₀ R).valid_encoding_structure_conditional_midpoint_protocol R := inf_u0_properties.1
  have lim := (S.infinite_case_property ok).cross_entropy_sum x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, pair_snd_has_int_bound i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.log_u_eventually_positive_measure_minkowski_constructions_2] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem scaled_density_additivity (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), def_step_comparable (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.pairing_with_nu (S.is_unit_dilation a x ⊞ S.is_unit_dilation a x') (S.is_unit_dilation a z) =
      S.pairing_with_nu (S.is_unit_dilation a x) (S.is_unit_dilation a z) + S.pairing_with_nu (S.is_unit_dilation a x') (S.is_unit_dilation a z) := by
  obtain ⟨v, frame_derivative_formula, int, steps⟩ := h.approximate_scaled_projection a
  obtain ⟨v', hv', pair_snd_has_int_bound, steps'⟩ := h'.approximate_scaled_projection a
  obtain ⟨w, hw, h_approx_scaled, -⟩ := (S.rep_satisfies_homogeneous_polynomial_eval z).approximate_scaled_projection a
  have pair_to_index : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have rational_linear_map_integrality := density_limit_formula (x := S.is_unit_dilation a x ⊞ S.is_unit_dilation a x') (frame_derivative_formula.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (pair_snd_has_int_bound i)) h_approx_scaled (fun i => le_of_eq (by ring)) pair_to_index
  refine tendsto_nhds_unique rational_linear_map_integrality (((density_limit_formula frame_derivative_formula hw int h_approx_scaled pair_to_index pair_to_index).add
    (density_limit_formula hv' hw pair_snd_has_int_bound h_approx_scaled pair_to_index pair_to_index)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [step_refinement_convolution.weight_additive_step_refinement_convolution S.d (int i) (pair_snd_has_int_bound i) ((steps i).step_refines_respects_equiv (steps' i) hi), add_div]

theorem homogeneous_eval_membership_relation.density_additivity (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), def_step_comparable (y i) (y' i)) (z : S.X) : S.pairing_with_nu (x ⊞ x') z = S.pairing_with_nu x z + S.pairing_with_nu x' z := by
  have f_is_additive := S.f_is_additive (inf_u0_properties (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.is_unit_dilation a x) atTop (𝓝 x) := fun x =>
    (S.flow_tendsto_to_point x).comp tendsto_natCast_atTop_atTop
  have point := (f_is_additive.continuous_under_condition.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => S.is_unit_dilation a x ⊞ S.is_unit_dilation a x') atTop (𝓝 (x ⊞ x')) :=
    (normed_lattice_class.infop_continuous.tendsto (x, x')).comp (f := fun a : ℕ => (S.is_unit_dilation a x, S.is_unit_dilation a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (f_is_additive.continuous_in_both_args box point)
    (((f_is_additive.continuous_in_both_args (clip x) point).add (f_is_additive.continuous_in_both_args (clip x') point)).congr fun a =>
      (scaled_density_additivity h h' hc z a).symm)

private theorem prime_log_sum_nonneg_for_subgroup_defect (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem lam_times_J_bounded_below : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.lam_and_J_eventually_ge_one.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem bounded_degree_condition_witness_weighted_valuation.prime_sum_limit_formula (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.integral_closure_inclusion_hom T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', lam_times_J_bounded_below (S := S)] with i hi hi' one
  have sup := S.d.set_valuation_le_sup (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (prime_log_sum_nonneg_for_subgroup_defect _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem bounded_degree_condition_witness_weighted_valuation.b_invariant_nonneg (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : 0 ≤ S.integral_closure_inclusion_hom T T' :=
  ge_of_tendsto (h.prime_sum_limit_formula h') ((lam_times_J_bounded_below (S := S)).mono fun _ one =>
    div_nonneg (prime_log_sum_nonneg_for_subgroup_defect _ _) (by linarith))

private theorem bounded_degree_condition_witness_weighted_valuation.join_meet_density_identity (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') :
    Tendsto (fun i => S.d.joint_deficiency (S.shifted_scaled_element T i) (S.shifted_scaled_element T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.sup_value (T ⊔ T') + S.sup_value (T ⊓ T') - S.sup_value T - S.sup_value T' - S.integral_closure_inclusion_hom T T')) := by
  refine ((((((h.sup_2 h').deg_ratio_converges_witness_weighted_valuation_2.add (h.combine_2 h').deg_ratio_converges_witness_weighted_valuation_2).sub h.deg_ratio_converges_witness_weighted_valuation_2).sub h'.deg_ratio_converges_witness_weighted_valuation_2).sub
    (h.prime_sum_limit_formula h'))).congr' ?_
  filter_upwards [S.lam_ge_one_parameter_bounds_inequalities] with i one
  rw [shifted_scaled_element, shifted_scaled_element, step_refinement_convolution.pairing_formula_step_refinement_convolution S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem order_preserves_approximation (le : T' ≤ T) (i : ℕ) : def_step_comparable (S.shifted_scaled_element T i) (S.shifted_scaled_element T' i) :=
  ((step_refinement_convolution.smul_refines _ _).is_unit_translation _).step_refines_respects_equiv ((step_refinement_convolution.smul_refines _ _).is_unit_translation _) (step_refinement_convolution.sub_le_implies_equiv (le i))

theorem bounded_degree_condition_witness_weighted_valuation.submodular_inequality_witness_weighted_valuation (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') (z : S.X) :
    S.pairing_with_nu_definition z T + S.pairing_with_nu_definition z T' + S.integral_closure_inclusion_hom T T' ≤ S.pairing_with_nu_definition z (T ⊔ T') + S.pairing_with_nu_definition z (T ⊓ T') := by
  have col := subadditivity_bound_by_error (c := 1) inf_u0_properties.1 rfl (S.local_form_existence.ν (P₀ R) z) h.embedding_preserves_first_projection h'.embedding_preserves_first_projection
    (fun i => (one_mul (S.lam i)).symm ▸ satisfies_condition_witness_weighted_valuation T i) (fun i => (one_mul (S.lam i)).symm ▸ satisfies_condition_witness_weighted_valuation T' i)
    (.of_forall fun _ => le_rfl) (h.join_meet_density_identity h')
  rw [inf_u0_properties.2, one_mul, h.embedding_preserves_join_meet h'] at col
  have chain := (h.sup_2 h').embedding_preserves_first_projection.density_additivity (h.combine_2 h').embedding_preserves_first_projection (.of_forall (order_preserves_approximation inf_le_sup)) z
  change S.pairing_with_nu _ z + S.pairing_with_nu _ z - S.pairing_with_nu _ z ≤ _ at col
  simp only [pairing_with_nu_definition]
  linarith

theorem loc_scale (S : ramification_data_hahn_series_order_ramification R) : S.local_form_existence.scale_params := by
  intro u u' ξ index_map_2 x z hu hu' e
  have size : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact inf_u0_properties.2
  have modified_energy_functional : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R → (𝔡 : ℝ) = (place_type_measure_minkowski_constructions.inf u).depth R →
      (place_type_measure_minkowski_constructions.inf u).depth R * (S.var_selector _).eval_right_branch x ((S.var_selector (.inf u)).ν (ξ • z)) =
        S.valuation_weight_function_infinite_case (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu h_bound_25 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (h_bound_25 ▸ hu.2.2 u rfl)).ne'
    rw [S.pairing_factorization (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) inf_u0_properties.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← h_bound_25, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (place_type_measure_minkowski_constructions.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 h_bound_25
  lift (place_type_measure_minkowski_constructions.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with h_defect_eq h_defect_term
  rw [h_bound_25, h_defect_term]
  refine (modified_energy_functional ξ 𝔡 hu h_bound_25).trans (Eq.trans ?_ (modified_energy_functional index_map_2 h_defect_eq hu' h_defect_term).symm)
  rw [show ξ * 𝔡 = index_map_2 * h_defect_eq by exact_mod_cast e]

end ramification_data_hahn_series_order_ramification
end entropy_decomposition_determinant.measure_minkowski_constructions
