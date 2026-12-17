module

public import Proofs.step_filtration_bounds
import Proofs.step_function_convolution_2
import Proofs.asymptotic_big_o_bounds
import Proofs.height_approximation_bounds
import Proofs.entropy_subadditivity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.neighborhood_structure}

theorem step_additivity_of_boxplus {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ')
    (hc : step_comparability y y') (φ : S.A.M.Sub Unit → ℝ) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂
        y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i)
          := by
  exact ⟨h.box h', step_refinement_convolution.step_sum_additivity_step_refinement_convolution h h' hc φ⟩

theorem structure_lt_m.height_additivity_for_asymptotically_equal_sequences (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), step_comparability (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y +
        S.ht y' := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  obtain ⟨ρ', h_one_le_rho_2, -⟩ := h'.1.range
  refine ultrafilter_limit_respects_almost_le (((good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg h.1).1.add (good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [step_refinement_convolution.D_add_le S.d (h.1.fin i) (h'.1.fin i) (hρ i) (h_one_le_rho_2 i) hi, add_div]

private theorem structure_lt_m.approximation_existence_step_refinement_convolution_3 (h : S.structure_lt_m y x.1) (a : ℕ) : ∃ w, S.structure_lt_m w (S.is_rat_trunc a x).1 ∧
    (∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (2 * a * S.lam i)) ∧ ∀ i, step_refinement_convolution.step_in_W_iff (w i) (y i) := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  choose w twist_map hD hd hI hs using fun i =>
    step_refinement_convolution.approximation_existence_step_refinement_convolution_3 S.d (h.1.fin i) (hρ i) ((a : ℝ≥0) * S.lam i)
  have hI' : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (2 * a * S.lam i) := fun i => by
    simpa [mul_assoc, ← Nat.cast_mul] using hI i
  obtain ⟨y', hy', -, hdist, -⟩ := structure_lt_m.is_rat_trunc (S := S) h (a : ℝ≥0)
  have h5 : ∀ i, dist (y' i) (w i) ≤ 5 := fun i => by
    linarith [(dist_triangle_right _ _ _).trans (add_le_add (hdist i) (hd i))]
  have hm : entropy_decomposition_determinant.lift_sum_formula (S.A.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.entropy_sub_fintype_card, S.A.mass]; simp
  have h_sieve_weight_2 : ∀ i, |(w i).step_mean - (y' i).step_mean| ≤ 5 := fun i => abs_le_of_sq_le_sq (by
    nlinarith [step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm (w i) (y' i), dist_comm (w i) (y' i), h5 i,
      dist_nonneg (x := w i) (y := y' i)]) (by norm_num)
  have adm : S.good_sequence_properties w :=
    { fin := twist_map
      range := ⟨fun i => 2 * a * S.lam i, hI',
        ((asymptotic_bounds_and_scaling.lam_big_o_J_pow_one_tenth S).const_mul_left (2 * a : ℝ)).congr_left
          fun i => by push_cast; ring⟩
      mean := asymptotic_bounds_and_scaling.ratio_tendsto_zero_implies_little_o S (by simpa [sub_div] using
        (asymptotic_bounds_and_scaling.bounded_over_lam_tendsto_zero S (.of_forall h_sieve_weight_2)).add hy'.1.mean.tendsto_div_nhds_zero)
      height := (Asymptotics.isBigO_of_le _ fun i => by
        simpa [abs_of_nonneg, S.d.D_nonneg_witness_weighted_valuation, twist_map i, h.1.fin i] using hD i).trans h.1.height }
  exact ⟨w, structure_lt_m.bounded_of_approximable hy' adm (asymptotic_bounds_and_scaling.bounded_over_lam_tendsto_zero S
    (.of_forall fun i => by rw [abs_of_nonneg dist_nonneg]; exact h5 i)), hI', hs⟩

private theorem entropy_limit_formula {w : ℕ → S.A.M.F} (h : S.structure_lt_m y x.1) (hw : S.structure_lt_m w z.1) {ρ r : ℕ →
    ℕ} {c : ℕ}
    (int : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i)) (pair_snd_has_int_bound : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (r i)) (hρ : ∀ i, ρ i ≤ c *
        S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.cross_entropy_sum (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log
        (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.pairing_with_nu x z)) := by
  have key := (S.inf_valuation_property inf_u0_has_depth_one.1).cross_entropy_sum x z y w ρ r c (fun i => (u₀ R i : ℚ)) 1 h hw
    (.of_forall fun i => ⟨int i, pair_snd_has_int_bound i, by exact_mod_cast hρ i, by exact_mod_cast hr i, by
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.one_le_ceil_iff.mpr (Real.exp_pos _) : 1 ≤ u₀ R i)⟩)
          (tendsto_const_nhds.congr' ?_)
  · simpa [pairing_with_nu] using key
  filter_upwards [asymptotic_bounds_and_scaling.j_at_least_one R] with i left_kernel_of_one_minus_eps
  simp [div_self (Real.log_pos (show (1 : ℝ) < u₀ R i from
    (Real.one_lt_exp_iff.mpr (by linarith)).trans_le (Nat.le_ceil _))).ne']

private theorem height_additivity_for_shifted_sequences (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), step_comparability (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.pairing_with_nu (S.is_rat_trunc a x ⊞ S.is_rat_trunc a x') (S.is_rat_trunc a z) =
      S.pairing_with_nu (S.is_rat_trunc a x) (S.is_rat_trunc a z) + S.pairing_with_nu (S.is_rat_trunc a x') (S.is_rat_trunc a z) := by
  obtain ⟨w, hw, semiconj_submodule, swap_flag⟩ := structure_lt_m.approximation_existence_step_refinement_convolution_3 h a
  obtain ⟨w', hw', approx_projection, h_log_house_bound_2⟩ := structure_lt_m.approximation_existence_step_refinement_convolution_3 h' a
  obtain ⟨v, boolean_component_weight, inv_apply_2, -⟩ := structure_lt_m.approximation_existence_step_refinement_convolution_3 (S.rep_satisfies_relation z) a
  have t := fun i => le_refl (2 * a * S.lam i)
  refine tendsto_nhds_unique (entropy_limit_formula (hw.box hw').1 boolean_component_weight (fun i => (semiconj_submodule i).box (approx_projection i)) inv_apply_2
    (c := 4 * a) (by intro; ring_nf; rfl) (by intro; nlinarith))
    (((entropy_limit_formula hw boolean_component_weight semiconj_submodule inv_apply_2 t t).add (entropy_limit_formula hw' boolean_component_weight approx_projection inv_apply_2 t t)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [step_refinement_convolution.additivity_step_refinement_convolution S.d (semiconj_submodule i) (approx_projection i) ((swap_flag i).equivalence_respects_relation (h_log_house_bound_2 i) hi), add_div]

theorem structure_lt_m.height_additivity_limit (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), step_comparability (y i) (y' i)) (z : S.X) : S.pairing_with_nu (x ⊞ x') z = S.pairing_with_nu x z +
        S.pairing_with_nu x' z := by
  have hl := S.f_prime_additive (inf_u0_has_depth_one (R := R)).1
  have complex_analytic_bound : ∀ u : S.X, Tendsto (fun a : ℕ => S.is_rat_trunc a u) atTop (𝓝 u) :=
    fun u => (S.trunc_tendsto u).comp tendsto_natCast_atTop_atTop
  have poly_size_bound := (hl.nu_map_continuity.tendsto z).comp (complex_analytic_bound z)
  have L := hl.continuous_eval_right_branch_continuity ((normed_lattice_class.op_continuous.tendsto _).comp ((complex_analytic_bound x).prodMk_nhds (complex_analytic_bound x'))) poly_size_bound
  exact tendsto_nhds_unique L (((hl.continuous_eval_right_branch_continuity (complex_analytic_bound x) poly_size_bound).add (hl.continuous_eval_right_branch_continuity (complex_analytic_bound x') poly_size_bound)).congr
    fun a => (height_additivity_for_shifted_sequences h h' hc z a).symm)

private theorem nonnegativity_of_prime_sum (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ U U' :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

private theorem lam_J_eventually_bounded_below : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i := by
  filter_upwards [R.hU (S.lam_tendsto_atTop_asymptotic_bounds_and_scaling.eventually_ge_atTop 1), R.hU (R.left_kernel_of_one_minus_eps.eventually_ge_atTop 1)]
    with i h₁ h₂
  have : (1 : ℝ) ≤ S.lam i := by exact_mod_cast h₁
  nlinarith

theorem bounded_degree_condition_witness_weighted_valuation.tendsto_prime_log_sum_ratio (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter
        ℕ)
    (𝓝 (S.exists_isometry_embedding_qbar_to_C T T')) := by
  have e := ((h.height_sup_le_bounded_arithmetic_instances_3 h').deg_ratio_converges_witness_weighted_valuation_3.add (h.good_map_inter h').deg_ratio_converges_witness_weighted_valuation_3).sub (h.deg_ratio_converges_witness_weighted_valuation_3.add h'.deg_ratio_converges_witness_weighted_valuation_3)
  refine tendsto_to_supremum _ (C := S.digit_weighted_with_piecewise_gamma (T ⊔ T') + S.digit_weighted_with_piecewise_gamma (T ⊓ T') - (S.digit_weighted_with_piecewise_gamma T + S.digit_weighted_with_piecewise_gamma T') + 5) ?_
  filter_upwards [e.eventually (gt_mem_nhds (lt_add_one _)), S.lam_J_eventually_bounded_below] with i hi h1
  have hp : (0 : ℝ) < S.lam i * R.J i := by linarith
  have hs := S.d.sup_subspace_bound (h.word i) (h'.word i)
  simp only [Pi.sup_apply, Pi.inf_apply, Fintype.card_unit, ← add_div, ← sub_div,
    div_lt_iff₀ hp] at hi hs
  rw [abs_of_nonneg (div_nonneg (nonnegativity_of_prime_sum _ _) hp.le), div_le_iff₀ hp]
  push_cast at hs
  linarith

theorem bounded_degree_condition_witness_weighted_valuation.limit_value_nonneg (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : 0 ≤ S.exists_isometry_embedding_qbar_to_C T T' :=
  ge_of_tendsto (h.tendsto_prime_log_sum_ratio h') (S.lam_J_eventually_bounded_below.mono fun _ hi =>
    div_nonneg (nonnegativity_of_prime_sum _ _) (by linarith))

private theorem bounded_degree_condition_witness_weighted_valuation.tendsto_div_sq_ratio (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') :
    Tendsto (fun i => S.d.joint_deficiency (S.shifted_scaled_element T i) (S.shifted_scaled_element T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U :
        Filter ℕ)
      (𝓝 (S.digit_weighted_with_piecewise_gamma (T ⊔ T') + S.digit_weighted_with_piecewise_gamma (T ⊓ T') - S.digit_weighted_with_piecewise_gamma T - S.digit_weighted_with_piecewise_gamma T' - S.exists_isometry_embedding_qbar_to_C T T')) := by
  refine Tendsto.congr' ?_ (((((h.height_sup_le_bounded_arithmetic_instances_3 h').deg_ratio_converges_witness_weighted_valuation_3.add (h.good_map_inter h').deg_ratio_converges_witness_weighted_valuation_3).sub
    h.deg_ratio_converges_witness_weighted_valuation_3).sub h'.deg_ratio_converges_witness_weighted_valuation_3).sub (h.tendsto_prime_log_sum_ratio h'))
  filter_upwards [lam_J_eventually_bounded_below (S := S)] with i hi
  rw [shifted_scaled_element, shifted_scaled_element, step_refinement_convolution.formula_step_refinement_convolution S.d (h.word i) (h'.word i)]
  simp only [Pi.sup_apply, Pi.inf_apply, NNReal.coe_natCast]
  field_simp

private theorem monotone_witness_weighted_valuation (le : T' ≤ T) (i : ℕ) : step_comparability (S.shifted_scaled_element T i) (S.shifted_scaled_element T' i) :=
  ((step_refinement_convolution.scalar_multiple_relation _ _).translate_step _).equivalence_respects_relation ((step_refinement_convolution.scalar_multiple_relation _ _).translate_step _)
    (step_refinement_convolution.sub_unit_order_implies_equivalence (le i))

theorem bounded_degree_condition_witness_weighted_valuation.subadditivity_inequality_witness_weighted_valuation (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') (z : S.X) :
    S.pairing_with_nu_definition z T + S.pairing_with_nu_definition z T' + S.exists_isometry_embedding_qbar_to_C T T' ≤ S.pairing_with_nu_definition z (T ⊔ T') + S.pairing_with_nu_definition z (T ⊓ T') := by
  have key := depth_weighted_subadditivity (S := S) (c := 1) (inf_u0_has_depth_one (R := R)).1 rfl (S.choose_bounded_ideal_data.ν (P₀ R) z)
    h.first_component_of_image h'.first_component_of_image (by simpa using satisfies_witness_weighted_valuation_3 T) (by simpa using satisfies_witness_weighted_valuation_3 T')
    (.of_forall fun _ => le_rfl) (h.tendsto_div_sq_ratio h')
  have := (h.height_sup_le_bounded_arithmetic_instances_3 h').first_component_of_image.height_additivity_limit (h.good_map_inter h').first_component_of_image (.of_forall (monotone_witness_weighted_valuation inf_le_sup)) z
  rw [(inf_u0_has_depth_one (R := R)).2, one_mul] at key
  rw [← h.join_meet_decomposition h'] at this
  change S.pairing_with_nu _ z + S.pairing_with_nu _ z - S.pairing_with_nu _ z ≤ _ at key
  simp only [pairing_with_nu_definition]
  linarith

theorem scaling (S : mirror_pair_structure R) : S.choose_bounded_ideal_data.sieve_parameter_context := by
  intro u u' ξ index_map_2 x z hu hu' e
  set t : ℝ := ξ * (transcendental_witness.inf u).depth R
  have t0 : 0 ≤ t := mul_nonneg ξ.2 (hu.2.2 u rfl).le
  set c : ℕ → ℕ := fun i => ⌈Real.exp (t * R.J i)⌉₊
  have hac : ∀ i, 0 < 1 ∧ 1 ≤ c i := fun i => ⟨one_pos, Nat.one_le_ceil_iff.2 (Real.exp_pos _)⟩
  have b : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ t * R.J i ≤ Real.log (c i) ∧
      Real.log (c i) ≤ t * R.J i + Real.log 2 := (asymptotic_bounds_and_scaling.j_at_least_one R).mono fun i h => by
    have := Real.one_le_exp (mul_nonneg t0 (by linarith) : 0 ≤ t * R.J i)
    have : (c i : ℝ) < Real.exp (t * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h3 : Real.exp (t * R.J i) ≤ c i := Nat.le_ceil _
    refine ⟨h, (Real.le_log_iff_exp_le (by linarith)).2 h3, ?_⟩
    rw [← Real.log_exp (t * R.J i), ← Real.log_mul (Real.exp_pos _).ne' two_ne_zero]
    exact Real.log_le_log (by linarith) (by linarith)
  have hc : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements c) := ⟨t + 1, b.mono fun i hi => by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_log (Nat.cast_pos.2 (hac
        i).2)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9, hi.1, hi.2.2])⟩
  have hs : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (c i / ((1 : ℕ) : ℝ))) = t := R.ultralimit_unique <| by
    simp only [Nat.cast_one, div_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
          ultrafilter_growth_data.tendsto_R_J_atTop).const_add t)
      (b.mono fun i hi => by rw [le_div_iff₀ (by linarith)]; exact hi.2.1)
      (b.mono fun i hi => ?_)
    rw [div_le_iff₀ (by linarith [hi.1]), add_mul, div_mul_cancel₀ _ (by linarith [hi.1])]
    linarith [hi.2.2]
  exact (S.depth_scaling_identity hac hc u ξ x z hu hs).symm.trans (S.depth_scaling_identity hac hc u' index_map_2 x z hu' (hs.trans e))

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
