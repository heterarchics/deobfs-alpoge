module

public import Proofs.step_function_components
import Proofs.evaluation_lipschitz_scaling
import Proofs.ultrafilter_asymptotic_scaling

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def asymptotic_approximation (S : ramification_data_hahn_series_order_ramification R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.bounded_support_step (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem convergent_implies_approximable (h : S.homogeneous_eval_membership_relation y x.1) : asymptotic_approximation S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.membership_implies_cauchy_and_limit.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.lam_ge_one_parameter_bounds_inequalities] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.scaled_sequence y i).is_unit_dilation c, mul_comm (c : ℝ) _ ▸ (truncation_has_bounded_support _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem admissible_sequence_has_limit (h : S.ext_is_good y) (ht : asymptotic_approximation S y) : ∃ x : S.X, S.homogeneous_eval_membership_relation y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.homogeneous_eval_membership_relation y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine ext_is_good.adjoin_root_element_decomposition h ⟨1 + c, hc.mono fun i ⟨v, frame_derivative_formula, of_target⟩ => ?_⟩
    have short := frame_derivative_formula.bounded_z_le_R (by positivity) (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add of_target short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.chain_from_atTop_convergence fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, frame_derivative_formula, of_target⟩ => (gaussian_approximation_error frame_derivative_formula _).trans (by linarith)⟩

theorem limit_unique (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)

theorem distance_tendsto_scaled (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).shift_by_neg_mean (t • (y' i).shift_by_neg_mean) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, of_target, -⟩ := h'.smul t
  have err := (h.tendsto_evaluation_at_limit.2.2.add (h'.tendsto_evaluation_at_limit.2.2.const_mul (t : ℝ))).add
    (asymptotic_bounds_and_scaling.bounded_seq_div_lambda_tendsto_zero S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.distance_tendsto rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).shift_by_neg_mean), of_target i, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure t (y' i) (y' i).shift_by_neg_mean]

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem linear_bound_is_big_o_of_j (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (asymptotic_bounds_and_scaling.lam_is_O_j_pow_one_tenth S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi

private theorem d_bound_big_o_lambda_sq_times_J (h : S.ext_is_good y) (fin : ∀ i, S.A.finite_step_range_condition (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.depth_nonnegative (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height

private theorem is_small_o_lambda (y : ℕ → S.A.M.F) :
    (fun i => (lower_component (a i) (k i) (y i)).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  asymptotic_bounds_and_scaling.f_is_small_o_lam S (asymptotic_bounds_and_scaling.bounded_seq_div_lambda_tendsto_zero S (.of_forall fun _ => lower_component_norm_bound _ _ _ (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A)))

theorem exists_x_step_function_components_2 (h : S.ext_is_good y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ witt_index_inl : S.X, S.homogeneous_eval_membership_relation (fun i => lower_component (a i) (k i) (y i)) witt_index_inl.1 := by
  obtain ⟨ρ, approximation_step_frobenius_approximation_convergence, -⟩ := h.range
  have fin := fun i => mem_a_of_step_right (a i) (k i) (h.fin i)
  refine admissible_sequence_has_limit ⟨fin, ⟨_, fun i => lower_component_property_under_measure _ _ (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A) (approximation_step_frobenius_approximation_convergence i), linear_bound_is_big_o_of_j hk⟩,
    is_small_o_lambda y, d_bound_big_o_lambda_sq_times_J h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (lower_component_radius _ (k i) _ (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [degree_additivity_under_steps (a i) (k i) (approximation_step_frobenius_approximation_convergence i), S.d.depth_nonnegative (mem_a_of_step_left (a i) (k i) (h.fin i))]

theorem exists_x_step_function_components_3 (h : S.homogeneous_eval_membership_relation y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ neg_twice_imag_part : S.X, S.homogeneous_eval_membership_relation (fun i => upper_component (a i) (k i) (y i)) neg_twice_imag_part.1 := by
  obtain ⟨ρ, approximation_step_frobenius_approximation_convergence, hρ⟩ := h.1.range
  have fin := fun i => mem_a_of_step_left (a i) (k i) (h.1.fin i)
  refine admissible_sequence_has_limit ⟨fin, ⟨_, fun i => upper_component_property_under_measure _ _ (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A) (approximation_step_frobenius_approximation_convergence i), ?_⟩, ?_,
    d_bound_big_o_lambda_sq_times_J h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (linear_bound_is_big_o_of_j hk)
  · refine (h.1.mean.sub (is_small_o_lambda (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← sup_additivity_of_v, components_sum_to_y]
  · linarith [degree_additivity_under_steps (a i) (k i) (approximation_step_frobenius_approximation_convergence i), S.d.depth_nonnegative (mem_a_of_step_right (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := convergent_implies_approximable h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, frame_derivative_formula, of_target⟩ hi
    obtain ⟨w, hw, valuation_inequality_via_constant_substitution⟩ := exists_closer_vector_at_larger_radius (a i) (k i) (y i) (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A) frame_derivative_formula
    exact ⟨w, hw.mono (by push_cast; linarith), valuation_inequality_via_constant_substitution.trans of_target⟩

theorem minimal_witness_for (h : S.homogeneous_eval_membership_relation y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ witt_index_inl : S.X, S.homogeneous_eval_membership_relation (fun i => lower_component (a i) (k i) (y i)) witt_index_inl.1 ∧ ∀ z, S.local_form_existence.Top (P₀ R) z → S.pairing_with_nu x z = S.D x →
      S.ht (fun i => lower_component (a i) (k i) (y i)) ≤ S.pairing_with_nu witt_index_inl z := by
  obtain ⟨witt_index_inl, hm⟩ := exists_x_step_function_components_2 (a := a) h.1 hk
  obtain ⟨neg_twice_imag_part, hr⟩ := exists_x_step_function_components_3 (a := a) h hk
  refine ⟨witt_index_inl, hm, fun z top kernel_trivial_on_subspace => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), def_step_comparable (upper_component (a i) (k i) (y i)) (lower_component (a i) (k i) (y i)) :=
    .of_forall fun i => components_satisfy_relation _ _ _
  have filtration_shift_parameters := hr.height_additivity_witness_weighted_valuation hm chain
  have sum := (hr.box hm).1
  simp only [components_sum_to_y] at filtration_shift_parameters sum
  obtain rfl : x = neg_twice_imag_part ⊞ witt_index_inl := limit_unique h sum
  have epsilon_index : S.pairing_with_nu neg_twice_imag_part z ≤ S.D neg_twice_imag_part := top neg_twice_imag_part
  linarith [hr.density_additivity hm chain z, S.depth_bounded_by_height hr, show S.ht (fun i => y i) = S.ht y from rfl]

end entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
