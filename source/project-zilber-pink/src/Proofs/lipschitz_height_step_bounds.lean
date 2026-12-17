module

public import Proofs.asymptotic_approximation
import Proofs.step_function_lipschitz_2
import Proofs.asymptotic_big_o_bounds
import Proofs.bilinear_form_bounds_2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x witt_index_inl z : S.X} {y : ℕ → S.A.M.F} {T : S.neighborhood_structure}
theorem lipschitz_bound_step_function_components (x x' z : S.X) : S.pairing_with_nu x z - S.pairing_with_nu x' z ≤ dist x x' * measure_minkowski_constructions.p_adic_norm_formula z :=
  S.choose_bounded_ideal_data.dist_eq_norm_origin _ z inf_u0_has_depth_one.1 ▸ S.choose_bounded_ideal_data.bilinear_form_diff_bound inf_u0_has_depth_one.1 x x' (S.choose_bounded_ideal_data.ν (P₀ R) z)

theorem homogeneity_step_function_components (t : ℝ≥0) (x z : S.X) : S.pairing_with_nu (t • x) z = t * S.pairing_with_nu x z :=
  S.choose_bounded_ideal_data.b_scales_linearly _ t x _ inf_u0_has_depth_one.1

theorem ratio_tendsto_b {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  refine (zero_add β ▸ (asymptotic_bounds_and_scaling.bounded_over_lam_tendsto_zero S (.of_forall h)).add_const β).congr' ?_
  filter_upwards [asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S] with i hi
  field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']; ring

theorem height_bound_from_degree_step_function_components (h : S.good_sequence_properties y) {ϱ : ℝ} (h_kernel_cond : 0 < ϱ) (word : ∀ i, S.A.sub_module_closure_inductive (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) :
    S.bounded_degree_condition_witness_weighted_valuation T ∧ -(ϱ * S.digit_weighted_with_piecewise_gamma T) ≤ S.ht y := by
  obtain ⟨C, hC⟩ := h.height.bound
  have ev := (asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S).and (asymptotic_bounds_and_scaling.j_at_least_one R)
  have tm : S.bounded_degree_condition_witness_weighted_valuation T := ⟨word, C / ϱ, by
    filter_upwards [hC, ev] with i hi ⟨hl, left_kernel_of_one_minus_eps⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (S.lam i : ℝ) ^ 2 * R.J i)
      (by positivity), neg_le, div_mul_eq_mul_div, le_div_iff₀ h_kernel_cond] at *
    nlinarith [(le i).trans ((le_abs_self _).trans hi)]⟩
  refine ⟨tm, le_of_tendsto_of_tendsto (tm.deg_ratio_converges_witness_weighted_valuation_3.const_mul ϱ).neg h.diameter_over_lambda_sq_J_tendsto_and_nonneg.1 ?_⟩
  filter_upwards [ev] with i ⟨hl, left_kernel_of_one_minus_eps⟩
  rw [le_div_iff₀ (by positivity)]
  convert le i using 1; field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']

theorem distance_val_bound {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0}
    (hm : S.structure_lt_m (fun i => lower_component (a i) (k i) (y i)) witt_index_inl.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.bounded_degree_condition_witness_weighted_valuation fun i => (y i).step (j i)) :
    dist witt_index_inl (ϱ • S.definable_x fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.zmod_char_group_homomorphism fun i => (y i).step (a i)) -
        val (S.zmod_char_group_homomorphism fun i => (y i).step (a i + k i))) := by
  have boolean_component_weight := ((S.choose_sub_module_element.tendsto_val_of_rep fun i => (y i).step (a i)).sub
    (S.choose_sub_module_element.tendsto_val_of_rep fun i => (y i).step (a i + k i : ℝ))).sqrt
  have lim := ((ratio_tendsto_b hk).mul boolean_component_weight).add (asymptotic_bounds_and_scaling.bounded_over_lam_tendsto_zero S (c := 1)
    (.of_forall fun _ => abs_one.le))
  refine le_of_tendsto_of_tendsto (scaled_distance_tendsto hm tm.first_component_of_image ϱ) (by rwa [add_zero] at lim) ?_
  filter_upwards [asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S] with i hl
  have hb := distance_bound_step (a i) (k i) (y i) (asymptotic_bounds_and_scaling.sub_unit_trivial _) (j := j i)
    (by exact_mod_cast (hj i).1) (by rw [NNReal.coe_natCast]; exact_mod_cast (hj i).2)
    (ϱ * S.lam i)
  simp only [shifted_scaled_element, step_function_structure_entropy_decomposition_determinant.valuation_scalar_invariant (asymptotic_bounds_and_scaling.sub_unit_trivial _), step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, smul_smul] at hb ⊢
  push_cast at hb ⊢; rw [div_mul_eq_mul_div, ← add_div]
  gcongr; linarith [hk i]

end entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
