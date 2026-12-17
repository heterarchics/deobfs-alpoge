module
public import Proofs.sieve_prime_weights

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
namespace exponential_dominance_and_sieve_inequality
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def transcendence_structure_bounded_growth_height_transcendence (R : ultrafilter_growth_data) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem transcendence_structure_bounded_growth_height_transcendence.jacobian_u_bound_exp {w w' : ℕ → ℝ} (h : transcendence_structure_bounded_growth_height_transcendence R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, (R.left_kernel_of_one_minus_eps.mono_left R.hU).eventually_ge_atTop 1] with i hi hui left_kernel_of_one_minus_eps
  have e := Real.exp_pos (w' i)
  have p : (0 : ℝ) ≤ R.P₀ i := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hui (by linarith : (0 : ℝ) ≤ R.J i), mul_nonneg (mul_nonneg p e.le)
    (by nlinarith : (0 : ℝ) ≤ R.J i * (R.J i - 1))]

theorem transcendence_structure_bounded_growth_height_transcendence.log_jacobian_bound {w w' : ℕ → ℝ} (h : transcendence_structure_bounded_growth_height_transcendence R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  filter_upwards [h, (R.left_kernel_of_one_minus_eps.mono_left R.hU).eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
  have p : (1 : ℝ) ≤ R.P₀ i := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have e := Real.exp_pos (w' i)
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i) e.le]

omit [DecidableEq σ] in
theorem transcendence_structure_bounded_growth_height_transcendence.sum_satisfies (h : transcendence_structure_bounded_growth_height_transcendence R (z α) (z γ)) (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) : R.equidistribution_bound_probabilistic_independence_bounds (Z α + ring_hom_agreement_on_vanishing_elements P • Z γ) (z α) := by
  refine one_point_weighted_sum_probabilistic_independence_bounds.filter_growth_bound kernel_nonzero ((h.jacobian_u_bound_exp (u := fun i => (P i : ℝ)) (hP.mono fun i hi => ?_)).mono fun i hi => by simpa)
  simp only [ultrafilter_growth_data.holds_for_small_eta, Finset.mem_filter, Finset.mem_Icc] at hi
  have : P i ≤ 2 * R.P₀ i := hi.1.2.trans (Nat.floor_le_of_le (by
    push_cast [ultrafilter_growth_data.P₀]; linarith [Nat.le_ceil (R.J i ^ 10)]))
  exact_mod_cast this

def fractional_tail_sum (S : mirror_pair_structure R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.is_rat_trunc a z₀) + √(2 * m / k)

theorem c0_tendsto_zero (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => fractional_tail_sum S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have clip := tendsto_iff_dist_tendsto_zero.1 ((S.trunc_tendsto z₀).comp tendsto_natCast_atTop_atTop)
  have root := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  simpa [fractional_tail_sum, dist_comm z₀, Function.comp_def] using clip.add root

theorem quadratic_bound_perturbation (hn : 0 < R.n) (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) (val_power_bound : transcendence_structure_bounded_growth_height_transcendence R (z α) (z γ))
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.good_hypothesis fun P =>
    p_adic_norm_formula (S.K Z w) ^ 2 - 6 * fractional_tail_sum S (S.K Z w) (lift_sum_formula R.n S.κ (fun j => w (α, j)) - lift_sum_formula R.n S.κ fun j => w (γ, j)) k a *
      p_adic_norm_formula (S.K Z w) ≤
    S.choose_bounded_ideal_data.eval_right_branch (.fin P) (S.K (Function.update Z α (Z α + ring_hom_agreement_on_vanishing_elements P • Z γ)) w) (S.choose_bounded_ideal_data.ν (.fin P) (S.K Z w)) := by
  have hN : Function.Injective fun v : Fin k => -((v : ℕ) + 1 : ℤ) := fun v v' e => Fin.ext (by simpa using e)
  have neg : ∀ v : Fin k, -((v : ℕ) + 1 : ℤ) < 0 := fun v => by omega
  obtain ⟨F⟩ := S.nonempty_schmidt_data one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero val_power_bound.log_jacobian_bound w hN a
  have exists_unipotent_decomposition_step : R.subexponential_growth_ultrafilter_limit_independence 1 := ⟨0, .of_forall fun i => by simp⟩
  have height_bind_le := cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise one_point_weighted_sum_probabilistic_independence_bounds
  have e0 : (1 : integer_sequences) • Z α + (0 : integer_sequences) • Z γ = Z α := by rw [one_smul, zero_smul, add_zero]
  obtain ⟨x₀, y₀, lie_algebra_data_2, witness_weighted_valuation, -, dist_bound, le_distance_bound_with_threshold⟩ := S.main_diophantine_approximation_result_witness_weighted_valuation hn F one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero (by omega) hN hw 0 1
    ⟨0, .of_forall fun i => by simp⟩ exists_unipotent_decomposition_step
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    (by rw [e0]; exact ⟨_, one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies α⟩)
  rw [e0, Function.update_eq_self] at le_distance_bound_with_threshold
  have con := main_sieve_inequality_exponential_dominance_and_sieve_inequality F hk neg lie_algebra_data_2 (witness_weighted_valuation.mono fun i hi => hi.1)
  refine ((con.tower_le_prod ultrafilter_growth_data.ramsey_membership).tower_le_prod ultrafilter_growth_data.fin_property_is_limit).mono fun P ⟨⟨hc, h_ball_bound_2⟩, h_theta_param⟩ => ?_
  have eisenstein_e2 : (1 : integer_sequences) • Z α + ring_hom_agreement_on_vanishing_elements P • Z γ = Z α + ring_hom_agreement_on_vanishing_elements P • Z γ := by rw [one_smul]
  obtain ⟨x, y, rep, fib, -, -, Z_satisfies_relation⟩ := S.main_diophantine_approximation_result_witness_weighted_valuation hn F one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero (by omega) hN hw (ring_hom_agreement_on_vanishing_elements P) 1 h_theta_param.2.1 exists_unipotent_decomposition_step
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by have := neg v; simp only [Pi.one_apply, mul_one, ring_hom_agreement_on_vanishing_elements]; omega⟩)
    (by rw [eisenstein_e2]; exact ⟨_, val_power_bound.sum_satisfies one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero h_ball_bound_2⟩)
  rw [eisenstein_e2] at Z_satisfies_relation
  have hx : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • x₀) ≤ p_adic_norm_formula (S.K Z w) := by
    rw [normed_lattice_class.norm_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact dist_bound
  refine S.choose_bounded_ideal_data.quadratic_distance_bound h_theta_param (S.choose_bounded_ideal_data.kernel_equality_for_f_and_z height_bind_le (height_bind_le.admissibility_preserved_under_update kernel_nonzero ⟨_, val_power_bound.sum_satisfies one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero h_ball_bound_2⟩) w) hx le_distance_bound_with_threshold
    Z_satisfies_relation (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.truncation_op_monotone a _) ?_
  have h := mul_le_mul_of_nonneg_left (hc x y rep (fib.mono fun i hi => hi.1)) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) k))
  rw [S.choose_bounded_ideal_data.b_scales_linearly _ _ _ _ h_theta_param, normed_lattice_class.norm_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast]
  refine le_of_eq_of_le ?_ h
  ring

theorem positivity_perturbation (hn : 0 < R.n) (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) (val_power_bound : transcendence_structure_bounded_growth_height_transcendence R (z α) (z γ)) :
    R.good_hypothesis fun P => S.choose_bounded_ideal_data.nu_invariance_under_update_indexed_family_kernel (.fin P) (ring_hom_agreement_on_vanishing_elements P) Z α γ := by
  obtain ⟨T, hTs, h_continuous_4, h_irred_component_closed⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {a : σ × Fin R.n → ℝ≥0 | interleave_condition (fun j => a (α, j)) fun j => a (γ, j)}).exists_countable_dense_subset
  have reindex_valuation := ultrafilter_growth_data.good_hypothesis.ramsey_countable_set_all h_continuous_4 fun a ha => ultrafilter_growth_data.good_hypothesis.all fun j : ℕ =>
    quadratic_bound_perturbation (S := S) (w := a) hn one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero val_power_bound (hTs ha) (k := j + 2) (by omega) j
  refine ((reindex_valuation.tower_le_prod ultrafilter_growth_data.ramsey_membership).tower_le_prod ultrafilter_growth_data.fin_property_is_limit).mono fun P ⟨⟨hb, h_ball_bound_2⟩, h_theta_param⟩ => ?_
  have height_bind_le := cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise one_point_weighted_sum_probabilistic_independence_bounds
  have hs : ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (Z α + ring_hom_agreement_on_vanishing_elements P • Z γ) y := ⟨_, val_power_bound.sum_satisfies one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero h_ball_bound_2⟩
  refine S.choose_bounded_ideal_data.invariant_from_dense_measure_equality h_theta_param height_bind_le kernel_nonzero hs h_irred_component_closed fun a ha => ?_
  have lim := tendsto_const_nhds (x := p_adic_norm_formula (S.K Z a) ^ 2).sub
    (((c0_tendsto_zero (S := S) (S.K Z a)
      (lift_sum_formula R.n S.κ (fun j => a (α, j)) - lift_sum_formula R.n S.κ fun j => a (γ, j))).const_mul 6).mul_const (p_adic_norm_formula (S.K Z a)))
  rw [mul_zero, zero_mul, sub_zero] at lim
  have le := le_of_tendsto' lim fun j => hb a ha j
  have d := S.choose_bounded_ideal_data.dist_sq_bound (.fin P) (S.K (Function.update Z α (Z α + ring_hom_agreement_on_vanishing_elements P • Z γ)) a) (S.choose_bounded_ideal_data.ν (.fin P) (S.K Z a)) h_theta_param
  rw [S.choose_bounded_ideal_data.dist_eq_norm_origin _ _ h_theta_param, S.choose_bounded_ideal_data.kernel_equality_for_f_and_z height_bind_le (height_bind_le.admissibility_preserved_under_update kernel_nonzero hs) a] at d
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end exponential_dominance_and_sieve_inequality
end entropy_decomposition_determinant.measure_minkowski_constructions
