module

public import Proofs.divisor_sum_height_ineq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
namespace exponential_dominance_and_sieve_inequality
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def exp_dominance_condition (R : ultrafilter_growth_data) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem exp_dominance_condition.lemma_nat_inequality {w w' : ℕ → ℝ} (h : exp_dominance_condition R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hi hu left_kernel_of_one_minus_eps
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ left_kernel_of_one_minus_eps two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem exp_dominance_condition.exp_dominance_log_form {w w' : ℕ → ℝ} (h : exp_dominance_condition R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have left_kernel_of_one_minus_eps := ultrafilter_growth_data.ultrafilter_J_tendsto_atTop (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := left_kernel_of_one_minus_eps.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.lemma_nat_inequality one, left_kernel_of_one_minus_eps] with i hi left_kernel_of_one_minus_eps
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]

omit [DecidableEq σ] in
theorem exp_dominance_condition.implies_pointwise (h : exp_dominance_condition R (z α) (z γ)) (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) : R.distribution_approximation (Z α + card_le_pow_self P • Z γ) (z α) := by
  refine morphism_evaluation_at_points.update_preserves_measure_minkowski_constructions kernel_nonzero (h.lemma_nat_inequality ?_)
  filter_upwards [hP, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.shifted_submodule_membership hi left_kernel_of_one_minus_eps).2.2.2

def fractional_tail_sum (S : mirror_pair_structure R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.truncate_step a z₀) + √(2 * m / k)

theorem c0_tendsto_zero (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => fractional_tail_sum S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.flow_tendsto_to_point z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [fractional_tail_sum, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root

theorem quadratic_bound_on_perturbed_valuation_inequality (hn : 0 < R.n) (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) (distance_p1X_2L : exp_dominance_condition R (z α) (z γ))
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.good_hypothesis fun P =>
    norm_from_origin (S.K Z w) ^ 2 - 6 * fractional_tail_sum S (S.K Z w) (top_val R.n S.κ (fun j => w (α, j)) - top_val R.n S.κ fun j => w (γ, j)) k a *
      norm_from_origin (S.K Z w) ≤
    S.subtype_structure_instance.eval_right_branch (.fin P) (S.K (Function.update Z α (Z α + card_le_pow_self P • Z γ)) w) (S.subtype_structure_instance.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.siegel_lemma_nonempty morphism_evaluation_at_points kernel_nonzero distance_p1X_2L.exp_dominance_log_form w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, dist_bound_exact⟩ := S.main_existence_theorem_witness_weighted_valuation_3 hn F morphism_evaluation_at_points kernel_nonzero pos inj hw 0 1 (ultrafilter_growth_data.const_ultrafilter_limit_independence 0)
    (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using morphism_evaluation_at_points.implies_pointwise α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at dist_bound_exact
  refine ((main_inequality_eventually F hk neg hy₀ (e₀.mono fun _ => And.left)).ramsey_and ultrafilter_growth_data.membership_implies_limit).mono
    fun P ⟨local_contribution, shift_join⟩ => ?_
  have hP := ultrafilter_growth_data.finite_partition_membership shift_join
  have size := distance_p1X_2L.implies_pointwise morphism_evaluation_at_points kernel_nonzero shift_join
  obtain ⟨x, y, hy, e, -, -, of_target⟩ := S.main_existence_theorem_witness_weighted_valuation_3 hn F morphism_evaluation_at_points kernel_nonzero pos inj hw (card_le_pow_self P) 1 hP.2.1 (ultrafilter_growth_data.const_ultrafilter_limit_independence 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at of_target
  have fg_implies_finite_span := cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro morphism_evaluation_at_points
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.subtype_structure_instance.norm_bound_inequality_indexed_family_kernel hP (S.subtype_structure_instance.kernel_equality fg_implies_finite_span (fg_implies_finite_span.update_preserves_indexed_family_kernel kernel_nonzero ⟨_, size⟩) w) ?_ dist_bound_exact of_target
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.flow_decreases_measure a _) ?_
  · rw [normed_lattice_class.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.subtype_structure_instance.b_scalar_linearity _ _ _ _ hP, normed_lattice_class.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (local_contribution x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring

theorem ramsey_existence_under_exponential_dominance (hn : 0 < R.n) (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) (distance_p1X_2L : exp_dominance_condition R (z α) (z γ)) :
    R.good_hypothesis fun P => S.subtype_structure_instance.nu_invariance_under_update_indexed_family_kernel (.fin P) (card_le_pow_self P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | interleave_condition (fun j => w (α, j)) fun j => w (γ, j)}
  have role_composition_with_sign_type := ultrafilter_growth_data.good_hypothesis.ramsey_all_set_countable count fun w hw => ultrafilter_growth_data.good_hypothesis.all fun j : ℕ =>
    quadratic_bound_on_perturbed_valuation_inequality (S := S) hn morphism_evaluation_at_points kernel_nonzero distance_p1X_2L (sub hw) (Nat.le_add_left 2 j) j
  refine (role_composition_with_sign_type.ramsey_and ultrafilter_growth_data.membership_implies_limit).mono fun P ⟨h, shift_join⟩ => ?_
  have hP := ultrafilter_growth_data.finite_partition_membership shift_join
  have size := distance_p1X_2L.implies_pointwise morphism_evaluation_at_points kernel_nonzero shift_join
  have fg_implies_finite_span := cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro morphism_evaluation_at_points
  refine S.subtype_structure_instance.nu_invariance_from_dense hP fg_implies_finite_span kernel_nonzero ⟨_, size⟩ dense fun w hw => ?_
  refine S.subtype_structure_instance.nu_eq_of_equal_norm hP (S.subtype_structure_instance.kernel_equality fg_implies_finite_span (fg_implies_finite_span.update_preserves_indexed_family_kernel kernel_nonzero ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((c0_tendsto_zero (S.K Z w) _).const_mul 6).mul_const (norm_from_origin (S.K Z w))).const_sub (norm_from_origin (S.K Z w) ^ 2)

end exponential_dominance_and_sieve_inequality
end entropy_decomposition_determinant.measure_minkowski_constructions
