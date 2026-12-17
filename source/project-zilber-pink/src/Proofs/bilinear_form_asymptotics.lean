module
public import Proofs.cone_subtype_instance
public import Proofs.ramsey_ultrafilter_properties
public import Proofs.subadditive_theta_bounds
import Proofs.asymptotic_big_o_bounds
import Proofs.prime_factorization_bounds

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
namespace exponential_dominance_and_sieve_inequality
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {f : ℕ → ℝ}

theorem big_O_power_implies_eventual_bound {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, (R.left_kernel_of_one_minus_eps.mono_left R.hU).eventually_ge_atTop (max C 1)] with i hi left_kernel_of_one_minus_eps
  have h0 : 0 ≤ R.J i := le_trans zero_le_one ((le_max_right _ _).trans left_kernel_of_one_minus_eps)
  rw [Real.norm_of_nonneg (pow_nonneg h0 n)] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ n := hi
    _ ≤ R.J i * R.J i ^ n := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans left_kernel_of_one_minus_eps) (pow_nonneg h0 n)
    _ = R.J i ^ (n + 1) := by ring

theorem S_cubed_plus_one_le_T_pow_c (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have tower_one_lower_bound := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
    (R.left_kernel_of_one_minus_eps.mono_left R.hU)).eventually_ge_atTop C
  filter_upwards [hC, asymptotic_bounds_and_scaling.j_at_least_one R, tower_one_lower_bound] with i hi left_kernel_of_one_minus_eps hC'
  have hp : 0 ≤ R.J i ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hp] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ (1 / 10 : ℝ) := hi
    _ ≤ R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hC' hp
    _ = R.J i := by
      rw [← Real.rpow_add (by linarith)]
      norm_num

theorem lam_sq_bounded_by_J : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.lambda_bounded_by_D, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi left_kernel_of_one_minus_eps
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    _ ≤ R.J i :=
      (Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

variable {S} in
theorem derivative_big_O_squared {y} (h : S.good_sequence_properties y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lam_sq_bounded_by_J S, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi left_kernel_of_one_minus_eps
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith)), Real.norm_of_nonneg (sq_nonneg _), sq (R.J i)]
  exact mul_le_mul_of_nonneg_right hi (by linarith)

theorem constant_over_lam_squared_tends_to_zero (c : ℝ) :
    Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (asymptotic_bounds_and_scaling.lam_tendsto_atTop_asymptotic_bounds_and_scaling S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem continuous_eval_right_branch_continuity (hP : (transcendental_witness.fin P).base_change_data R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.structure_lt_m y x.1) {n}
    (hn : S.is_bounded_nondegenerate P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin P)).eval_right_branch x (S.scaled_y0 P n))) := by
  refine ((S.finite_case_property hP).tendsto_condition x y n hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  have nonvanishing_log_representation : Real.log ((ℓ i : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, mirror_pair_structure.prime_factors_of_prime, Finset.sum_singleton]
  exact mul_div_mul_left _ _ nonvanishing_log_representation

theorem cross_normalized_bilinear_form_convergence (hP : (transcendental_witness.fin P).base_change_data R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.structure_lt_m y x.1)
    (hy' : S.structure_lt_m y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).nonunit_iff_valuation_lt_one (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin P)).eval_right_branch x ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin P)).ν z))) := by
  obtain ⟨hn, hν⟩ := (S.finite_case_property hP).homogeneous_eval_relation z y' hy'
  rw [hν]
  refine (continuous_eval_right_branch_continuity hP hℓ hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  simp only [hi, Nat.Prime.factorization_self (ℓ i).2, Nat.cast_one, one_smul]

private theorem extend_rank_function {y y' : ℕ → S.A.M.F} (h : S.good_sequence_properties y) (h' : S.good_sequence_properties y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ S.A.finite_step_range_condition (y' i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, scaled_ker_projection, hρ⟩ := h.range
  obtain ⟨ρ', option_extension, h_one_le_rho_2⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [S_cubed_plus_one_le_T_pow_c ((hρ.add h_one_le_rho_2).add (asymptotic_bounds_and_scaling.constant_big_o_J_pow_one_tenth R 1)),
    big_O_power_implies_eventual_bound (derivative_big_O_squared h), big_O_power_implies_eventual_bound (derivative_big_O_squared h')] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (scaled_ker_projection i).mono (by omega), (option_extension i).mono (by omega), by omega,
    by exact_mod_cast hi, hD, hD'⟩

theorem relation_holds_for_all_parameters (x z : S.X) : R.good_hypothesis fun P => S.choose_bounded_ideal_data.subadditivity_pair (.fin P) x z := by
  have hy := S.rep_satisfies_relation x
  have hy' := S.rep_satisfies_relation z
  have height_product_bound_height_invariance_and_dependence := (mirror_pair_structure.structure_lt_m.box hy hy').1
  obtain ⟨ρ, hρ⟩ := extend_rank_function hy.1 hy'.1
  refine ((ultrafilter_growth_data.ramsey_prime_sequence (mirror_pair_structure.addition_approximation_bound hρ)).tower_le_prod ultrafilter_growth_data.fin_property_is_limit).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ => ?_
  intro p
  obtain ⟨n, hn, rfl⟩ := (S.finite_case_property hP).surj p
  have Z_satisfies_relation := hℓ.mono fun i hi => hi.1
  have lim := ((continuous_eval_right_branch_continuity hP Z_satisfies_relation hy hn).add (continuous_eval_right_branch_continuity hP Z_satisfies_relation hy' hn)).sub (constant_over_lam_squared_tends_to_zero S 1)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (continuous_eval_right_branch_continuity (x := x ⊞ z) hP Z_satisfies_relation height_product_bound_height_invariance_and_dependence hn) ?_
  filter_upwards [hℓ, hρ, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi hr left_kernel_of_one_minus_eps
  obtain ⟨-, hc, -⟩ := hi
  obtain ⟨successor_x, h_exists_3, ly, h_triple_obtain, -⟩ := hr
  have key := S.d.bilinear_form_subadditivity_height_and_prime_bounds one_pos successor_x h_exists_3 (bounded_at_one_iff.2 ly) (bounded_at_one_iff.2 h_triple_obtain) (ℓ i)
    (n i (ℓ i)) (hn.1 i (ℓ i))
  have one := hc.trans (div_le_one_of_le₀ (one_le_pow₀ left_kernel_of_one_minus_eps) (sq_nonneg _))
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem range_image_under_fin_map {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} (one_point_weighted_sum_probabilistic_independence_bounds : cone_framework.compatible_family_truncated_gauge_approximation R Z) :
    R.good_hypothesis fun P => S.choose_bounded_ideal_data.sieve_construction_estimates (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, h_continuous_4, h_poly_ideal⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have rule_pair_list : R.good_hypothesis fun P => ∀ q ∈ T ×ˢ T, S.choose_bounded_ideal_data.subadditivity_pair (.fin P) (S.K Z q.1) (S.K Z q.2) :=
    ultrafilter_growth_data.good_hypothesis.ramsey_countable_set_all (h_continuous_4.prod h_continuous_4) fun q _ => relation_holds_for_all_parameters (S.K Z q.1) (S.K Z q.2)
  refine (rule_pair_list.tower_le_prod ultrafilter_growth_data.fin_property_is_limit).mono fun P ⟨h, hP⟩ => ?_
  exact cone_framework.pairwise_implies_range_property S.choose_bounded_ideal_data hP one_point_weighted_sum_probabilistic_independence_bounds
    (cone_framework.dense_pairwise_relation_extension S.choose_bounded_ideal_data hP one_point_weighted_sum_probabilistic_independence_bounds h_poly_ideal fun a ha b hb => h (a, b) ⟨ha, hb⟩)

end exponential_dominance_and_sieve_inequality
end entropy_decomposition_determinant.measure_minkowski_constructions
