module

public import Proofs.cone_subtype_instance
public import Proofs.ultrafilter_ramsey_property
public import Proofs.subadditivity_transfer_bounds
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.prime_factor_valuation

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
namespace exponential_dominance_and_sieve_inequality
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {f : ℕ → ℝ}

theorem big_o_power_one_implies_le_power_succ {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_ge_atTop C, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem big_o_one_tenth_implies_le_linear (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have sigma_tendsto_at_top := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (ultrafilter_growth_data.ultrafilter_J_tendsto_atTop (R := R))).eventually_ge_atTop C
  filter_upwards [hC, sigma_tendsto_at_top, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem lam_squared_le_J_eventually : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.lam_bound_exp, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi left_kernel_of_one_minus_eps
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem distance_big_o_J_squared {y} (h : S.good_sequence_properties y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lam_squared_le_J_eventually S, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi left_kernel_of_one_minus_eps
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem constant_over_lam_squared_tends_zero (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (asymptotic_bounds_and_scaling.lam_tendsto_at_top_asymptotic_bounds_and_scaling S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem continuous_in_both_args (hP : (place_type_measure_minkowski_constructions.fin P).valid_encoding_structure_conditional_midpoint_protocol R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.homogeneous_eval_membership_relation y x.1) {n}
    (hn : S.admissible_sequence P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.eval_sparse_power_series (.fin P)).eval_right_branch x (S.scaled_y0 P n))) := by
  refine ((S.finite_case_property hP).tendsto_condition x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, mirror_pair_structure.prime_factors_singleton, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem normalized_composed_bilinear_convergence (hP : (place_type_measure_minkowski_constructions.fin P).valid_encoding_structure_conditional_midpoint_protocol R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.homogeneous_eval_membership_relation y x.1)
    (hy' : S.homogeneous_eval_membership_relation y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).scale_selection (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.eval_sparse_power_series (.fin P)).eval_right_branch x ((S.eval_sparse_power_series (.fin P)).ν z))) := by
  obtain ⟨build_step_result, e⟩ := (S.finite_case_property hP).homogeneous_eval_relation z y' hy'
  rw [e]
  refine (continuous_in_both_args hP hℓ hy build_step_result).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

theorem filter_relation_for_X_pairs (x z : S.X) : R.good_hypothesis fun P => S.subtype_structure_instance.subadditivity_pair (.fin P) x z := by
  have hy := S.rep_satisfies_homogeneous_polynomial_eval x
  have hy' := S.rep_satisfies_homogeneous_polynomial_eval z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', pair_snd_has_int_bound, h_one_le_rho⟩ := hy'.1.range
  have both : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (S.rep x i) (ρ i + ρ' i + 1) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (pair_snd_has_int_bound i).mono (by omega)⟩
  have small := mirror_pair_structure.eventually_small_and_dist (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [big_o_one_tenth_implies_le_linear ((hρ.add h_one_le_rho).add (asymptotic_bounds_and_scaling.const_is_O_j_pow_one_tenth R 1)), big_o_power_one_implies_le_power_succ (distance_big_o_J_squared hy.1),
      big_o_power_one_implies_le_power_succ (distance_big_o_J_squared hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((ultrafilter_growth_data.prime_sequence_limit_property small).ramsey_and ultrafilter_growth_data.fin_property_is_limit).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.finite_case_property hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((continuous_in_both_args hP eq hy hn).add (continuous_in_both_args hP eq hy' hn)).sub (constant_over_lam_squared_tends_zero S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (continuous_in_both_args (x := x ⊞ z) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi left_kernel_of_one_minus_eps
  have col := S.d.bilinear_bound_sum one_pos (hy.1.fin i) (hy'.1.fin i) (bounded_iff.2 (both i).1)
    (bounded_iff.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ left_kernel_of_one_minus_eps) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem filter_relation_for_range_K {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} (morphism_evaluation_at_points : cone_framework.good_tuple_structure_truncated_gauge_approximation R Z) :
    R.good_hypothesis fun P => S.subtype_structure_instance.sieve_construction_estimates (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have role_composition_with_sign_type := ultrafilter_growth_data.good_hypothesis.ramsey_all_set_countable count fun a _ => ultrafilter_growth_data.good_hypothesis.ramsey_all_set_countable count fun b _ =>
    filter_relation_for_X_pairs (S.K Z a) (S.K Z b)
  exact (role_composition_with_sign_type.ramsey_and ultrafilter_growth_data.fin_property_is_limit).mono fun P ⟨h, hP⟩ =>
    S.subtype_structure_instance.subadditivity_implies hP morphism_evaluation_at_points (S.subtype_structure_instance.subadditivity_dense_extension hP morphism_evaluation_at_points dense h)

end exponential_dominance_and_sieve_inequality
end entropy_decomposition_determinant.measure_minkowski_constructions
