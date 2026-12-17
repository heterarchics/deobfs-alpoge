module

public import Proofs.siegel_lemma_data
public import Proofs.bilinear_form_convergence
import Proofs.norm_ratio_frobenius
import Proofs.orthogonal_pair_projection
import Proofs.step_function_structure
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.ultrafilter_valuation_limits

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
namespace exponential_dominance_and_sieve_inequality

theorem explicit_formula_main {A : adelic_structure} {d : entropy_structure A} {C : ℝ} (hG : d.auxiliary_condition_height_and_prime_bounds C) {k : ℕ} (hk : 2 ≤ k) (E : adelic_structure.bounded_matrix_family A k)
    (off : E.twisted_all_steps_in_complement (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.twisted_all_steps_in_complement (int_pair_to_rat_pair (ℓ, 1)) → A.finite_step_range_condition z' → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z' ρ →
      normed_smul_metric_space.norm_from_origin (E.ef (int_pair_to_rat_pair (0, 1))).shift_by_neg_mean ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.ef (int_pair_to_rat_pair (0, 1))) * normed_smul_metric_space.norm_from_origin (E.ef (int_pair_to_rat_pair (0, 1))).shift_by_neg_mean - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.ef (int_pair_to_rat_pair (ℓ, 1))) ((A.pl ℓ).scale_selection z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ h_witness_75 fin int => ?_⟩
  simp only [int_pair_to_rat_pair, Int.cast_zero, Int.cast_one] at h_witness_75 ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) h_witness_75 fin int
  have norm_ratio_bound_special := matrix_step_filtration_foundations.norm_ratio_bound_special A.mass E.tomatrix_step_function_data_structure hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl ℓ).sub_unit_has_trivial_valuation z' ((k : ℝ≥0)⁻¹ • E.ef (0, 1))
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at norm_ratio_bound_special
  linarith [mul_le_mul_of_nonneg_right short (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 (E.ef (0, 1)).shift_by_neg_mean)]

variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.siegel_lemma_data_witness_weighted_valuation Z α γ w k N a)

theorem fiber_non_norm {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).twisted_all_steps_in_complement (int_pair_to_rat_pair (s, 1)) := by
  refine ⟨fun e => by simpa [int_pair_to_rat_pair] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).valuation_eventually_max v (int_pair_to_rat_pair (s, 1)) = (s - N v : ℤ) := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.valuation_eventually_max, (F.E i).cast, F.degree_shifted_map, matrix_map_int_to_ring, int_pair_to_rat_pair, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)

theorem eventually_height_bound_exponential_dominance_and_sieve_inequality : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).total_rank_sum ^ 2 * Real.log (2 * (F.E i).H * (F.E i).total_rank_sum) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto ultrafilter_growth_data.ultrafilter_J_tendsto_atTop).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((distance_big_o_J_squared F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.degree_invariant_under_torsor _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).total_rank_sum : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := asymptotic_bounds_and_scaling.nat_ceil_shift_is_O_j_pow_one_tenth (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((asymptotic_bounds_and_scaling.lam_is_O_j_pow_one_tenth S).const_mul_left _) 0
    refine .of_bound' ((laplacian_range_in_sum_kernel (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).total_rank_sum)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).total_rank_sum : ℝ) = (2 * F.H * (F.E i).total_rank_sum : ℕ) := by norm_cast
    rw [F.H_eq_via_subtype, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine big_o_power_one_implies_le_power_succ (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀

theorem main_inequality_eventually (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.homogeneous_eval_membership_relation y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).ef (int_pair_to_rat_pair (0, 1))) : R.good_hypothesis fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.homogeneous_eval_membership_relation y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ef (int_pair_to_rat_pair (P i, 1))) →
      norm_from_origin x₀ ^ 2 / k - dist (S.is_unit_dilation a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * norm_from_origin x₀ ≤
        (S.var_selector (.fin P)).eval_right_branch x ((S.var_selector (.fin P)).ν (S.is_unit_dilation a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    explicit_formula_main S.hA.local_contribution hk (F.E i) (by simpa [int_pair_to_rat_pair] using fiber_non_norm F (fun v => (hN v).ne') i)
  have small := R.log_sum_bound_prime_subtype τ₀ (.of_forall nonneg) ((eventually_height_bound_exponential_dominance_and_sieve_inequality F).mono fun i hi s => (sum i s).trans hi)
  refine ((ultrafilter_growth_data.prime_sequence_limit_property small).and_2_x ultrafilter_growth_data.fin_property_is_limit).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, of_target, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (norm_from_origin x₀)) := hy₀.tendsto_evaluation_at_limit.2.1
  have distance_p1X_2L := (ramification_data_hahn_series_order_ramification.homogeneous_eval_membership_relation.tendsto_scaled_dist_to_dist (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (asymptotic_bounds_and_scaling.lam_tendsto_at_top_asymptotic_bounds_and_scaling S))
  have left := (((norm.pow 2).div_const k).sub (distance_p1X_2L.mul norm)).sub (constant_over_lam_squared_tends_zero S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (normalized_composed_bilinear_convergence hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, laplacian_range_in_sum_kernel hρ, asymptotic_bounds_and_scaling.j_at_least_one R] with i ⟨eq, hτ⟩ e e₀ h₁ left_kernel_of_one_minus_eps
  have main := law i (ℓ i) (F.shifted_argument i) (ρ i) (fiber_non_norm F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ left_kernel_of_one_minus_eps two_ne_zero
  have triangular_map := mul_le_mul_of_nonneg_right ((dist_triangle (F.shifted_argument i) (y' i) _).trans (add_le_add le_rfl (of_target i)))
    (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 (y₀ i).shift_by_neg_mean)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := normed_smul_metric_space.norm_from_origin (y₀ i).shift_by_neg_mean ^ 2 / k -
    (dist (F.shifted_argument i) (y' i) + 2) * normed_smul_metric_space.norm_from_origin (y₀ i).shift_by_neg_mean - 2) (by linarith) (by positivity))
  ring

end exponential_dominance_and_sieve_inequality
end entropy_decomposition_determinant.measure_minkowski_constructions
