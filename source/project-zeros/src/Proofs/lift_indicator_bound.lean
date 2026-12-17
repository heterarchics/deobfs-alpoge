module

public import Proofs.lift_extension_structure
import Proofs.product_mmf_pairing
import Proofs.scalar_mult_order_preserving
import Proofs.pairing_smul_equiv_lift
import Proofs.convex_lift_interpolation
import Proofs.zmod_reduction_lift
import Proofs.modular_pair_constructions
import all Proofs.digit_weighted_lifts

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {η l η' l' : ℝ} {j : ℕ}
  [W.IsDense] {G G' : modular_function_space W j} {O : valuation_lift_structure D η l G} {O' : valuation_lift_structure D η' l' G'}

private theorem lift_indicator_smul (O : valuation_lift_structure D η l G) (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l)
    (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • lift_one_plus G E := by
  simpa [Pi.smul_def] using (O.lift_one_one h hG).smul h hG c

private theorem bounds_and_positivity (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') (sub : shift_join η' l' ⊆ shift_join η l) {μ : ℝ}
    (hμ : 1 ≤ μ) : min_gap_nnreal η' l' μ ≤ (upper_bound_nnreal η' l' • interval_indicator_probabilistic_independence_bounds_3 η l) μ := by
  by_cases hA : μ ∈ shift_join η l
  · simp only [Pi.smul_apply, interval_indicator_probabilistic_independence_bounds_3, Set.indicator_of_mem hA, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (by linarith))
  · simp [nonpos_iff_eq_zero.1 (not_lt.1 fun e => hA (sub ((h'.bounds_and_positivity μ).2.1 e)))]

omit [Fact p.Prime] in
private theorem l_toNNReal_le (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : l.toNNReal ≤ upper_bound_nnreal η l :=
  Real.toNNReal_le_toNNReal (by rw [hi_expand]; nlinarith [h.eta_pos, h.sum_le_sqrt_bound])

variable (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  (hG' : good_function_structure_probabilistic_independence_bounds D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem iterate_shift_by_k (O : valuation_lift_structure D η l G) {q' : modular_function_space W (j + 1)}
    (hq' : O'.Lift (upper_bound_nnreal η' l') (min_gap_nnreal η' l') q') : ∃ q, O.Lift (upper_bound_nnreal η' l') (min_gap_nnreal η' l') q ∧ Le q' q := by
  set c := l'.toNNReal
  have hx := lift_indicator_smul O h hG c
  have hx' := lift_indicator_smul O' h' hG' c
  have y := (O.lift_zero_scalar h hG c).output_satisfies
  have y' := (O'.lift_zero_scalar h' hG' c).output_satisfies
  have r := (O.lift_zero_scalar h hG (upper_bound_nnreal η' l')).output_satisfies
  have r' := (O'.lift_zero_scalar h' hG' (upper_bound_nnreal η' l')).output_satisfies
  obtain ⟨q, hq, discriminant_coeff⟩ := lift_existence_with_pairing_identity O h hG h' .univ (Set.subset_univ _) hx
  refine ⟨q, hq, distance_inequality_implies_order hq'.output_satisfies r' hq.output_satisfies.eqv r (rho_K_lower_bound
    (fun v => eqv_preserved_under_construction hx'.output_satisfies.eqv y'.eqv v) (fun v => eqv_preserved_under_construction hx.output_satisfies.eqv y.eqv v)
    (fun E E' hE => ?_) (fun E => preserved_under_construction_product_mmf_pairing_3 hq'.output_satisfies r' _) (fun E => preserved_under_construction_product_mmf_pairing_3 hq.output_satisfies r _)
    (fun E => lift_reduction_interpolation.lift_indicator_equality h' hG' hq' .univ (Set.subset_univ _) hx'
      (E₁ := fun ω => (E ω).1))
    (fun E => discriminant_coeff (fun ω => (E ω).1) (fun ω => (E ω).2)) fun v => le_monotone_under_construction hx'.output_satisfies y' hx.output_satisfies.eqv
      y.eqv ((transform_preserves_le hG'.output_satisfies.eqv (hG'.eval_le_constant_bound h') hG.output_satisfies.eqv le).smul c)
      ((lift_reduction_interpolation.monotonicity_of_up_lift j.le_succ le).smul c) v)⟩
  exact hx'.lift_independent_sum_split h' hG' (E₁ := fun ω => (E ω).1) hE.fst_2 _ hE.indep_2 _
    (fun v _ => (eqv_preserved_under_construction hx.output_satisfies.eqv y.eqv v).span_implies hE.snd) _

theorem le_G1 (sub : shift_join η' l' ⊆ shift_join η l) {G₁ galois_group_eq q q' : modular_function_space W (j + 1)}
    (hG₁ : good_function_structure_probabilistic_independence_bounds D η l (j + 1) G₁) (step : lift_extension_condition D η l G G₁ q) (step_backward_equals_lower_level_set : lift_extension_condition D η' l' G' galois_group_eq q') :
    Le galois_group_eq G₁ := by
  obtain ⟨O, open_set_exists, -, -⟩ := step
  obtain ⟨O', -, hq', h_one_le_rho_2⟩ := step_backward_equals_lower_level_set
  set c := l'.toNNReal
  have hl : 0 < l' := by linarith [h'.sum_le_sqrt_bound]
  obtain ⟨q₂, hq₂, le₂⟩ := iterate_shift_by_k h h' hG hG' le O hq'
  have top := open_set_exists.smul h hG (upper_bound_nnreal η' l')
  have below : Le q' fun E => upper_bound_nnreal η' l' • G₁ E := le₂.trans hq'.output_satisfies.eqv hq₂.output_satisfies top.output_satisfies.eqv
    (hq₂.mono h hG top (mul_one _).ge fun μ hμ => bounds_and_positivity h' sub hμ.1)
  set ρ : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) ^ 2
  have one_le : ∀ n, 1 ≤ ρ n := fun n => one_le_pow₀ le_add_self
  have reindex_valuation : ∀ n, Le (meet_ladder W c fun E => ρ n • q' E) fun E => c • G₁ E := fun n => by
    have hy := scalar_mult_preserves_equidistribution hG₁.output_satisfies (ρ n * upper_bound_nnreal η' l')
    have hc : c ≤ ρ n * upper_bound_nnreal η' l' := (l_toNNReal_le h').trans (le_mul_of_one_le_left' (one_le n))
    have eq := fun E (hE : uniform_random_variable E) => hG₁.truncation_of_scaled_function h hc hE
    refine le_congr_right_x (order_preserved_under_scaling (scalar_mult_preserves_equidistribution hq'.output_satisfies _) hy c
      (O'.lift_with_scaled_bound h' hG' hq' (one_le n)).output_satisfies
      ⟨transformed_map_is_equiv hy.eqv c, fun E hE => (eq E hE).symm ▸ (scalar_mult_preserves_equidistribution hG₁.output_satisfies c).apply_satisfies E hE⟩ ?_) eq
    simpa only [smul_smul] using below.smul (ρ n)
  refine le_cancel_smul (Real.toNNReal_pos.2 hl).ne' (almost_leq_limit reindex_valuation fun L hL => ?_)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (g := fun n : ℕ => l' * (1 / ((n : ℝ) + 1))) (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul l'))
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
    ((h_one_le_rho_2 _ (one_le n) L hL).trans_eq ?_)
  push_cast [ρ]
  field_simp

end entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
