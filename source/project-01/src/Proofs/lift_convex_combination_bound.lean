module

public import Proofs.iterative_good_step_sequence
import Proofs.modular_pair_constructions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.main_step_subset_bound
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j} [W.IsDense]

private theorem indicator_sq_eq_indicator (μ : ℝ) : (interval_indicator_probabilistic_independence_bounds_2 η l μ * interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ) = interval_indicator_probabilistic_independence_bounds_2 η l μ := by
  by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
private theorem integral_indicator_square_bound (D : dense_data_structure W) (h : sieve_parameter_conditions p η l) :
    ∫ μ, (teichmuller_product η l μ * teichmuller_product η l μ : ℝ) ∂inverse_density_measure p ≤ (η * l / 2) ^ 2 * eval_option_pl_u η := by
  have m := D.measure_properties_quadratic_form_energy_orthogonality_2
  rw [D.D_measure_eq_canonical (by have := h.prime_bound; omega)] at m
  have := m.1
  rw [← h.first_three_moments.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((satisfies_probabilistic_independence_bounds_3 η l).integrable_2 m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le, supp⟩ := h.bounds_and_support μ
  by_cases hμ : μ ∈ shift_join η l
  · simpa [interval_indicator_probabilistic_independence_bounds_2, hμ, sq] using mul_self_le_mul_self (teichmuller_product η l μ).2 le
  · simp [interval_indicator_probabilistic_independence_bounds_2, hμ, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]

variable {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l) (hG : good_basis_data D η l j G) {G' q x : reduction_structure_residue_map_module_structure W (j + 1)}
include h hG
theorem lift_convex_combination_lift_interpolation_and_zmod_reduction_2 (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • interval_indicator_probabilistic_independence_bounds_2 η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using (O.lift_at_zero h hG (1 - α)).box h hG (hG'.smul h hG α)
theorem distance_convex_combination_formula (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G') {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ 1) {E} (hE : proper_analytic_action_data E) :
    inner_product_def ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E) ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * eval_option_pl_u η := by
  have prod : ∀ μ, ((α • interval_indicator_probabilistic_independence_bounds_2 η l) μ * (α' • interval_indicator_probabilistic_independence_bounds_2 η l) μ : ℝ) = α * α' * interval_indicator_probabilistic_independence_bounds_2 η l μ := fun μ => by
    rw [← indicator_sq_eq_indicator μ]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  rw [(lift_convex_combination_lift_interpolation_and_zmod_reduction_2 h hG hG' hα).up_n_eq_low_iff h hG (lift_convex_combination_lift_interpolation_and_zmod_reduction_2 h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul, h.first_three_moments.1]
  push_cast
  ring
theorem lift_norm_bound (hq : O.Lift (lattice_structure η l) (teichmuller_product η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : proper_analytic_action_data E) :
    hermitian_norm (q E) ≤ 2 * l * √(n + 1) := by
  have hl : 0 < l := by linarith [h.sum_type_cardinality_bound]
  have hn' : (j : ℝ) ≤ n := Nat.cast_le.2 hn
  have w₀ : 0 ≤ eval_option_pl_u η := by linarith [h.le_eta.1, h.eta_pos]
  have w₁ : eval_option_pl_u η ≤ 1 := by linarith [h.le_eta.2.1, h.eta_lt_quarter]
  have R : (lattice_structure η l * lattice_structure η l : ℝ) ≤ (2 * l) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self (lattice_structure η l).2 (by rw [modular_pair_constructions.eta_l_transform_identity h]; nlinarith [h.eta_lt_quarter])
  have ψ : (η * l / 2) ^ 2 ≤ (2 * l) ^ 2 :=
    pow_le_pow_left₀ (by have := h.eta_pos; positivity) (by nlinarith [h.eta_lt_quarter]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← dist_self_eq_norm_sq, hq.up_n_eq_low_iff h hG hq hE, mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((integral_indicator_square_bound D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
theorem existence_measurable_support (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G') (hx : x = lift_one_plus G ∨ x = G') : ∃ S, MeasurableSet S ∧ shift_join η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  obtain rfl | rfl := hx
  · refine ⟨Set.univ, .univ, Set.subset_univ _, ?_⟩
    convert (O.lift_one_one_map h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨shift_join η l, measurableSet_Ioo, subset_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
theorem lift_evaluation_identity_lift_interpolation_and_zmod_reduction (hq : O.Lift (lattice_structure η l) (teichmuller_product η l) q) {S : Set ℝ} (hS : MeasurableSet S) (hA : shift_join η l ⊆ S)
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) :
    is_nonpositive_on_special_set (map_fiber_function p (small_primes_finset p) (approximation_step_frobenius_approximation_convergence x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    step_indicator_diff_orthogonal_pair_lattice_steps W (root_element η l) (map_fiber_function p (small_primes_finset p) (approximation_step_frobenius_approximation_convergence x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      approximation_step_frobenius_approximation_convergence q (fun E => lattice_structure η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.lift_factorization_property h hG hS hA hx
  refine ⟨by simpa using (hx.lift_card_bound_and_extension h hG hE _ (modular_pair_constructions.p_card_eq_three h).ge (modular_pair_constructions.six_not_in_special_set_modular_pair_constructions_2 h)).2 0, (e E₁ E₂ hE).trans ?_⟩
  rw [approximation_step_frobenius_approximation_convergence, approximation_step_frobenius_approximation_convergence, hq'.unique_2 h hG hq .rfl (single_row_update_preserves_independence hE _).1.computable_fst_computable_function_closure_5]

end entropy_decomposition_determinant.probabilistic_independence_bounds.main_step_subset_bound
