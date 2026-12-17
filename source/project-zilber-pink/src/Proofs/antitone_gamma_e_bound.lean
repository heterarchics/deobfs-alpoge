module
public import Proofs.matrix_sieve_construction
public import Proofs.iterate_step_gap_bounds
public import Proofs.additive_combinatorics_sieve_15

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve

namespace iterate_step_gap_bounds

theorem antitone_omega_le_gamma_bound {γ : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : om (i + 1) ≤ fin_pred γ om i := by
  unfold fin_pred
  split_ifs with h
  · subst h
    have h1 := hom (Nat.zero_le 1)
    have h2 := le_max_right γ 0
    linarith
  · exact hom (by omega)

theorem e_bound_le_gamma_bound {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : error_bound_no_gamma e om i ≤ scaled_error_bound_gamma γ e om i := by
  have h := antitone_omega_le_gamma_bound (γ := γ) hom i
  unfold error_bound_no_gamma scaled_error_bound_gamma
  exact max_le_max (by linarith) le_rfl

theorem gamma_e_bound_antitone {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : scaled_error_bound_gamma γ e om (i + 1) ≤ scaled_error_bound_gamma γ e om i := by
  have h1 : fin_pred γ om (i + 1) = om i := by simp [fin_pred]
  have h := antitone_omega_le_gamma_bound (γ := γ) hom i
  unfold scaled_error_bound_gamma
  rw [h1]
  exact max_le_max (by linarith) le_rfl

theorem e_bound_antitone {e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : error_bound_no_gamma e om (i + 1) ≤ error_bound_no_gamma e om i := by
  have h := hom (show i ≤ i + 2 by omega)
  unfold error_bound_no_gamma
  exact max_le_max (by linarith) le_rfl

theorem gamma_e_bound_zero_after_support {γ e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : scaled_error_bound_gamma γ e om i = 0 := by
  have h1 : fin_pred γ om i = 0 := by
    have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : i ≠ 0 := by omega
    simp only [fin_pred, kernel_preservation_bounded_height_polynomials_and_eigenform_existence, ↓reduceIte]
    exact hz _ (by omega)
  unfold scaled_error_bound_gamma
  rw [h1, hz i (by omega)]
  exact max_eq_right (by linarith)

theorem e_bound_zero_after_support {e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ ≤ i) : error_bound_no_gamma e om i = 0 := by
  unfold error_bound_no_gamma
  rw [hz i hi, hz (i + 1) (by omega)]
  exact max_eq_right (by linarith)

theorem gamma_e_bound_le_C_plus_one {γ e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (hγ : γ ≤ 1) (he : 0 ≤ e) (valuation_compat_2 : 0 ≤ C) (i : ℕ) :
    scaled_error_bound_gamma γ e om i ≤ C + 1 := by
  have hp : fin_pred γ om i ≤ C + 1 := by
    unfold fin_pred
    split_ifs
    · have h1 := hC 0
      have h2 : max γ 0 ≤ 1 := max_le hγ zero_le_one
      linarith
    · have h1 := hC (i - 1)
      linarith
  have h3 := hC i
  unfold scaled_error_bound_gamma
  exact max_le (by linarith) (by linarith)

theorem e_bound_le_C_plus_one {e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (he : 0 ≤ e) (valuation_compat_2 : 0 ≤ C) (i : ℕ) :
    error_bound_no_gamma e om i ≤ C + 1 := by
  have h1 := hC i
  have h2 := hC (i + 1)
  unfold error_bound_no_gamma
  exact max_le (by linarith) (by linarith)

theorem succ_step_weighted_analytic_order_sum_bounds_2 (γ e : ℝ) (N : ℕ) : fold_list γ e (N + 1) = scaled_length γ e (fold_list γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem zero_after_support {γ e : ℝ} (he : 0 ≤ e) {r i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → fold_list γ e r j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : fold_list γ e (r + 1) i = 0 := by
  rw [succ_step_weighted_analytic_order_sum_bounds_2]
  unfold scaled_length
  rw [gamma_e_bound_zero_after_support he hz hi, e_bound_zero_after_support he hz (by omega)]
  norm_num

end iterate_step_gap_bounds

theorem coe_eq_real_version (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) : ((fold_list γ e N i μ : ℝ≥0) : ℝ) = iterate_step_gap_bounds.fold_list (γ μ) e N i :=
  Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _)

theorem fun_coe_eq_real_version (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) (μ : ℝ) :
    (fun j => ((fold_list γ e N j μ : ℝ≥0) : ℝ)) = iterate_step_gap_bounds.fold_list (γ μ) e N := by
  funext j
  exact coe_eq_real_version γ e N j μ

theorem gamma_e_bound_coe_eq_real_version (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    scaled_error_bound_gamma γ e (fold_list γ e N) = fun i μ => (iterate_step_gap_bounds.scaled_error_bound_gamma (γ μ) e (iterate_step_gap_bounds.fold_list (γ μ) e N) i).toNNReal := by
  funext i μ
  show (iterate_step_gap_bounds.scaled_error_bound_gamma (γ μ) e (fun j => ((fold_list γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [fun_coe_eq_real_version]

theorem e_bound_coe_eq_real_version (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    error_bound_no_gamma e (fold_list γ e N) = fun i μ => (iterate_step_gap_bounds.error_bound_no_gamma e (iterate_step_gap_bounds.fold_list (γ μ) e N) i).toNNReal := by
  funext i μ
  show (iterate_step_gap_bounds.error_bound_no_gamma e (fun j => ((fold_list γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [fun_coe_eq_real_version]

theorem gamma_e_bound_pointwise_coe_eq_real (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((scaled_error_bound_gamma γ e (fold_list γ e N) i μ : ℝ≥0) : ℝ) = iterate_step_gap_bounds.scaled_error_bound_gamma (γ μ) e (iterate_step_gap_bounds.fold_list (γ μ) e N) i := by
  rw [gamma_e_bound_coe_eq_real_version]
  exact Real.coe_toNNReal _ (by unfold iterate_step_gap_bounds.scaled_error_bound_gamma; exact le_max_right _ _)

theorem eval_at_mu_cast_eq (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((error_bound_no_gamma e (fold_list γ e N) i μ : ℝ≥0) : ℝ) = iterate_step_gap_bounds.error_bound_no_gamma e (iterate_step_gap_bounds.fold_list (γ μ) e N) i := by
  rw [e_bound_coe_eq_real_version]
  exact Real.coe_toNNReal _ (by unfold iterate_step_gap_bounds.error_bound_no_gamma; exact le_max_right _ _)

theorem recursive_step_average (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    (fun i μ => (scaled_error_bound_gamma γ e (fold_list γ e N) i μ + error_bound_no_gamma e (fold_list γ e N) i μ) / 2) = fold_list γ e (N + 1) := by
  funext i μ
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_add, gamma_e_bound_pointwise_coe_eq_real, eval_at_mu_cast_eq, coe_eq_real_version, iterate_step_gap_bounds.succ_step_weighted_analytic_order_sum_bounds_2]
  simp [iterate_step_gap_bounds.scaled_length]

theorem zero_base_density_concentration_iteration (γ : ℝ → ℝ) (e : ℝ) : fold_list γ e 0 = 0 := by
  funext i μ
  show (0 : ℝ).toNNReal = 0
  simp

theorem lower_bound_le_upper_bound_additive_combinatorics_sieve {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    error_bound_no_gamma e (fold_list γ e N) ≤ scaled_error_bound_gamma γ e (fold_list γ e N) := by
  intro i μ
  rw [← NNReal.coe_le_coe, gamma_e_bound_pointwise_coe_eq_real, eval_at_mu_cast_eq]
  exact iterate_step_gap_bounds.e_bound_le_gamma_bound (iterate_step_gap_bounds.antitone_in_i he N) i

theorem summable_dominated_sequence {g : ℝ → ℕ → ℝ} {n : ℕ} {C : ℝ} (hm : ∀ i, Measurable fun μ => g μ i)
    (hC : ∀ i μ, g μ i ≤ C) (ha : ∀ μ i, g μ (i + 1) ≤ g μ i) (hz : ∀ μ i, n ≤ i → g μ i = 0) :
    decreasing_truncated_sequence_prop n (fun i μ => (g μ i).toNNReal) := by
  refine ⟨fun i => (hm i).real_toNNReal, ⟨C.toNNReal, fun i μ => Real.toNNReal_le_toNNReal (hC i μ)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (ha μ i), fun i hi => ?_⟩
  funext μ
  simp [hz μ i hi]

theorem measurable_upper_bound_fn {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => iterate_step_gap_bounds.scaled_error_bound_gamma (γ μ) e (iterate_step_gap_bounds.fold_list (γ μ) e N) i := by
  have hr := fun j => iterate_step_gap_bounds.measurable_in_gamma hγ e N j
  by_cases h : i = 0
  · subst h
    simp only [iterate_step_gap_bounds.scaled_error_bound_gamma, iterate_step_gap_bounds.fin_pred, ↓reduceIte]
    exact ((((hr 0).add (hγ.max measurable_const)).add (hr 0)).div_const 2 |>.sub_const e).max measurable_const
  · simp only [iterate_step_gap_bounds.scaled_error_bound_gamma, iterate_step_gap_bounds.fin_pred, h, ↓reduceIte]
    exact ((((hr (i - 1)).add (hr i)).div_const 2).sub_const e).max measurable_const

theorem measurable_lower_bound_fn {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => iterate_step_gap_bounds.error_bound_no_gamma e (iterate_step_gap_bounds.fold_list (γ μ) e N) i := by
  have hr := fun j => iterate_step_gap_bounds.measurable_in_gamma hγ e N j
  simp only [iterate_step_gap_bounds.error_bound_no_gamma]
  exact ((((hr i).add (hr (i + 1))).div_const 2).sub_const e).max measurable_const

theorem vanishing_propagates_pointwise {γ : ℝ → ℝ} {e : ℝ} {r i₀ : ℕ} (hz : ∀ i, i₀ ≤ i → ∀ μ, fold_list γ e r i μ = 0) (μ : ℝ) :
    ∀ j, i₀ ≤ j → iterate_step_gap_bounds.fold_list (γ μ) e r j = 0 := by
  intro j hj
  rw [← coe_eq_real_version, hz j hj μ, NNReal.coe_zero]

theorem summable_upper_bound_vanishing {γ : ℝ → ℝ} (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, fold_list γ e r i μ = 0) : decreasing_truncated_sequence_prop n (scaled_error_bound_gamma γ e (fold_list γ e r)) := by
  rw [gamma_e_bound_coe_eq_real_version]
  exact summable_dominated_sequence (C := r / 4 + 1) (fun i => measurable_upper_bound_fn h_card_sum_2 e r i)
    (fun i μ => iterate_step_gap_bounds.gamma_e_bound_le_C_plus_one (fun j => iterate_step_gap_bounds.upper_bound_N4 (hγ μ) he r j) (hγ μ) he (by positivity) i)
    (fun μ i => iterate_step_gap_bounds.gamma_e_bound_antitone (iterate_step_gap_bounds.antitone_in_i he r) i)
    (fun μ i hi => iterate_step_gap_bounds.gamma_e_bound_zero_after_support he (vanishing_propagates_pointwise hz μ) (by omega))

theorem summable_lower_bound_vanishing {γ : ℝ → ℝ} (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, fold_list γ e r i μ = 0) : decreasing_truncated_sequence_prop n (error_bound_no_gamma e (fold_list γ e r)) := by
  rw [e_bound_coe_eq_real_version]
  exact summable_dominated_sequence (C := r / 4 + 1) (fun i => measurable_lower_bound_fn h_card_sum_2 e r i)
    (fun i μ => iterate_step_gap_bounds.e_bound_le_C_plus_one (fun j => iterate_step_gap_bounds.upper_bound_N4 (hγ μ) he r j) he (by positivity) i)
    (fun μ i => iterate_step_gap_bounds.e_bound_antitone (iterate_step_gap_bounds.antitone_in_i he r) i)
    (fun μ i hi => iterate_step_gap_bounds.e_bound_zero_after_support he (vanishing_propagates_pointwise hz μ) (by omega))

theorem summable_recursive_vanishing {γ : ℝ → ℝ} (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N m n : ℕ}
    (hm : m ≤ n) (hz : ∀ μ j, m ≤ j → iterate_step_gap_bounds.fold_list (γ μ) e N j = 0) : decreasing_truncated_sequence_prop n (fold_list γ e N) :=
  summable_dominated_sequence (C := N / 4) (fun i => iterate_step_gap_bounds.measurable_in_gamma h_card_sum_2 e N i)
    (fun i μ => iterate_step_gap_bounds.upper_bound_N4 (hγ μ) he N i)
    (fun μ i => iterate_step_gap_bounds.antitone_in_i he N (Nat.le_succ i)) (fun μ i hi => hz μ i (by omega))

theorem vanishing_shift_index {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) {N i₀ : ℕ}
    (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, fold_list γ e r i μ = 0) : ∀ μ j, i₀ + 1 ≤ j → iterate_step_gap_bounds.fold_list (γ μ) e N j = 0 := by
  intro μ j hj
  cases N with
  | zero => rfl
  | succ r => exact iterate_step_gap_bounds.zero_after_support he (vanishing_propagates_pointwise (hz r (by omega)) μ) hj

end additive_combinatorics_sieve
