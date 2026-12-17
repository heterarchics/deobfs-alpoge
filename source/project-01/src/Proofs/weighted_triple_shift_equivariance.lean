module

public import Proofs.sc_parameter_definitions
public import Proofs.onepoint_eval_frobenius
public import Proofs.group_action_sum_free

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space sieve_projection_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ Δ : Type}

namespace weighted_triple_approximation
section good_family_preservation
variable {m : ℕ} [NeZero m] {E₁ E₂ : product_finite_type → ZMod m}
omit [NeZero m] in
theorem shift_preserves_condition_weighted_triple_approximation {Z : product_finite_type → Δ} (h₁ : measurable_wrt E₁ Z) (h₂ : measurable_wrt E₂ Z) (s : ℤ) : measurable_wrt (linear_form_shift E₁ E₂ s) Z :=
  fun ω ω' e => by rw [linear_form_shift, linear_form_shift, h₁ ω ω' e, h₂ ω ω' e]
theorem combined_seq_pair_property (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) (s : ℤ) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (linear_form_shift E₁ E₂ s) E₂) := by
  obtain ⟨u₁, sum_problem_instance_parameters, i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s : ZMod m) * E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact indep_pair_join_finite u sum_problem_instance_parameters i'
omit [NeZero m] in
theorem shift_preserves_independence_weighted_triple_approximation_2 {Z : product_finite_type → Δ} (h : Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z) (s : ℤ) : Indep (computable_pair_computable_function_closure_5_2 (linear_form_shift E₁ E₂ s) E₂) Z :=
  indep_trans_left h (indep_pair_projection (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) s) (relation_right_projection _ _))
omit [NeZero m] in
theorem shift_additive_decomposition_weighted_triple_approximation_2 (V₁ V₂ : product_finite_type → ZMod m) (s : ℤ) : linear_form_shift (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => linear_form_shift E₁ E₂ s ω + linear_form_shift V₁ V₂ s ω := funext fun ω => by simp only [linear_form_shift]; ring
omit [NeZero m] in
theorem shift_commutes_with_action (g : equiv_relabeling_as_monodromy_matrix) (s : ℤ) : loc_rename g (linear_form_shift E₁ E₂ s) = linear_form_shift (loc_rename g E₁) (loc_rename g E₂) s := rfl
end good_family_preservation

abbrev weighted_triple_map_definition (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := step_indicator_diff_orthogonal_pair_lattice_steps W θ (morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem weighted_triple_preserves_membership {Z : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_fixed_point Z (y v)) (θ : ℝ≥0) :
    stabilizer_of_fixed_point Z (weighted_triple_map_definition θ y) := flow_preserves_membership morphism_evaluation_at_points (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) hy 6) θ
theorem weighted_triple_equivariance {Z : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_fixed_point Z (y v)) (θ : ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) :
    g • weighted_triple_map_definition θ y = weighted_triple_map_definition θ fun v => g • y v := by
  rw [flow_commutes_with_group_action_probabilistic_independence_bounds_2 g ((eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) hy 6).satisfies_loc_implies_periodic morphism_evaluation_at_points), eval_commutes_with_group_action (nat_injective_into_algebraic_closure hp)]
theorem weighted_triple_lipschitz {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (morphism_evaluation_at_points : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, stabilizer_of_fixed_point Z (y v)) (hy' : ∀ v, stabilizer_of_fixed_point Z' (y' v)) (θ : ℝ≥0) :
    dist (weighted_triple_map_definition θ y) (weighted_triple_map_definition θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (flow_is_lipschitz ((eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) hy 6).satisfies_loc_implies_periodic morphism_evaluation_at_points) ((eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) hy' 6).satisfies_loc_implies_periodic hZ') θ).trans
    (eval_lipschitz_in_z_probabilistic_independence_bounds p (nat_injective_into_algebraic_closure hp) y y' 6)
theorem weighted_triple_group_displacement_bound {Z : product_finite_type → Γ} (morphism_evaluation_at_points : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_fixed_point Z (y v)) (θ : ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) :
    dist (g • weighted_triple_map_definition θ y) (weighted_triple_map_definition θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [weighted_triple_equivariance hp morphism_evaluation_at_points hy]
  exact weighted_triple_lipschitz hp (morphism_evaluation_at_points.loc_rename g) morphism_evaluation_at_points (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem tower_step_properties [NeZero p] {n : ℕ} {lam η : ℝ} {T : bounded_computable_fn W n lam η} {j : ℕ} (hj : j < n)
    {r : (product_finite_type → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : eqv_and_measurable_structure r ∧ Le r (algebraic_zeros_property W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.lifted_G_satisfies_condition j hj, T.f_eval_valuation_le_one j hj⟩, ⟨T.S_G_is _ hj, T.g_monotone_in_gamma _ hj⟩]
end weighted_triple_approximation
open weighted_triple_approximation

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : bounded_computable_fn W n lam η}
theorem main_estimate_probabilistic_independence_bounds_2 (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (product_finite_type → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) {Z : product_finite_type → Δ} (hi : Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_fixed_point Z (y v)) (σ : equiv_relabeling_as_monodromy_matrix) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (linear_form_shift E₁ E₂ (degree_triple v)) ⊞₂ lam.toNNReal • T.G j E₂
    let Y_sum_component := step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η lam) (morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) y 6)
    let Φ := T.q j (linear_form_shift E₁ E₂ 6) ⊞₂ epsilon_bound_v2 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ Y_sum_component)) (Φ ⊞₂ Y_sum_component) ≤
      δ + 2 * √(2 * (∑ v, hermitian_norm (x v) + epsilon_bound_probabilistic_independence_bounds η lam * √(H (computable_pair_computable_function_closure_5_2 E₁ E₂))) * hermitian_norm (proj_onto_special_set Y_sum_component)) := by
  intro x Y_sum_component Φ hδ
  obtain ⟨nu, y_extension_preserves_vanishing, add⟩ := T.truncated_statement_p7 j hj r hr E₁ E₂ hE
  have h_indep_pair_bound := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have constraint_function : stabilizer_of_fixed_point E₂ (T.G j E₂) := (T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties h_indep_pair_bound
  have fx : ∀ v, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E₁ E₂) (x v) := fun v => cond_set_closed_add
    (cond_set_closed_smul (((tower_step_properties hj hr).1.eqv.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE _)).1).mono
      (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) _)) _) (cond_set_closed_smul (constraint_function.mono (relation_right_projection _ _)) _)
  obtain ⟨h_basis_ext_3, -, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE 6)
  have base_x_squared : is_nonpositive_on_special_set Φ := (norm_and_null_independent_shift iL ((T.h_eqv_measurable j hj).phi_satisfies_property _ h_basis_ext_3) ((T.h_eqv_measurable j hj).eqv.holds_operator_norm_indicator_properties h_basis_ext_3) (cond_set_closed_smul constraint_function _)).2
    (((T.S_G_is j hj.le).phi_satisfies_property _ h_indep_pair_bound).smul _)
  have move := (weighted_triple_group_displacement_bound hp (hE.1.computable_pair_computable_function_closure_5_2 hi.2.1) (y := fun v => x v ⊞₂ y v)
    (fun v => cond_set_closed_add ((fx v).mono (relation_left_projection _ _)) ((hy v).mono (relation_right_projection _ _))) (epsilon_bound_probabilistic_independence_bounds η lam) σ).trans hδ
  have of_target := flow_shift_bound_independent_case hE hi (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) fx 6) (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) hy 6) (epsilon_bound_probabilistic_independence_bounds η lam) nu (y_extension_preserves_vanishing ▸ base_x_squared)
  rw [← add Z y hi hy, y_extension_preserves_vanishing] at of_target
  set w := weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η lam) fun v => x v ⊞₂ y v
  have valuation_inequality_via_constant_substitution : dist w (Φ ⊞₂ Y_sum_component) ≤ √(2 * (∑ v, hermitian_norm (x v) + epsilon_bound_probabilistic_independence_bounds η lam * √(H (computable_pair_computable_function_closure_5_2 E₁ E₂))) * hermitian_norm (proj_onto_special_set Y_sum_component)) := by
    refine Real.le_sqrt_of_sq_le (of_target.trans ?_)
    gcongr
    exacts [sup_det_nonneg _, eval_weight_bound_by_sum p (nat_injective_into_algebraic_closure hp) x 6]
  have triangular_map := dist_triangle4 (σ • (Φ ⊞₂ Y_sum_component)) (σ • w) w (Φ ⊞₂ Y_sum_component)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ Y_sum_component) w] at triangular_map
  linarith

namespace weighted_triple_approximation
structure density_condition_good_points_density (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  log_sum_nonneg : 0 ≤ lam
  valuation_vanishes_on_aeval : 0 ≤ η
  bounds_good_regime_parameter_bounds_3 : η ≤ 1
  entropy_bound_expression : entropy_rate_condition (ZMod m) τ κ
  cross_rel : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace density_condition_good_points_density
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : density_condition_good_points_density m lam η τ κ ℓ)
include h
theorem lam_to_nnreal_coe_id : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.log_sum_nonneg
theorem eta_lam_product_formula : (epsilon_bound_probabilistic_independence_bounds η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.log_sum_nonneg (by linarith [h.bounds_good_regime_parameter_bounds_3]))
theorem eta_scaled_lambda_formula : (epsilon_bound_v2 η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.log_sum_nonneg (by linarith [h.valuation_vanishes_on_aeval]))
theorem kappa_nonneg_epsilon_bound_formulas : 0 ≤ κ := le_trans (by positivity) h.entropy_bound_expression.2
theorem le_one_plus_eta_times_lo : (epsilon_bound_v2 η lam : ℝ) ≤ 2 * lam := by rw [h.eta_scaled_lambda_formula]; nlinarith [h.log_sum_nonneg, h.bounds_good_regime_parameter_bounds_3]
theorem norm_bound_by_discriminant : (epsilon_bound_probabilistic_independence_bounds η lam : ℝ) ≤ 2 * lam := by rw [h.eta_lam_product_formula]; nlinarith [h.log_sum_nonneg, h.valuation_vanishes_on_aeval]
theorem sum_eq_three_lambda : epsilon_bound_probabilistic_independence_bounds η lam + epsilon_bound_v2 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.eta_lam_product_formula, h.eta_scaled_lambda_formula, h.lam_to_nnreal_coe_id]; ring)
end density_condition_good_points_density

variable {τ κ ℓ : ℝ} (ok : density_condition_good_points_density (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem dist_bound_with_sqrt_term {r : (product_finite_type → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : product_finite_type → ZMod (p ^ n)} (hA : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A₁ A₂)) {Z : product_finite_type → Δ} (hi : Indep (computable_pair_computable_function_closure_5_2 A₁ A₂) Z) (hD : proper_analytic_action_data D)
    (analytic_const_impl : measurable_wrt D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, stabilizer_of_fixed_point Z (c v)) (σ : equiv_relabeling_as_monodromy_matrix) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (linear_form_shift A₁ A₂ (degree_triple v)) ⊞₂ c v))
      (lam.toNNReal • r (linear_form_shift A₁ A₂ (degree_triple v)) ⊞₂ c v) ≤ δ)
    {Y_sum_component : W.M.F} (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : hermitian_norm (proj_onto_special_set Y_sum_component) ≤ π) :
    dist (σ • ((T.q j (linear_form_shift A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η lam • T.G j A₂) ⊞₂ Y_sum_component))
      ((T.q j (linear_form_shift A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η lam • T.G j A₂) ⊞₂ Y_sum_component) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst unique_derivation_implies_homogeneous_irreducibility
  have hG := T.S_G_is j hj.le
  obtain ⟨hr₁, hr₂⟩ := tower_step_properties hj hr
  have h_indep_bound_2 := (indep_pair_iff_probabilistic_independence_bounds_2.1 hA).2.1
  have weighted_derivative_combination : stabilizer_of_fixed_point Z (lam.toNNReal • T.G j D) := cond_set_closed_smul ((hG.eqv.holds_operator_norm_indicator_properties hD).mono analytic_const_impl) _
  refine (main_estimate_probabilistic_independence_bounds_2 hp hj hr hA hi (fun v => cond_set_closed_add (hc v) weighted_derivative_combination) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨h_basis_ext_3, -, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA (degree_triple v))
    rw [indep_addition_commute iL (shift_preserves_independence_weighted_triple_approximation_2 hi _) ((hr₁.phi_satisfies_property _ h_basis_ext_3).smul _) (cond_set_closed_smul (hr₁.eqv.holds_operator_norm_indicator_properties h_basis_ext_3) _) ((hG.phi_satisfies_property _ h_indep_bound_2).smul _)
      (cond_set_closed_smul (hG.eqv.holds_operator_norm_indicator_properties h_indep_bound_2) _) (hc v) weighted_derivative_combination, smul_add_2, ← smul_sup_2, smul_comm σ, flat]
    exact (boxop_contractive_right _ _ _).trans (move v)
  · have h0 := ok.log_sum_nonneg
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.cross_rel
    have approximation_step_frobenius_approximation_convergence : ∀ v : Fin 3, hermitian_norm (lam.toNNReal • r (linear_form_shift A₁ A₂ (degree_triple v)) ⊞₂ lam.toNNReal • T.G j A₂) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (equiv_map_norm_bound hr₁ hr₂ (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA (degree_triple v))).1).trans ok.cross_rel
        have h₂ := (equiv_map_norm_bound hG (T.g_monotone_in_gamma j hj.le) h_indep_bound_2).trans ok.cross_rel
        refine (norm_subadditive_sieve_projection_bounds _ _).trans ?_
        rw [gauss_valuation_smul, gauss_valuation_smul, ok.lam_to_nnreal_coe_id]
        nlinarith
    have zero_adjoined_range : √(H (computable_pair_computable_function_closure_5_2 A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.cross_rel
      rw [(indep_pair_iff_probabilistic_independence_bounds_2.1 hA).2.2.H, (indep_pair_iff_probabilistic_independence_bounds_2.1 hA).1.H, h_indep_bound_2.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => approximation_step_frobenius_approximation_convergence v
    have coefficient_true_branch := mul_le_mul ok.norm_bound_by_discriminant zero_adjoined_range (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (sup_det_nonneg _) (by positivity)

theorem main_density_estimate_weighted_triple_approximation {r : (product_finite_type → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : product_finite_type → ZMod (p ^ n)} {Z : product_finite_type → Δ} (morphism_evaluation_at_points : Loc Z) (hD : proper_analytic_action_data D) (analytic_const_impl : measurable_wrt D Z) (v_measurable_wrt_z : measurable_wrt V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, stabilizer_of_fixed_point Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, proper_analytic_action_data L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + linear_form_shift V D (degree_triple v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v) ≤ δ)
    {Y_sum_component : W.M.F} (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : hermitian_norm (proj_onto_special_set Y_sum_component) ≤ π)
    {C : product_finite_type → Γ} (hC : measurable_wrt C Z) {f : Γ → ZMod (p ^ n)} (hf : probability_x (fun ω => linear_form_shift V D 6 ω ≠ f (C ω)) ≤ τ) :
    approximate_independence_bound (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (proj_onto_config_range C Y_sum_component) := by
  have hG := T.S_G_is j hj.le
  have hq := T.h_eqv_measurable j hj
  obtain ⟨A, hA, hi⟩ := integer_module_rank_bound (ZMod (p ^ n) × ZMod (p ^ n)) morphism_evaluation_at_points
  set A₁ : product_finite_type → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : product_finite_type → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A₁ A₂) := hA
  replace hi : Indep (computable_pair_computable_function_closure_5_2 A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, h_simultaneous_shift⟩ := exists_group_element_simultaneous_shift hA hi v_measurable_wrt_z analytic_const_impl
  have h_indep_bound_2 := (indep_pair_iff_probabilistic_independence_bounds_2.1 hA).2.1
  have h_basis_ext_3 : ∀ s, proper_analytic_action_data (linear_form_shift A₁ A₂ s) := fun s => (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA s)).1
  have iL : ∀ s, Indep (linear_form_shift A₁ A₂ s) Z := fun s => indep_trans_left (shift_preserves_independence_weighted_triple_approximation_2 hi s) (relation_left_projection _ _)
  have stabilizer_fixed_points : ∀ s, loc_rename σ (linear_form_shift A₁ A₂ s) = fun ω => linear_form_shift A₁ A₂ s ω + linear_form_shift V D s ω := fun s => by rw [shift_commutes_with_action, σ₁, σ₂, shift_additive_decomposition_weighted_triple_approximation_2]
  have h_stabilizer_mem : stabilizer_of_fixed_point Z Y_sum_component := unique_derivation_implies_homogeneous_irreducibility ▸ weighted_triple_preserves_membership hp morphism_evaluation_at_points (fun v => cond_set_closed_add (hc v) (cond_set_closed_smul ((hG.eqv.holds_operator_norm_indicator_properties hD).mono analytic_const_impl) _)) _
  have main := dist_bound_with_sqrt_term ok hp hj hr hA hi hD analytic_const_impl hc σ (δ := δ) ?_ (fun v => ?_) unique_derivation_implies_homogeneous_irreducibility hπ
  rotate_left
  · rw [smul_add_2, hG.eqv σ _ h_indep_bound_2, hG.eqv σ _ hD, σ₂, stabilizer_preserves_dependent h_simultaneous_shift analytic_const_impl]
    exact T.h_le_refl j hj.le _ _ (indep_pair_join_finite h_indep_bound_2 hD (indep_trans_right (indep_trans_left hi (relation_right_projection _ _)) analytic_const_impl))
  · rw [smul_add_2, smul_comm σ, (tower_step_properties hj hr).1.eqv σ _ (h_basis_ext_3 _), stabilizer_fixed_points, hc v σ h_simultaneous_shift]
    exact move v _ (h_basis_ext_3 _) (iL _)
  rw [smul_add_2, smul_add_2, hq.eqv σ _ (h_basis_ext_3 _), stabilizer_fixed_points, smul_comm σ, hG.eqv σ _ h_indep_bound_2, σ₂, h_stabilizer_mem σ h_simultaneous_shift] at main
  have pointwise_family_implies_global : measurable_wrt (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := computable_pair_computable_function_closure_5_2 (f ∘ C) D) (combined_seq_pair_property hA 6) (shift_preserves_independence_weighted_triple_approximation_2 hi 6) (indep_pair_projection pointwise_family_implies_global analytic_const_impl)
  replace u' : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => linear_form_shift A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (computable_pair_computable_function_closure_5_2 (fun ω => linear_form_shift A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, sum_problem_instance_parameters, i₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 u'
  have threshold_power : dist (T.q j fun ω => linear_form_shift A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => linear_form_shift A₁ A₂ 6 ω + linear_form_shift V D 6 ω) ≤
      2 * lam * κ := (ok.entropy_bound_expression.dist_bound_exact hq.eqv (T.q_bounded_by_operator_norm j hj) u₁ (stabilizer_fixed_points 6 ▸ (h_basis_ext_3 6).loc_rename σ)
    ((prob_mono_modular_update_probability fun ω h (e : linear_form_shift V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.le_one_plus_eta_times_lo ok.kappa_nonneg_epsilon_bound_formulas)
  refine approx_from_dist_bound hq.eqv (projection_is_fixed_point C Y_sum_component) (h_basis_ext_3 6) (indep_trans_right (iL 6) hC) ?_
  rw [← conditional_convolution_collapse i₁₂ i' hC (hq.phi_satisfies_property _ u₁) (hq.eqv.holds_operator_norm_indicator_properties u₁) ((hG.phi_satisfies_property _ sum_problem_instance_parameters).smul (epsilon_bound_v2 η lam))
      (cond_set_closed_smul (hG.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters) _) h_stabilizer_mem,
    ← conditional_convolution_collapse (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA 6)).2.2 (shift_preserves_independence_weighted_triple_approximation_2 hi 6) hC (hq.phi_satisfies_property _ (h_basis_ext_3 6)) (hq.eqv.holds_operator_norm_indicator_properties (h_basis_ext_3 6))
      ((hG.phi_satisfies_property _ h_indep_bound_2).smul (epsilon_bound_v2 η lam)) (cond_set_closed_smul (hG.eqv.holds_operator_norm_indicator_properties h_indep_bound_2) _) h_stabilizer_mem,
    barycenter_well_defined (Z' := computable_pair_computable_function_closure_5_2 (linear_form_shift A₁ A₂ 6) C) (by main_implication_chain_3_holds_equivalence_block_matrix_properti) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (projection_lipschitz_sieve_projection_bounds _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((boxop_contractive_left _ _ _).trans (boxop_contractive_left _ _ _)).trans threshold_power) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end weighted_triple_approximation
end entropy_decomposition_determinant.probabilistic_independence_bounds
