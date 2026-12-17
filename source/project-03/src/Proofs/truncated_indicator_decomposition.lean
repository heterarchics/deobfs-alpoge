module

public import Proofs.polynomial_eval_independence
public import Proofs.swap_comparison_inequality

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {η l : ℝ}

theorem indicator_binary_probabilistic_independence_bounds_3 (η l μ : ℝ) : interval_indicator_probabilistic_independence_bounds_2 η l μ = 0 ∨ interval_indicator_probabilistic_independence_bounds_2 η l μ = 1 := by
  by_cases h : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, h]
theorem complement_is_p_admissible (η l : ℝ) : measurable_bdd_above_condition p (1 - interval_indicator_probabilistic_independence_bounds_2 η l) := (measurable_bdd_above_condition.const 1).sub_2 (satisfies_probabilistic_independence_bounds_3 (p := p) η l).1
omit [Fact p.Prime] in
theorem measurable_bdd_above_condition.computable_if_computable_function_closure_5 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : measurable_bdd_above_condition p γ) (c : Prop) [Decidable c] :
    measurable_bdd_above_condition p (if c then γ else 0) := by
  split_ifs
  exacts [h, measurable_bdd_above_condition.const 0]
private def truncated_indicator (η l : ℝ) (j i : ℕ) : ℝ → ℝ≥0 := if i < j then interval_indicator_probabilistic_independence_bounds_2 η l else 0
private def split_weight (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ * (1 - interval_indicator_probabilistic_independence_bounds_2 η l) else 0) + fun i => if i = j then γ * interval_indicator_probabilistic_independence_bounds_2 η l else 0
private theorem low_is_valid_measure (j i : ℕ) : measurable_bdd_above_condition p (truncated_indicator η l j i) := (satisfies_probabilistic_independence_bounds_3 η l).computable_if_computable_function_closure_5 _
private theorem split_weight_admissible {γ} (hγ : measurable_bdd_above_condition p γ) (j i : ℕ) : measurable_bdd_above_condition p (split_weight η l j γ i) :=
  ((hγ.mul (complement_is_p_admissible η l)).computable_if_computable_function_closure_5 _).add ((hγ.mul (satisfies_probabilistic_independence_bounds_3 η l)).computable_if_computable_function_closure_5 _)
private theorem decomposition_identity_probabilistic_independence_bounds (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) :
    piecewise_gamma_weight η l j ϱ γ = split_weight η l j γ + ϱ • truncated_indicator η l j := by
  funext i
  simp only [piecewise_gamma_weight, split_weight, truncated_indicator, Pi.add_apply, Pi.smul_apply, smul_ite, _root_.smul_zero]
  abel
private theorem zero_gamma_decomposition (j : ℕ) (ϱ : ℝ≥0) : piecewise_gamma_weight η l j ϱ 0 = ϱ • truncated_indicator η l j := by
  funext i
  simp [decomposition_identity_probabilistic_independence_bounds, split_weight]
private theorem orthogonality_product (j : ℕ) (γ : ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) : truncated_indicator η l j i μ * split_weight η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [truncated_indicator, split_weight, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [truncated_indicator, h.not_gt]
private theorem partition_of_unity_probabilistic_independence_bounds (j : ℕ) : (truncated_indicator η l j + fun i => 1 - truncated_indicator η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [truncated_indicator]
  split_ifs
  · rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with e | e <;> simp [e]
  · exact zero_le_one

variable [W.IsDense]
theorem dft_single_index_factorization {n k : ℕ} (hk : k < n) {L : product_finite_type → ZMod (p ^ n)} (hL : uniform_random_variable L) (γ : ℝ → ℝ≥0) :
    digit_weighted_sum D n (fun i => if i = k then γ else 0) L = D.dyadic_shell_filter γ (zmod_digit_extraction p k ∘ L) := by
  have := (cone_span_is_submonoid (D.dyadic_shell_filter γ (zmod_digit_extraction p k ∘ L)) 0).finsum_single_eq
    (u := fun i => D.dyadic_shell_filter (if i = k then γ else 0) (zmod_digit_extraction p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.zero_2 (hL.comp (digit_map_injective (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this

variable {j : ℕ} {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂))
private def split_function_constructor (D : dense_data_structure W) (η l : ℝ) (γ : ℝ → ℝ≥0) (E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))) (v : OnePoint (ZMod p)) :
    W.M.F := digit_weighted_sum D _ (split_weight η l j γ) (matrix_weighted_pair_combination E₁ E₂ v)
include hE

private theorem split_function_decomposition {γ} (hγ : measurable_bdd_above_condition p γ) (v) : split_function_constructor D η l γ E₁ E₂ v =
    D.dyadic_shell_filter (γ * (1 - interval_indicator_probabilistic_independence_bounds_2 η l)) (one_point_linear_combination (zmod_digit_extraction p 0 ∘ E₁) (zmod_digit_extraction p 0 ∘ E₂) v) ⊞₂
      D.dyadic_shell_filter (γ * interval_indicator_probabilistic_independence_bounds_2 η l) (one_point_linear_combination (zmod_digit_extraction p j ∘ E₁) (zmod_digit_extraction p j ∘ E₂) v) := by
  have pair_AD_satisfies := (indep_pair_iff_probabilistic_independence_bounds_2.1 (of_decomposed_pair v hE)).1
  rw [split_function_constructor, split_weight, (weighted_measure_linearity (fun _ => (hγ.mul (complement_is_p_admissible η l)).computable_if_computable_function_closure_5 _)
    (fun _ => (hγ.mul (satisfies_probabilistic_independence_bounds_3 η l)).computable_if_computable_function_closure_5 _) 0 pair_AD_satisfies).1, dft_single_index_factorization j.succ_pos pair_AD_satisfies,
    dft_single_index_factorization j.lt_succ_self pair_AD_satisfies, commutes_with_derivative_probabilistic_independence_bounds_2 _ _ _ j.succ_pos, commutes_with_derivative_probabilistic_independence_bounds_2 _ _ _ j.lt_succ_self]

private theorem split_function_binary_form (v) : lifted_convolution_mf D η l j E₁ E₂ =
    digit_weighted_sum D _ (truncated_indicator η l j) (matrix_weighted_pair_combination E₁ E₂ v) ⊞₂ digit_weighted_sum D _ (truncated_indicator η l j) (one_point_swap_projection E₁ E₂ v) := by
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  rw [convolution_decomposition_identity_probabilistic_independence_bounds v hE (low_is_valid_measure j), lifted_convolution_mf, constant_gamma_eta, weighted_measure_up_compatibility j.le_succ (fun _ => satisfies_probabilistic_independence_bounds_3 η l) h₁,
    weighted_measure_up_compatibility j.le_succ (fun _ => satisfies_probabilistic_independence_bounds_3 η l) h₂]
  rfl

private theorem existence_of_complement_with_vanishing {γ} (hγ : measurable_bdd_above_condition p γ) : ∃ V', step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (lifted_convolution_mf D η l j E₁ E₂) V' ∧
    (is_nonpositive_on_special_set (lifted_convolution_mf D η l j E₁ E₂) ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 (lifted_convolution_mf D η l j E₁ E₂)) ∧ (is_nonpositive_on_special_set V' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 V') ∧
    ∀ v, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (lifted_convolution_mf D η l j E₁ E₂) V' (split_function_constructor D η l γ E₁ E₂ v) ∧
      inner_product_form (lifted_convolution_mf D η l j E₁ E₂) (split_function_constructor D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := exists_independent_surjective Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have low := low_is_valid_measure (p := p) (η := η) (l := l) j
  have compl : ∀ i, measurable_bdd_above_condition p (1 - truncated_indicator η l j i) := fun i => (measurable_bdd_above_condition.const 1).sub_2 (low i).1
  choose 𝒦 cone_indep_bounds using fun v => filtration_exists D (pair_independent.2 (of_decomposed_pair v hE))
  have on : ∀ v, ∀ z ∈ 𝒦 v, is_nonpositive_on_special_set z ∧ B.is_pull_family z := fun v z hz => ⟨(cone_indep_bounds v).phi_satisfies_property z hz, (((cone_indep_bounds v).fix z hz).mono
    (Z' := computable_pair_computable_function_closure_5_2 E₁ E₂) fun ω ω' e => ((holds_for_pair_probabilistic_independence_bounds E₁ E₂ v).psi_bot_comap ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have half_module : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_condition p (δ i)) → ∀ v, digit_weighted_sum D _ δ E₁ ⊞₂ digit_weighted_sum D _ δ E₂ ∈ 𝒦 v :=
    fun hδ v => by
      rw [← convolution_decomposition_identity_probabilistic_independence_bounds v hE hδ]
      exact (cone_indep_bounds v).flat.box _ ((cone_indep_bounds v).pair_membership_in_k hδ).1 _ ((cone_indep_bounds v).pair_membership_in_k hδ).2
  have eval_at_point_derivation_wronskian_galois_invariance : lifted_convolution_mf D η l j E₁ E₂ = _ := (split_function_binary_form hE OnePoint.infty).trans (convolution_decomposition_identity_probabilistic_independence_bounds _ hE low)
  have range_e_mulvec_iff_fixed : ∀ v, lifted_convolution_mf D η l j E₁ E₂ ∈ 𝒦 v := fun v => eval_at_point_derivation_wronskian_galois_invariance ▸ half_module low v
  have sum : lifted_convolution_mf D η l j E₁ E₂ ⊞₂ (digit_weighted_sum D _ (fun i => 1 - truncated_indicator η l j i) E₁ ⊞₂
      digit_weighted_sum D _ (fun i => 1 - truncated_indicator η l j i) E₂) = B.top W := by
    obtain ⟨s_set, h₀⟩ := filtration_exists D (pair_independent.2 hE)
    rw [eval_at_point_derivation_wronskian_galois_invariance, h₀.flat.add_add_comm_cone (h₀.pair_membership_in_k low).1 (h₀.pair_membership_in_k low).2 (h₀.pair_membership_in_k compl).1
      (h₀.pair_membership_in_k compl).2,
      hB.top, (independent_gaussian_additivity h₁₂).1, ← weighted_measure_ones_equals_plain (D := D) h₁, ← weighted_measure_ones_equals_plain (D := D) h₂, ← partition_of_unity_probabilistic_independence_bounds (η := η) (l := l),
      (weighted_measure_linearity low compl 0 h₁).1, (weighted_measure_linearity low compl 0 h₂).1]
  obtain ⟨H_dominates_image, phi_satisfies_property, h_valid_index, step_bound_transfer⟩ := swap_sum_components (on _ _ (range_e_mulvec_iff_fixed OnePoint.infty)) (on _ _ (half_module compl OnePoint.infty)) sum
  refine ⟨_, H_dominates_image, (on _ _ (range_e_mulvec_iff_fixed OnePoint.infty)).imp_right partition_block.is_pull_family.fixes_implies_periodic, ⟨phi_satisfies_property, h_valid_index.fixes_implies_periodic⟩, fun v => ⟨?_, ?_⟩⟩
  · have substitution_preserves_property : split_function_constructor D η l γ E₁ E₂ v ∈ 𝒦 v := (cone_indep_bounds v).digit_weighted_sum (split_weight_admissible hγ j) 0
    rw [step_bound_transfer _ (on v _ substitution_preserves_property).2, ← sum, (cone_indep_bounds v).flat.add _ (range_e_mulvec_iff_fixed v) _ (half_module compl v) _ substitution_preserves_property]
  · obtain ⟨u₁, sum_problem_instance_parameters, u₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (of_decomposed_pair v hE)
    have zero : ∀ i μ, (truncated_indicator η l j i μ * split_weight η l j γ i μ : ℝ) = 0 := fun i μ => by
      exact_mod_cast orthogonality_product j γ i μ
    rw [split_function_binary_form hE v, dist_symm_normed_cone_structure, split_function_constructor, (cone_indep_bounds v).flat.add _ ((cone_indep_bounds v).pair_membership_in_k low).1 _ ((cone_indep_bounds v).pair_membership_in_k low).2 _
      ((cone_indep_bounds v).pair_membership_in_k (split_weight_admissible hγ j)).1, dist_symm_normed_cone_structure]
    refine (congrArg₂ (· + ·) (weighted_measure_linearity low (split_weight_admissible hγ j) 0 u₁).2.2 (inner_prod_independent_families u₁₂
      ((weighted_measure_well_defined (split_weight_admissible hγ j)).phi_satisfies_property _ u₁) ((weighted_measure_well_defined (split_weight_admissible hγ j)).eqv.holds_operator_norm_indicator_properties u₁)
      ((weighted_measure_well_defined low).eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters))).trans ?_
    simp [zero]

private theorem squared_norm_formula_probabilistic_independence_bounds (h : sieve_parameter_conditions p η l) : norm_from_origin (lifted_convolution_mf D η l j E₁ E₂) ^ 2 = 2 * (j * eval_option_pl_u η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have low := low_is_valid_measure (p := p) (η := η) (l := l) j
  have sq : ∀ L, uniform_random_variable L → norm_from_origin (digit_weighted_sum D (j + 1) (truncated_indicator η l j) L) ^ 2 = j * eval_option_pl_u η := fun L hL => by
    simpa [sup_value, zero_gamma_decomposition, dist_self_eq_norm_sq] using
      bilinear_form_formula_probabilistic_independence_bounds_2 (D := D) h (ϱ := 1) (bound_2 := 1) (γ := 0) (γ' := 0) (measurable_bdd_above_condition.const 0) (measurable_bdd_above_condition.const 0) hL
  rw [split_function_binary_form hE OnePoint.infty, convolution_decomposition_identity_probabilistic_independence_bounds _ hE low, norm_add_sq_x, sq _ h₁, sq _ h₂,
    inner_prod_independent_families h₁₂ ((weighted_measure_well_defined low).phi_satisfies_property _ h₁) ((weighted_measure_well_defined low).eqv.holds_operator_norm_indicator_properties h₁) ((weighted_measure_well_defined low).eqv.holds_operator_norm_indicator_properties h₂)]
  ring

private theorem integral_representation_of_split {γ} (hγ : measurable_bdd_above_condition p γ) (C : Finset (OnePoint (ZMod p))) (s) :
    map_fiber_function p C (split_function_constructor D η l γ E₁ E₂) s = weighted_convolution_mf D η l j γ C E₁ E₂ s ∧ is_nonpositive_on_special_set (weighted_convolution_mf D η l j γ C E₁ E₂ s) ∧
      norm_from_origin (weighted_convolution_mf D η l j γ C E₁ E₂ s) ^ 2 = ∫ μ, (variance_integral_representation C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (satisfies_probabilistic_independence_bounds_3 η l)
  have hC := hγ.mul (complement_is_p_admissible η l)
  have first := of_derivative_pair hE j.succ_pos
  have last := of_derivative_pair hE j.lt_succ_self
  rw [sum_congr_left (fun v _ => split_function_decomposition hE hγ v), weighted_convolution_mf]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum : γ * (1 - interval_indicator_probabilistic_independence_bounds_2 η l) + γ * interval_indicator_probabilistic_independence_bounds_2 η l = γ := funext fun μ => by
      rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with e | e <;> simp [e]
    rw [← additive_splitting_for_orthogonal_gamma D first hC C s hA fun μ => by rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with e | e <;> simp [e],
      sum_congr_left fun v _ => (D.add hC hA (indep_pair_iff_probabilistic_independence_bounds_2.1 (single_row_update_preserves_independence first v).1).1).symm, sum]
    exact ⟨rfl, polynomial_evaluation_has_property D first hγ C s, squared_integral_representation D first hγ C s⟩
  · have ind : Indep (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ E₁) (zmod_digit_extraction p 0 ∘ E₂)) (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p j ∘ E₁) (zmod_digit_extraction p j ∘ E₂)) :=
      independence_from_predicate_split (multivariate_unit_transfer (pair_independent.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have phi_satisfies_property := polynomial_evaluation_has_property D first hC C s
    have fix := polynomial_evaluation_satisfies D first hC C s
    have fix' := polynomial_evaluation_satisfies D last hA C s
    obtain ⟨vandermonde_and_nonvanishing, int, -⟩ := (variance_integral_representation C).choose_spec
    refine ⟨D.split_over_sum first ind hC C _ (fun v _ => evaluation_satisfies_probabilistic_independence_bounds_2 D last hA v) s,
      (norm_and_null_independent_shift ind phi_satisfies_property fix fix').2 (polynomial_evaluation_has_property D last hA C s), ?_⟩
    rw [norm_add_sq_x, inner_prod_independent_families ind phi_satisfies_property fix fix', squared_integral_representation D first hC, squared_integral_representation D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.measure_properties_quadratic_form_energy_orthogonality_2.1 D.measure_properties_quadratic_form_energy_orthogonality_2.2.1) (int _ hA _ D.measure_properties_quadratic_form_energy_orthogonality_2.1 D.measure_properties_quadratic_form_energy_orthogonality_2.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases indicator_binary_probabilistic_independence_bounds_3 η l μ with e | e <;> simp [e, vandermonde_and_nonvanishing]

theorem main_upper_lower_bound (h : sieve_parameter_conditions p η l) {ϱ : ℝ≥0} {γ} (hγ : measurable_bdd_above_condition p γ) {q y : modular_function_space W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (evaluation_norm_bound : ∀ L, uniform_random_variable L → witt_congruence_pair (taylor_expand_map W (j + 1) L) (q L) (sup_value D η l j ϱ γ L))
    (ny : ∀ L, uniform_random_variable L → witt_congruence_pair (taylor_expand_map W (j + 1) L) (y L) (sup_value D η l j ϱ 0 L)) (C : Finset (OnePoint (ZMod p))) (s) :
    norm_from_origin (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * eval_option_pl_u η) + ∫ μ, (variance_integral_representation C).choose μ (γ μ) ∂inverse_density_measure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * eval_option_pl_u η) + ∫ μ, (variance_integral_representation C).choose μ (γ μ) ∂inverse_density_measure p ≤
        norm_from_origin (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      witt_congruence_pair (m_f_from_family W (j + 1) ![E₁, E₂]) (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • lifted_convolution_mf D η l j E₁ E₂ ⊞₂ weighted_convolution_mf D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, is_nonpositive_on_special_set (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q y E₁ E₂) s ⊞₂ t • m_f_from_family W (j + 1) ![E₁, E₂])) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.prime_bound
  have low := low_is_valid_measure (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := exists_independent_surjective Unit (pair_independent.2 hE).1
  obtain ⟨B, hB, -⟩ := (pair_independent.2 hE).indep_exists_block ind.symm
  obtain ⟨h_dense_subspace, H_dominates_image, h_complement_2, h_complement_decomp, -, keep⟩ := free_complement_decomposition (W := W) (pair_independent.2 hE) hB
  obtain ⟨V', vanishing_poly_exists, h_product_ne_bot, complement_vanishing, step_function_cell_decomposition⟩ := existence_of_complement_with_vanishing (D := D) (η := η) (l := l) hE hγ
  obtain ⟨to_multilinear_map, phi_satisfies_property, h_integral_repr⟩ := integral_representation_of_split (D := D) (η := η) (l := l) hE hγ C s
  have of_target : ∀ v ∈ C, witt_congruence_pair (m_f_from_family W (j + 1) ![E₁, E₂]) (approximation_step_frobenius_approximation_convergence q y E₁ E₂ v)
      (split_function_constructor D η l γ E₁ E₂ v ⊞₂ ϱ • lifted_convolution_mf D η l j E₁ E₂) := fun v _ => by
    obtain ⟨u₁, sum_problem_instance_parameters, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (single_row_update_preserves_independence hE v).1
    obtain ⟨w₁, w₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (of_decomposed_pair v hE)
    obtain ⟨𝒦, cone_indep_bounds⟩ := filtration_exists D (pair_independent.2 (of_decomposed_pair v hE))
    have := convolution_bound_for_pair v hE hp (trunc_preserves_property_p hγ) (trunc_preserves_property_p (γ := 0) (measurable_bdd_above_condition.const 0)) (hq.holds_operator_norm_indicator_properties u₁) (hy.holds_operator_norm_indicator_properties sum_problem_instance_parameters)
      (evaluation_norm_bound _ u₁) (ny _ sum_problem_instance_parameters)
    rw [decomposition_identity_probabilistic_independence_bounds, zero_gamma_decomposition,
      (weighted_measure_linearity (γ' := ϱ • truncated_indicator η l j) (split_weight_admissible hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (weighted_measure_linearity low low ϱ w₁).2.1, (weighted_measure_linearity low low ϱ w₂).2.1] at this
    rwa [split_function_binary_form hE v, smul_sup_x, ← cone_indep_bounds.flat.shift_assoc (x := split_function_constructor D η l γ E₁ E₂ v) (cone_indep_bounds.pair_membership_in_k (split_weight_admissible hγ j)).1
      (cone_indep_bounds.flat.smul ϱ _ (cone_indep_bounds.pair_membership_in_k low).1) (cone_indep_bounds.flat.smul ϱ _ (cone_indep_bounds.pair_membership_in_k low).2)]
  have cone := (level_set_is_cone W.mass H_dominates_image).cone
  have eval_with_bound : ∀ v ∈ C, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (m_f_from_family W (j + 1) ![E₁, E₂]) h_dense_subspace (split_function_constructor D η l γ E₁ E₂ v ⊞₂ ϱ • lifted_convolution_mf D η l j E₁ E₂) := by
    intro v _
    have pr : ∀ i, measurable_wrt (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p i ∘ E₁) (zmod_digit_extraction p i ∘ E₂)) fun ω α => zmod_digit_extraction p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_condition p (δ i)) → ∀ v, digit_weighted_sum D _ δ (matrix_weighted_pair_combination E₁ E₂ v) ∈
        {x | step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (m_f_from_family W (j + 1) ![E₁, E₂]) h_dense_subspace x} := fun hδ v => cone.box_finset_sum fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [commutes_with_derivative_probabilistic_independence_bounds_2 _ _ _ hi]
      exact keep i hi _ ((evaluation_satisfies_probabilistic_independence_bounds_2 D (of_derivative_pair hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (split_weight_admissible hγ j) v) _ (cone.smul _ _ ?_)
    rw [split_function_binary_form hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.box_finset_sum fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).holds_operator_norm_indicator_properties ((indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1.comp (digit_map_injective (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq : map_fiber_function p C (fun v => split_function_constructor D η l γ E₁ E₂ v ⊞₂ ϱ • lifted_convolution_mf D η l j E₁ E₂) s =
      weighted_convolution_mf D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • lifted_convolution_mf D η l j E₁ E₂ := by
    rw [sum_add_constant vanishing_poly_exists fun v _ => (step_function_cell_decomposition v).1, to_multilinear_map]
  have sq : norm_from_origin (weighted_convolution_mf D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • lifted_convolution_mf D η l j E₁ E₂) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * eval_option_pl_u η) + ∫ μ, (variance_integral_representation C).choose μ (γ μ) ∂inverse_density_measure p := by
    have greedy_orthogonal_outside : inner_product_form (weighted_convolution_mf D η l j γ C E₁ E₂ s) (lifted_convolution_mf D η l j E₁ E₂) = 0 := by
      rw [← to_multilinear_map, dist_symm_normed_cone_structure, sum_distributes_over_pairing vanishing_poly_exists fun v _ => (step_function_cell_decomposition v).1]
      exact Finset.sum_eq_zero fun v _ => (step_function_cell_decomposition v).2
    rw [norm_add_sq_x, bregman_smul_right, greedy_orthogonal_outside, h_integral_repr, norm_smul_normed_cone_structure, mul_pow, squared_norm_formula_probabilistic_independence_bounds hE h, D.D_measure_eq_canonical hp]
    push_cast
    ring
  obtain ⟨le, valuation_inequality_via_constant_substitution⟩ := swap_comparison_inequality H_dominates_image C eval_with_bound of_target s
  have h_sum_relation_2 := sum_satisfies_relation H_dominates_image eval_with_bound s
  rw [eq] at le valuation_inequality_via_constant_substitution h_sum_relation_2
  rw [← sq, add2_comm (_ • _)]
  refine ⟨pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) le 2, fun ge h3 hs => ?_⟩
  have valuation_inequality_result := valuation_inequality_via_constant_substitution ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 ge) h3 hs
  refine ⟨valuation_inequality_result, valuation_inequality_result.phi_satisfies_property H_dominates_image h_sum_relation_2 (orthogonal_complement_add_preserves_norm vanishing_poly_exists h_product_ne_bot complement_vanishing phi_satisfies_property (to_multilinear_map ▸ sum_satisfies_relation vanishing_poly_exists (fun v _ => (step_function_cell_decomposition v).1) s) _).1
    fun u hu => ?_⟩
  exact (orthogonal_complement_projection_zero H_dominates_image (h_complement_2.imp_right partition_block.is_pull_family.fixes_implies_periodic) (h_complement_decomp.imp_right partition_block.is_pull_family.fixes_implies_periodic) hu).imp_right And.left

end entropy_decomposition_determinant.probabilistic_independence_bounds
