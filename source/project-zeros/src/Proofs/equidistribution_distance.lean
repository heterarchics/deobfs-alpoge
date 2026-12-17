module

public import Proofs.pigeonhole_mod_lift
import Proofs.tower_transform_y_functional
import Proofs.tower_map_additivity
import Proofs.crt_distance_bound
import Proofs.metric_approximation_bounds
import Proofs.norm_associativity_bounds
import Proofs.shift_weight_algebra
import Proofs.product_metric_decomp
import Proofs.midpoint_distance_inequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.metric_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem independence_add_right {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) :
    uniform_random_variable fun o => (zmod_shift_add (V o).1 (V o).2, (V o).2) := by
  let e : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
    { toFun := fun a => (zmod_shift_add a.1 a.2, a.2)
      invFun := fun a => (fun α => a.1 α - ((a.2 α).val : ZMod (q α)), a.2)
      left_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [zmod_shift_add]
      right_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [zmod_shift_add] }
  exact composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid e) V hV

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
theorem invariant_under_component_swap (V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (zmod_shift_add (V o).1 (V o).2, (V o).2)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V := by
  refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · rw [h]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext ?_ h2
    funext α
    have := congrFun h1 α
    simp only [zmod_shift_add] at this
    rw [h2] at this
    exact add_right_cancel this

theorem distance_bound_main_metric_distance_bounds {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hT : sieve_condition sc)
    (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (a α)) (ζ' : ∀ α, structure_with_cell_distance_bound w sc (q' α) (a α)) (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α))
    (hζ' : ∀ α, approximation_structure_zmod_equidistribution_main (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.field_sieve_data sc (Q α) (a α))
    {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) :
    dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y (fun o => zmod_shift_add (V o).1 (V o).2) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1))
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) ≤
      √(Fintype.card σ) * sieve_decay_power sc 2 := by
  classical
  have h_mem_z : uniform_random_variable fun o => (V o).1 := (modular_pair_constructions.pair_independence_from_joint hV).1
  have h_dual_deriv_2 : uniform_random_variable fun o => zmod_shift_add (V o).1 (V o).2 := (modular_pair_constructions.pair_independence_from_joint (independence_add_right hV)).1
  have hW : uniform_random_variable fun o α => ((V o).1 α, (V o).2 α) := by
    have h := composition_preserves_property_predicate_height_bounds
      (matrix_word_data.equiv_is_valid (matrix_word_data.pi_prod_distrib (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)))) V hV
    exact h
  obtain ⟨h_indep_28, h_indep_pi_5⟩ := indep_pi_iff.mp hW
  obtain ⟨indep_pi_family, h_indep_pi_4⟩ := indep_pi_iff.mp h_mem_z
  obtain ⟨h_indep_20, -⟩ := indep_pi_iff.mp h_dual_deriv_2
  have h_kernel_bound_2 := additive_combinatorics_sieve.product_of_local_spaces w.A h_indep_pi_4 fun k => (indep_pi_family k).1
  have hA : ∀ k, stabilizer_of_coloring (fun o => ((V o).1 k, (V o).2 k)) ((ζ k).Y fun o => zmod_shift_add (V o).1 (V o).2 k) ∧
      ((ζ k).Y fun o => zmod_shift_add (V o).1 (V o).2 k).step_mean = 0 := fun k =>
    ⟨stabilizer_of_coloring.mono ((ζ k).fix _ (h_indep_20 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [zmod_shift_add, h.1, h.2],
      (ζ k).mean _ (h_indep_20 k)⟩
  have hB : ∀ k, stabilizer_of_coloring (fun o => ((V o).1 k, (V o).2 k)) ((ζ' k).Y fun o => (V o).2 k) ∧
      ((ζ' k).Y fun o => (V o).2 k).step_mean = 0 := fun k =>
    ⟨stabilizer_of_coloring.mono ((ζ' k).fix _ (modular_pair_constructions.pair_independence_from_joint (h_indep_28 k)).2.1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.2],
      (ζ' k).mean _ (modular_pair_constructions.pair_independence_from_joint (h_indep_28 k)).2.1⟩
  have hF : ∀ k, stabilizer_of_coloring (fun o => ((V o).1 k, (V o).2 k)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).1 k) ∧
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).1 k).step_mean = 0 := fun k =>
    ⟨stabilizer_of_coloring.mono (W_Z_satisfies_predicate (indep_pi_family k).1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.1],
      by simpa [approximation_data_field_sieve_construction.scaled_cycle] using (approximation_data_field_sieve_construction.scaled_cycle (w := w) (1 : ℝ≥0)).mean _ (indep_pi_family k)⟩
  have e1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have valuation_module := additive_combinatorics_sieve.product_metric_double_perturbation w.A h_indep_pi_5 _ _ hA hF (1 / 2)
  have growth_factor_expr := additive_combinatorics_sieve.product_metric_double_perturbation w.A h_indep_pi_5 _ _ hB hF (1 / 2)
  rw [e1, one_smul] at valuation_module growth_factor_expr
  simp only [one_smul] at valuation_module growth_factor_expr
  have hsq := additive_combinatorics_sieve.product_distance_squared w.A h_indep_pi_5 _ _
    (fun k => ⟨weighted_triple_approximation.indep_add_mem (hA k).1 (hF k).1, by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hA k).2, (hF k).2, add_zero]⟩)
    (fun k => ⟨weighted_triple_approximation.indep_add_mem (hB k).1 (hF k).1, by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hB k).2, (hF k).2, add_zero]⟩)
  have hk : ∀ k, dist ((ζ k).Y (fun o => zmod_shift_add (V o).1 (V o).2 k) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).1 k)
      ((ζ' k).Y (fun o => (V o).2 k) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).1 k) ≤ sieve_decay_power sc 2 := fun k =>
    spectral_character_approximation.zmod_equidistribution_main.dist_bound_crt (hq k) (hQ k) (pair_second_component k) hT (J k) (hζ k) (hζ' k) (h_indep_28 k)
  have hP : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y (fun o => zmod_shift_add (V o).1 (V o).2) ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) = span_of_finset_pairwise Finset.univ fun k =>
        (ζ k).Y (fun o => zmod_shift_add (V o).1 (V o).2 k) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).1 k := by
    rw [← valuation_module, h_kernel_bound_2]
    rfl
  have hP' : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2) ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) = span_of_finset_pairwise Finset.univ fun k =>
        (ζ' k).Y (fun o => (V o).2 k) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).1 k := by
    rw [← growth_factor_expr, h_kernel_bound_2]
    rfl
  rw [hP, hP']
  have e2 : 0 ≤ sieve_decay_power sc 2 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hs : dist (span_of_finset_pairwise Finset.univ fun k =>
        (ζ k).Y (fun o => zmod_shift_add (V o).1 (V o).2 k) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).1 k)
      (span_of_finset_pairwise Finset.univ fun k => (ζ' k).Y (fun o => (V o).2 k) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).1 k) ^ 2 ≤
      (√(Fintype.card σ) * sieve_decay_power sc 2) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ∑ _k : σ, sieve_decay_power sc 2 ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
      _ = _ := by simp [Finset.card_univ]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) e2) two_ne_zero).mp hs

theorem pointwise_and_joint_property {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) :
    (∀ α, uniform_random_variable fun o => ((V o).1 α, (V o).2 α)) ∧ mutually_independent fun α o => ((V o).1 α, (V o).2 α) := by
  have hW : uniform_random_variable fun o => (matrix_word_data.pi_prod_distrib (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (V o) :=
    composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid matrix_word_data.pi_prod_distrib) V hV
  exact (indep_pi_iff (E := fun α o => ((V o).1 α, (V o).2 α))).mp hW

theorem dist_bound_two_moduli {q₀ q_one : ℕ} [NeZero q₀] [NeZero q_one] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    {h_q : structure_with_cell_distance_bound w sc q₀ a₀} {h_cell_bound_2 : structure_with_cell_distance_bound w sc q_one a₀} (h_33 : approximation_structure_zmod_equidistribution_main h_q) (h_eq_12 : approximation_structure_zmod_equidistribution_main h_cell_bound_2)
    {Z : product_finite_type → ZMod q₀} {X : product_finite_type → ZMod q_one} (h_subset_4 : uniform_random_variable fun o => (Z o, X o))
    (hDX : uniform_random_variable fun o => (Z o + ((X o).val : ZMod q₀), X o)) :
    dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) (h_q.Y fun o => Z o + ((X o).val : ZMod q₀)) ^ 2 ≤
      dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) (h_cell_bound_2.Y X) ^ 2 + 6 / sc.T := by
  obtain ⟨h_dual_deriv_2, h_det_unit, pair_map_indep_result⟩ := modular_pair_constructions.pair_independence_from_joint hDX
  obtain ⟨-, -, h_indep_pair_15⟩ := modular_pair_constructions.pair_independence_from_joint h_subset_4
  have h_is_unit_6 : uniform_random_variable fun o => Z o + ((X o).val : ZMod q₀) := h_dual_deriv_2
  have h_circle_map_eq : uniform_random_variable X := h_det_unit
  have h_indep_sum : Indep (fun o => Z o + ((X o).val : ZMod q₀)) X := pair_map_indep_result
  have h_prob_indep_bounds : Indep X Z := Indep.symm h_indep_pair_15
  have spec_inclusion_localization : stabilizer_of_coloring (fun o => Z o + ((X o).val : ZMod q₀)) (h_q.Y fun o => Z o + ((X o).val : ZMod q₀)) :=
    h_q.fix _ h_is_unit_6
  have spec_inclusion_to_invertible_subalgebra : stabilizer_of_coloring X (h_cell_bound_2.Y X) := h_cell_bound_2.fix _ h_circle_map_eq
  have e1 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o)) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun o => Z o + ((X o).val : ZMod q₀)) X) := by
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [shifted_pair, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      simp only [Prod.mk.injEq]
      exact ⟨add_right_cancel h1, h2⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [shifted_pair, h1, h2]
  have e2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair X Z) := by
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [shifted_pair, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · simp only [Prod.mk.injEq] at h
      simp only [shifted_pair, h.1, h.2]
  have iA := (indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_indep_sum spec_inclusion_localization).1
  have identity_in_set := (indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_prob_indep_bounds spec_inclusion_to_invertible_subalgebra).1
  rw [← e1] at iA
  rw [← e2] at identity_in_set
  have norm_sup := h_33.sq_norm_eq_integral_sq _ h_is_unit_6
  have analytic_apply_shift := h_33.zmod_equidist_cond _ h_is_unit_6
  have exponential_growth_bounds_4 := h_eq_12.sq_norm_eq_integral_sq _ h_circle_map_eq
  have pB := h_eq_12.zmod_equidist_cond _ h_circle_map_eq
  rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, inner_smul_left_nnreal, inner_smul_left_nnreal, inner_symm_normed_cone_structure (kernel_quotient_path_construction _ _) (h_q.Y _),
    inner_symm_normed_cone_structure (kernel_quotient_path_construction _ _) (h_cell_bound_2.Y X), iA, identity_in_set]
  have hT : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
  have h_theta_le_bound_2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at norm_sup analytic_apply_shift exponential_growth_bounds_4 pB
  have h_one_in_sup : 0 < 1 / sc.T := by positivity
  have reduction_coordinate_height_dichotomy : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [reduction_coordinate_height_dichotomy]
  nlinarith [mul_le_mul_of_nonneg_left (show inner_product_form (h_cell_bound_2.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) -
    inner_product_form (h_q.Y fun o => Z o + ((X o).val : ZMod q₀)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => Z o + ((X o).val : ZMod q₀)) ≤
      2 * (1 / sc.T) by linarith) h_siegel_exists]

theorem dist_bound_single_modulus {q₀ q_one Q₀ : ℕ} [NeZero q₀] [NeZero q_one] [NeZero Q₀] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : sieve_condition sc) {h_cell_bound_2 : structure_with_cell_distance_bound w sc q_one a₀} (h_eq_12 : approximation_structure_zmod_equidistribution_main h_cell_bound_2)
    (hq : (q_one : ℝ) * sc.T ^ 4 ≤ q₀) (hQ : (q₀ : ℝ) * sc.T ^ 10 ≤ Q₀)
    (pair_second_component : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.field_sieve_data sc Q₀ a₀)
    {Z : product_finite_type → ZMod q₀} {X : product_finite_type → ZMod q_one} (h_subset_4 : uniform_random_variable fun o => (Z o, X o)) :
    dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) (h_cell_bound_2.Y X) ^ 2 ≤ 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) := by
  have h_det_unit : uniform_random_variable X := (modular_pair_constructions.pair_independence_from_joint h_subset_4).2.1
  have exponential_growth_bounds_4 := h_eq_12.sq_norm_eq_integral_sq X h_det_unit
  obtain ⟨E, hE, -⟩ := exists_independent_rename (ZMod Q₀) h_subset_4.1
  have hG := norm_associativity_integrability.log_bound_norm_associativity_integrability J hE
  have h_omega_tends_zero := hT.2.1
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_finite_place_log : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) ^ 2 = Real.log ((q₀ : ℝ) * q_one) := by
    rw [norm_sq_W_eq_H h_subset_4.1, uniform_random_variable.H h_subset_4, Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    rfl
  have zero_character_bounded_denominator : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have h_res_eq_zero : (0 : ℝ) < q_one := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q_one)
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have h_eq_q : (q_one : ℝ) ≤ q₀ := le_trans (le_mul_of_one_le_right h_res_eq_zero.le cumulative_implication) hq
  have h_mem_3 : (q₀ : ℝ) ≤ Q₀ := le_trans (le_mul_of_one_le_right zero_character_bounded_denominator.le t_plus_s1_ne) hQ
  have l1 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log zero_character_bounded_denominator h_mem_3).trans pair_second_component
  have choice_q_H_pi_bound : Real.log q_one ≤ Real.log q₀ := Real.log_le_log h_res_eq_zero h_eq_q
  rw [Real.log_mul zero_character_bounded_denominator.ne' h_res_eq_zero.ne'] at h_finite_place_log
  have hd : dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) (h_cell_bound_2.Y X) ≤
      norm_from_origin (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) + norm_from_origin (h_cell_bound_2.Y X) := by
    have := dist_triangle (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) 0 (h_cell_bound_2.Y X)
    rwa [dist_comm _ (0 : w.A.M.F), metric_approximation_bounds.dist_zero_eq_norm_metric_approximation_bounds, metric_approximation_bounds.dist_zero_eq_norm_metric_approximation_bounds] at this
  rw [norm_smul_nnreal] at hd
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
  have h_theta_le_bound_2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at exponential_growth_bounds_4
  have h_one_in_sup : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
  have n0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) := by
    rw [← metric_approximation_bounds.dist_zero_eq_norm_metric_approximation_bounds]; exact dist_nonneg
  have n1 : 0 ≤ norm_from_origin (h_cell_bound_2.Y X) := by
    rw [← metric_approximation_bounds.dist_zero_eq_norm_metric_approximation_bounds]; exact dist_nonneg
  have d0 := dist_nonneg (x := θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) (y := h_cell_bound_2.Y X)
  have coeff_bound_6 : ((θ : ℝ) * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o)))) ^ 2 ≤
      2 * sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_pow]
    have : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))))]
  nlinarith [sq_nonneg ((θ : ℝ) * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (Z o, X o))) - norm_from_origin (h_cell_bound_2.Y X))]

theorem dist_bound_product_moduli {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (a α)) (ζ' : ∀ α, structure_with_cell_distance_bound w sc (q' α) (a α)) (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α))
    (hζ' : ∀ α, approximation_structure_zmod_equidistribution_main (ζ' α)) {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) :
    dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y (fun o => zmod_shift_add (V o).1 (V o).2)) ≤
      dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2)) +
        √(6 * Fintype.card σ / sc.T) := by
  classical
  obtain ⟨four_k_eq, h_ae_linear⟩ := pointwise_and_joint_property hV
  obtain ⟨h_intro_var_32, -⟩ := pointwise_and_joint_property (independence_add_right hV)
  have h_height_bound_17 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V =
      span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [additive_combinatorics_sieve.product_of_local_spaces w.A h_ae_linear (fun α => (four_k_eq α).1)]
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have h_tendsto_sum : θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V =
      span_of_finset_pairwise Finset.univ fun α => θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [h_height_bound_17, additive_combinatorics_sieve.scalar_mul_sum_commutes]
  have hx : ∀ α, stabilizer_of_coloring (fun o => ((V o).1 α, (V o).2 α))
      (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α))).step_mean = 0 :=
    fun α => ⟨(approximation_data_field_sieve_construction.scaled_cycle (w := w) θ).fix _ (four_k_eq α), (approximation_data_field_sieve_construction.scaled_cycle (w := w) θ).mean _ (four_k_eq α)⟩
  have hB : ∀ α, stabilizer_of_coloring (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).step_mean = 0 := by
    intro α
    have hX' : uniform_random_variable fun o => (V o).2 α := (modular_pair_constructions.pair_independence_from_joint (four_k_eq α)).2.1
    refine ⟨stabilizer_of_coloring.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have d_a_param := additive_combinatorics_sieve.product_distance_squared w.A h_ae_linear _ _ hx hB
  have theta_in_nonunits : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2) =
      span_of_finset_pairwise Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  have hA : ∀ α, stabilizer_of_coloring (fun o => ((V o).1 α, (V o).2 α)) ((ζ α).Y fun o => zmod_shift_add (V o).1 (V o).2 α) ∧
      ((ζ α).Y fun o => zmod_shift_add (V o).1 (V o).2 α).step_mean = 0 := by
    intro α
    have hD' : uniform_random_variable fun o => zmod_shift_add (V o).1 (V o).2 α := (modular_pair_constructions.pair_independence_from_joint (h_intro_var_32 α)).1
    refine ⟨stabilizer_of_coloring.mono ((ζ α).fix _ hD') (fun ω ω' h => ?_), (ζ α).mean _ hD'⟩
    simp only [Prod.mk.injEq] at h
    simp only [zmod_shift_add, h.1, h.2]
  have dA := additive_combinatorics_sieve.product_distance_squared w.A h_ae_linear _ _ hx hA
  have shift_span_pair_third : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y (fun o => zmod_shift_add (V o).1 (V o).2) =
      span_of_finset_pairwise Finset.univ fun α => (ζ α).Y fun o => zmod_shift_add (V o).1 (V o).2 α := rfl
  rw [shift_span_pair_third, theta_in_nonunits, h_tendsto_sum]
  have hsum : (∑ α, dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α)))
      ((ζ α).Y fun o => zmod_shift_add (V o).1 (V o).2 α) ^ 2) ≤
      (∑ α, dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α))) ((ζ' α).Y fun o => (V o).2 α) ^ 2) +
        Fintype.card σ * (6 / sc.T) := by
    calc _ ≤ ∑ α, (dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α)))
          ((ζ' α).Y fun o => (V o).2 α) ^ 2 + 6 / sc.T) :=
          Finset.sum_le_sum fun α _ => dist_bound_two_moduli hθ (hζ α) (hζ' α) (four_k_eq α) (h_intro_var_32 α)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← dA, ← d_a_param] at hsum
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have hs0 : 0 ≤ 6 * (Fintype.card σ : ℝ) / sc.T := by positivity
  have hs := Real.sq_sqrt hs0
  have hsn := Real.sqrt_nonneg (6 * (Fintype.card σ : ℝ) / sc.T)
  have e : (Fintype.card σ : ℝ) * (6 / sc.T) = 6 * (Fintype.card σ : ℝ) / sc.T := by ring
  rw [e] at hsum
  nlinarith [dist_nonneg (x := span_of_finset_pairwise Finset.univ fun α => θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α)))
      (y := span_of_finset_pairwise Finset.univ fun α => (ζ α).Y fun o => zmod_shift_add (V o).1 (V o).2 α),
    dist_nonneg (x := span_of_finset_pairwise Finset.univ fun α => θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α)))
      (y := span_of_finset_pairwise Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α)]

theorem dist_bound_product_uniform {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : sieve_condition sc) (ζ' : ∀ α, structure_with_cell_distance_bound w sc (q' α) (a α)) (hζ' : ∀ α, approximation_structure_zmod_equidistribution_main (ζ' α))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.field_sieve_data sc (Q α) (a α))
    {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) :
    dist (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2)) ≤
      √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
  classical
  obtain ⟨four_k_eq, h_ae_linear⟩ := pointwise_and_joint_property hV
  obtain ⟨h_intro_var_32, -⟩ := pointwise_and_joint_property (independence_add_right hV)
  have h_height_bound_17 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V =
      span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [additive_combinatorics_sieve.product_of_local_spaces w.A h_ae_linear (fun α => (four_k_eq α).1)]
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have h_tendsto_sum : θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V =
      span_of_finset_pairwise Finset.univ fun α => θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [h_height_bound_17, additive_combinatorics_sieve.scalar_mul_sum_commutes]
  have hx : ∀ α, stabilizer_of_coloring (fun o => ((V o).1 α, (V o).2 α))
      (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ((V o).1 α, (V o).2 α))).step_mean = 0 :=
    fun α => ⟨(approximation_data_field_sieve_construction.scaled_cycle (w := w) θ).fix _ (four_k_eq α), (approximation_data_field_sieve_construction.scaled_cycle (w := w) θ).mean _ (four_k_eq α)⟩
  have hB : ∀ α, stabilizer_of_coloring (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).step_mean = 0 := by
    intro α
    have hX' : uniform_random_variable fun o => (V o).2 α := (modular_pair_constructions.pair_independence_from_joint (four_k_eq α)).2.1
    refine ⟨stabilizer_of_coloring.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have d_a_param := additive_combinatorics_sieve.product_distance_squared w.A h_ae_linear _ _ hx hB
  have theta_in_nonunits : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2) =
      span_of_finset_pairwise Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  rw [theta_in_nonunits, h_tendsto_sum, ← Real.sqrt_sq dist_nonneg, d_a_param]
  apply Real.sqrt_le_sqrt
  calc _ ≤ ∑ _α : σ, 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => dist_bound_single_modulus hθ hT (hζ' α) (hq α) (hQ α) (pair_second_component α) (J α) (four_k_eq α)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end spectral_character_approximation.metric_distance_bounds
