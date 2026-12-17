import Proofs.iterated_power_tower
import Proofs.spectral_sum_symmetry
import Proofs.growth_bound_lattice_tools

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds
namespace analysis_matrix_tools
open matrix_quadratic_form_bounds Finset Matrix zero_count_main.A
open zero_count_main (expressible_with_equality_constraint W list_is_alpha_good)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2)
open scoped ContDiff Real
variable {g : ℕ}

theorem block_matrix_property_preservation {X : Type} {P : (X → ℂ) → Prop} (hc : ∀ z, P fun _ => z) {S : X → valuation_ring_structure g} (hS : ∀ i j, P fun x => S x i j)
    (a a' : Fin g ⊕ Fin g) : P fun x => (fromBlocks 1 (S x) 0 1 : real_matrix g ℂ) a a' := by
  rcases a with a | a <;> rcases a' with a' | a'
  exacts [hc _, hS _ _, hc _, hc _]

theorem symmetric_function_property_preservation {X : Type} {P : (X → ℂ) → Prop} {w : X → upper_triangle_function g} (hw : ∀ p, P fun x => w x p) (i j : Fin g) :
    P fun x => sym (w x) i j := by
  obtain ⟨p, hp⟩ := sym_exists_pair i j
  simp only [hp]
  exact hw p

theorem dimension_bound_implication {b : ℕ} (hg : g + 14 ≤ b) : list_is_alpha_good b (analytic_coordinate_subalgebra g) :=
  monotonicity_of_relation_in_D ((zero_count_main.A.number_field_extension_bound_main.1 _ _ _ 0).2.2.2.2.2.2.1 (approximation_property_and_smoothness g).1).1 hg

variable {M b B : ℕ} {ν : Type} [Fintype ν] {φ : ν → upper_triangle_function g → ℂ} {ψ : upper_triangle_function g → upper_triangle_function g} {δ : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g}
  {G : upper_triangle_function g → real_matrix g ℂ} {s : upper_triangle_function g → ℂ} {T : (low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) → upper_triangle_function g} {L : List (expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g))}

theorem chain_rule_for_composed_function (domain_equiv_transfer : ContDiff ℝ ω T) (degree_valuation_equivalence : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sign_of_bool t k) t ξ • δ k (T t))
    {f : upper_triangle_function g → ℂ} {t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ} (hf : DifferentiableAt ℂ f (T t)) (j : low_rank_decomposition_circuit_complexity_encoding_3 g) :
    partial_derivative_complex j (fun t => f (T t)) t = ∑ k, partial_derivative_complex j (fun t => sign_of_bool t k) t * fderiv ℂ f (T t) (δ k (T t)) := by
  rw [partial_derivative_complex, (chain_rule_complex_real hf (domain_equiv_transfer.differentiable (by simp) t) _).2, degree_valuation_equivalence, map_sum]
  simp only [map_smul, smul_eq_mul, partial_derivative_complex]

omit [Fintype ν] in
theorem smoothness_transfer_under_map (h_degree_bound_4 : degree_bound_closure_properties_approximation_growth_bounds) (lie_algebra_padic_definitions : ∀ t, T t ∈ reduction_structure_residue_map_module_structure g) (hφ : ∀ a, re_im_in_power_of_W L 1 fun t => φ a (T t)) {f : upper_triangle_function g → ℂ} (hf : place_type_measure_minkowski_constructions φ b f) :
    re_im_in_power_of_W L b fun t => f (T t) := by
  obtain ⟨P, h1, h2⟩ := hf
  simp only [h2 _ (lie_algebra_padic_definitions _)]
  exact degree_monotonicity_analysis_matrix_tools ((h_degree_bound_4 _ L 1 b 0 0).2.2.2.1 ν _ P hφ h1) (mul_one b).le

theorem mixed_sub (unit_ball_embedding : main_conjecture_approximation_growth_bounds) (adj : list_extension_degree_bound) (h_degree_bound_4 : degree_bound_closure_properties_approximation_growth_bounds) (h : structural_conditions M b φ ψ δ G s) (hg : g + 14 ≤ b) (hB : 16 * (b * b) ≤ B)
    (domain_equiv_transfer : ContDiff ℝ ω T) (lie_algebra_padic_definitions : ∀ t, T t ∈ reduction_structure_residue_map_module_structure g ∧ T t + ψ (T t) = sign_of_bool t)
    (degree_valuation_equivalence : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sign_of_bool t k) t ξ • δ k (T t)) :
    ∃ L, (∀ u ∈ analytic_coordinate_subalgebra g, u ∈ L) ∧ (∀ a, re_im_in_power_of_W L 1 fun t => φ a (T t)) ∧ list_is_alpha_good (3 * b) L ∧ bounded_degree_property_approximation_growth_bounds L 5 B := by
  obtain ⟨L, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (h_degree_bound_4 _ (analytic_coordinate_subalgebra g) (3 * b) 0 0 0).2.2.2.2 ν fun a t => φ a (T t)
  have and_of_pred : ∀ a, ContDiff ℝ ω fun t => φ a (T t) := fun a => contDiff_composition_analytic (fun t => h.and_of_pred a _ (lie_algebra_padic_definitions t).1) domain_equiv_transfer
  have box_power : 16 * b ≤ B := by nlinarith
  have q := fun a => show ∃ q : ℕ → complex_valued_function (low_rank_decomposition_circuit_complexity_encoding_3 g), (∀ k, re_im_in_power_of_W (analytic_coordinate_subalgebra g) B (q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), q k t * φ a (T t) ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * q (k + 1) t * φ a (T t) ^ k ≠ 0 by
    obtain ⟨P, p0, p1, p2⟩ := h.alg a
    obtain ⟨R, r1, r2, ⟨k, real_inequality_convexity⟩, zmod4_eval_ring_hom⟩ := basis_enum p0 p1 (show b ≤ B by omega)
    refine adjoin_separable (fun c _ => scalar_mult_of_bounded_function c) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (fun p => Complex.exp (2 * π * Complex.I * sign_of_bool t p)) (R k))
      (fun k => degree_monotonicity_analysis_matrix_tools ((h_degree_bound_4 _ (analytic_coordinate_subalgebra g) 7 b 0 0).2.2.2.1 _ _ (R k) exponential_of_theta_bounded (r1 k)) (by omega))
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => real_inequality_convexity (main_theorem_duality e)⟩
    rw [zmod4_eval_ring_hom, ← (lie_algebra_padic_definitions t).2]
    exact p2 _ (lie_algebra_padic_definitions t).1
  choose q field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity using q
  refine ⟨L, a2, a3, a_le_t_minus_invR_times_J_with_Q (dimension_bound_implication (by omega)) fun a => ⟨fun _ => (and_of_pred a).of_le le_top, fun j => ?_⟩,
    adj _ (analytic_coordinate_subalgebra g) L 4 B ν _ q (by omega) (unit_ball_embedding _ _ B (by omega) ((family_length_bound g).trans (by nlinarith))
      (((zero_count_main.A.number_field_extension_bound_main.1 _ _ _ 0).2.2.2.2.2.2.1 (approximation_property_and_smoothness g).1).2.1 _ (by omega))) (fun u hu => (dimension_bound_implication hg u hu).1)
      (h.card.trans (by omega)) (fun a _ => (and_of_pred a).of_le le_top) field_extension_valuation_closure existence_of_t_and_pi (fun a => nonzero_locus_dense (ContDiff.sum fun k _ =>
        (contDiff_const.mul (bounded_implies_smooth_analysis_matrix_tools (approximation_property_and_smoothness g).2 (field_extension_valuation_closure a _))).mul ((and_of_pred a).pow k)) (ev_negation_identity a)) a1⟩
  rw [show partial_derivative_complex j (fun t => φ a (T t)) = _ from funext fun t => chain_rule_for_composed_function domain_equiv_transfer degree_valuation_equivalence (h.and_of_pred a _ (lie_algebra_padic_definitions t).1).differentiableAt j]
  exact finite_sum_of_bounded_functions _ fun k => degree_monotonicity_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools (lattice_extension a2 ((relation_decomposition_with_shift h_degree_bound_4 (theta_function_bounded k) (dimension_bound_implication hg)).2 j))
    (smoothness_transfer_under_map h_degree_bound_4 (fun t => (lie_algebra_padic_definitions t).1) a3 (h.orbit_set_is_closed a k))) (by omega)

def fg_implies_finite_span (g : ℕ) : derivation_on_polynomial_ring g ⊕ (Fin g × Fin g) ⊕ Fin g → expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g) :=
  Sum.elim off_diag_param (Sum.elim (fun p => nonunit_iff_has_zero p.1 p.2) fun k => e_anticommutation (k + 1))

theorem basis_vector_membership_and_bound (l : derivation_on_polynomial_ring g ⊕ (Fin g × Fin g) ⊕ Fin g) : fg_implies_finite_span g l ∈ W (analytic_coordinate_subalgebra g) ^ (g + 1) ∧ ∀ t, |fg_implies_finite_span g l t| ≤ 4 ^ g := by
  have c : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  rcases l with p | p | k
  · exact ⟨zero_count_main.A.up (by omega) (power_bound_by_prime_power (scaled_in_ideal_level_one (.inl p))), fun t => (scaled_arctan_bounded _).le.trans c⟩
  · exact ⟨zero_count_main.A.up (by omega) (power_bound_by_prime_power (in_ball p.1 p.2)), fun t => ((teichm_ller_lift t).le _ _).trans c⟩
  · exact ⟨zero_count_main.A.up (by omega) (power_bound_by_prime_power (rational_in_intermediate_field (k + 1))), fun t => (abs_of_pos (partial_product_positive _ t)).trans_le
      ((partial_product_growth_bound (Nat.zero_le _) k.2 t).trans_eq (mul_one _))⟩

theorem extended_function_space_existence (lin : matrix_extension_degree_bound) (h_degree_bound_4 : degree_bound_closure_properties_approximation_growth_bounds) (h : structural_conditions M b φ ψ δ G s) (hg : g + 14 ≤ b) (hn : not_of_pred g ≤ b) (hB : 16 * (b * b) ≤ B)
    (hB' : b ^ 8 ≤ B) (domain_equiv_transfer : ContDiff ℝ ω T) (lie_algebra_padic_definitions : ∀ t, T t ∈ reduction_structure_residue_map_module_structure g ∧ T t + ψ (T t) = sign_of_bool t)
    (degree_valuation_equivalence : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sign_of_bool t k) t ξ • δ k (T t))
    (iterated_linear_map : ∀ t ξ, perturbation_weight (T t) (fderiv ℝ T t ξ) ≤ (not_of_pred g : ℝ) ^ 7 * ∑ l, |fderiv ℝ (fg_implies_finite_span g l) t ξ|)
    (l1 : ∀ u ∈ analytic_coordinate_subalgebra g, u ∈ L) (sum_type_cardinality_bound : ∀ a, re_im_in_power_of_W L 1 fun t => φ a (T t)) (H1_pi_plus_terms_le_exp_T : list_is_alpha_good (3 * b) L) (cp_log_q_times_H1_pi_le_q_times : bounded_degree_property_approximation_growth_bounds L 5 B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ a a', re_im_in_power_of_W L' 4 fun t => G (T t) a a') ∧ list_is_alpha_good (4 * b) L' ∧ bounded_degree_property_approximation_growth_bounds L' 9 B := by
  have box_power : 16 * b ≤ B := by nlinarith
  have le_power_sum_bound : (b : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  obtain ⟨C, hC⟩ : ∃ C : upper_triangle_function g → real_matrix g ℂ, C = fun v => G v * fromBlocks 1 (-sym (v + ψ v)) 0 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) → real_matrix g ℂ, P = fun t => fromBlocks 1 (sym (sign_of_bool t)) 0 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) → real_matrix g ℂ, N = fun t => fromBlocks 1 (-sym (sign_of_bool t)) 0 1 := ⟨_, rfl⟩
  have mollified_bound : ∀ i j, bounded_degree_condition_witness_weighted_valuation (fun _ => b) fun v => C v i j := hC ▸ h.mollified_bound
  have e0 : G = fun v => C v * fromBlocks 1 (sym (v + ψ v)) 0 1 := funext fun v => by
    rw [hC, Matrix.mul_assoc, block_matrix_inverse_identity, Matrix.mul_one]
  have e1 : ∀ t, G (T t) = C (T t) * P t := fun t => by simp only [hP, ← (lie_algebra_padic_definitions t).2]; exact congrFun e0 _
  have e2 : ∀ t, C (T t) = G (T t) * N t := fun t => by simp only [hN, ← (lie_algebra_padic_definitions t).2, hC]
  have divisibility_constraints_full : ∀ i j, re_im_in_power_of_W (analytic_coordinate_subalgebra g) 3 fun t => P t i j := hP ▸ block_matrix_property_preservation (constant_function_is_bounded_analysis_matrix_tools 3) (symmetric_function_property_preservation theta_function_bounded)
  have padic_definable_families : ∀ i j, re_im_in_power_of_W (analytic_coordinate_subalgebra g) 3 fun t => N t i j := hN ▸ block_matrix_property_preservation (constant_function_is_bounded_analysis_matrix_tools 3) fun i j => negation_of_bounded_function (symmetric_function_property_preservation theta_function_bounded i j)
  have full_data_transcendence_bounded_freeness : ∀ t i j, DifferentiableAt ℂ (fun v => G v i j) (T t) := fun t i j => by
    rw [e0]
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ => (mollified_bound i k _ (lie_algebra_padic_definitions t).1).1.differentiableAt.fun_mul
      (block_matrix_property_preservation (P := fun f => DifferentiableAt ℂ f (T t)) differentiableAt_const
        (symmetric_function_property_preservation (P := fun f => DifferentiableAt ℂ f (T t)) fun p => (differentiableAt_apply p _).fun_add (h.small p _ (lie_algebra_padic_definitions t).1).1.differentiableAt) k j)
  have and_of_pred : ∀ i j, smooth_complex_function fun t => C (T t) i j := fun i j _ => (contDiff_composition_analytic (fun t => (mollified_bound i j _ (lie_algebra_padic_definitions t).1).1) domain_equiv_transfer).of_le le_top
  choose Ω one_le_I1 one_le_two_pow_nat using h.lin
  obtain ⟨O, hO⟩ : ∃ O : low_rank_decomposition_circuit_complexity_encoding_3 g → (low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) → real_matrix g ℂ, O = fun j t => P t *
    ((∑ k, partial_derivative_complex j (fun t => sign_of_bool t k) t • Ω k (T t)) * N t + of fun a a' => partial_derivative_complex j (fun t => N t a a') t) := ⟨_, rfl⟩
  have valuation_subring_def_valuation_subring_approximation_5 : ∀ j a a', re_im_in_power_of_W L (3 * b) fun t => O j t a a' := fun j a a' => by
    rw [hO]
    refine degree_monotonicity_analysis_matrix_tools (matrix_product_entry_bounded (fun a a' => lattice_extension l1 (divisibility_constraints_full a a')) (D' := 3 + b + b + 3) (fun a a' => ?_) a a') (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine sum_of_bounded_functions (matrix_product_entry_bounded (fun a a' => ?_) (fun a a' => lattice_extension l1 (padic_definable_families a a')) a a')
      (degree_monotonicity_analysis_matrix_tools (lattice_extension l1 ((relation_decomposition_with_shift h_degree_bound_4 (padic_definable_families a a') (dimension_bound_implication hg)).2 j)) (by omega))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact finite_sum_of_bounded_functions _ fun k => product_of_bounded_functions_analysis_matrix_tools (lattice_extension l1 ((relation_decomposition_with_shift h_degree_bound_4 (theta_function_bounded k) (dimension_bound_implication hg)).2 j))
      (smoothness_transfer_under_map h_degree_bound_4 (fun t => (lie_algebra_padic_definitions t).1) sum_type_cardinality_bound (one_le_I1 k a a'))
  have big_o_power : ∀ j t a a', partial_derivative_complex j (fun t => C (T t) a a') t = (C (T t) * O j t) a a' := fun j t a a' => by
    have k : (of fun a a' => fderiv ℝ (fun t => G (T t) a a') t (Pi.single j 1)) =
        G (T t) * ∑ k, partial_derivative_complex j (fun t => sign_of_bool t k) t • Ω k (T t) := Matrix.ext fun a a' => by
      refine (chain_rule_for_composed_function domain_equiv_transfer degree_valuation_equivalence (full_data_transcendence_bounded_freeness t a a') j).trans ?_
      simp only [one_le_two_pow_nat _ _ (lie_algebra_padic_definitions t).1, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hO, ← Matrix.mul_assoc, ← e1, Matrix.mul_add, ← Matrix.mul_assoc, ← k]
    simp only [e2]
    exact fderiv_matrix_product (fun a a' => (chain_rule_complex_real (full_data_transcendence_bounded_freeness t a a') (domain_equiv_transfer.differentiable (by simp) t) 0).1)
      (fun a a' => (bounded_implies_smooth_analysis_matrix_tools (approximation_property_and_smoothness g).2 (padic_definable_families a a')).differentiable (by simp) t) a a'
  choose C' c1 c2 using fun t => symplectic_inverse_bound (b := b) (Matrix.ext fun i j => sym_symm_analysis_matrix_tools (T t + ψ (T t)) j i) (h.sp _ (lie_algebra_padic_definitions t).1).1
    fun i j => (h.mollified_bound i j _ (lie_algebra_padic_definitions t).1).2.1
  obtain ⟨L', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (h_degree_bound_4 _ L (4 * b) 0 0 0).2.2.2.2 _ fun (p : _ × _) t => C (T t) p.1 p.2
  have bound_card_product_function_space := index_set_cardinality_bound g
  have index_three : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h_bound_le_threshold : (b : ℝ) ^ 8 ≤ B := by exact_mod_cast hB'
  refine ⟨L', a2, fun a a' => ?_, a_le_t_minus_invR_times_J_with_Q (monotonicity_of_relation_in_D H1_pi_plus_terms_le_exp_T (by omega)) fun p => ⟨and_of_pred _ _, fun j => ?_⟩,
    lin _ L L' 5 B _ _ (fun t => C (T t)) C' O (fg_implies_finite_span g) (by omega) (by omega) cp_log_q_times_H1_pi_le_q_times (monotonicity_of_relation_in_D H1_pi_plus_terms_le_exp_T (by omega))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) and_of_pred
      (fun j a a' => degree_monotonicity_analysis_matrix_tools (valuation_subring_def_valuation_subring_approximation_5 j a a') (by omega)) big_o_power
      (fun t => ⟨hC ▸ c1 t, fun a a' => ⟨(mollified_bound a a' _ (lie_algebra_padic_definitions t).1).2.1.trans le_power_sum_bound, (c2 t a a').trans ?_⟩⟩)
      (fun l => ⟨zero_count_main.A.up (by omega) (sub_2 l1 (basis_vector_membership_and_bound l).1), fun t => ((basis_vector_membership_and_bound l).2 t).trans ?_⟩) (fun t ξ a a' => ?_) a1⟩
  · simp only [e1]
    exact matrix_product_entry_bounded (fun a a' => a3 (a, a')) (fun a a' => lattice_extension a2 (lattice_extension l1 (divisibility_constraints_full a a'))) a a'
  · rw [show partial_derivative_complex j (fun t => C (T t) p.1 p.2) = _ from funext fun t => big_o_power j t _ _]
    exact degree_monotonicity_analysis_matrix_tools (matrix_product_entry_bounded (fun a a' => a3 (a, a')) (fun a a' => lattice_extension a2 (valuation_subring_def_valuation_subring_approximation_5 j a a')) _ _) (by omega)
  · have k : 4 * g ^ 2 * b ≤ B := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 4 ≤ b by omega)
      (Nat.pow_le_pow_left (show g ≤ b by omega) 2))) (((show _ = b ^ 4 by ring).trans_le
        (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hB')
    exact_mod_cast k
  · nlinarith [(lower_bound g).2.2.1, (Nat.cast_le (α := ℝ)).2 hn, mul_nonneg (g.cast_nonneg (α := ℝ)) (pow_pos (four_pos (α := ℝ)) g).le,
      pow_pos (four_pos (α := ℝ)) g]
  · rw [(chain_rule_complex_real (mollified_bound a a' _ (lie_algebra_padic_definitions t).1).1.differentiableAt (domain_equiv_transfer.differentiable (by simp) t) ξ).2]
    refine ((mollified_bound a a' _ (lie_algebra_padic_definitions t).1).2.2 _).trans ((mul_le_mul_of_nonneg_left (iterated_linear_map t ξ) b.cast_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.2 hn) 7) b.cast_nonneg).trans_eq (pow_succ' _ 7).symm).trans h_bound_le_threshold) (sum_nonneg fun _ _ => abs_nonneg _)

theorem bound_consequences_from_degree (h : iterated_power_tower_bounded_height_finiteness 3 (g + 8) ≤ b) : g + 14 ≤ b ∧ not_of_pred g ≤ b ∧ 16 * (b * b) ≤ E 1 b ∧ b ^ 8 ≤ E 1 b := by
  have h1 : g + 4 < 2 ^ (g + 4) := Nat.lt_two_pow_self
  have h2 : not_of_pred g ≤ b := le_trans (Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left h1.le 2).trans
    ((pow_mul 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (g + 4) * 2 ≤ 2 ^ (g + 4 + 4) by rw [pow_add 2 (g + 4)]; omega))))) h
  have h3 : growth_param_conditions b := le_trans (Nat.pow_le_pow_right two_pos (show 16 ≤ (g + 4) ^ 2 by nlinarith)) h2
  have h4 : (g + 4) ^ 2 < not_of_pred g := Nat.lt_two_pow_self
  have a : Le 0 b b := Le.le_of_le_R le_rfl
  exact ⟨by nlinarith, h2, le_one_of_le_enum h3 (Le.mul Le.le_of_le_default (a.mul a)).mono, le_one_of_le_enum h3 (a.pow Le.le_of_le_default).mono⟩

end analysis_matrix_tools
open analysis_matrix_tools

theorem main_closure_theorem (unit_ball_embedding : main_conjecture_approximation_growth_bounds) (adj : list_extension_degree_bound) (lin : matrix_extension_degree_bound) (cls : list_extension_existence) (h_degree_bound_4 : degree_bound_closure_properties_approximation_growth_bounds) : carlson_prop := by
  rintro g M b hb ⟨ν, _, φ, ψ, δ, G, s, h⟩
  obtain ⟨n1, real_combined_power_bound, degree_triple, square_cubic_bound⟩ := bound_consequences_from_degree hb
  generalize E 1 b = B at degree_triple square_cubic_bound ⊢
  have box_power : 16 * b ≤ B := by nlinarith
  obtain ⟨T, domain_equiv_transfer, lie_algebra_padic_definitions, intertwining_matrix_structure_galois_transfer_and_transition_mat, degree_valuation_equivalence, iterated_linear_map⟩ := implies_loc h.small h.dual
  obtain ⟨L₁, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := mixed_sub unit_ball_embedding adj h_degree_bound_4 h n1 degree_triple domain_equiv_transfer lie_algebra_padic_definitions degree_valuation_equivalence
  obtain ⟨L₂, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := extended_function_space_existence lin h_degree_bound_4 h n1 real_combined_power_bound degree_triple square_cubic_bound domain_equiv_transfer lie_algebra_padic_definitions degree_valuation_equivalence (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (fg_implies_finite_span g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    iterated_linear_map t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  have g2 : ∀ i j, re_im_in_power_of_W L₂ 4 fun t => (G (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (lie_algebra_padic_definitions t).1).2
  obtain ⟨L₃, d1, d2, d3, two_le_W3_two_pow_2⟩ := extend_set_with_inverse_relation adj h_degree_bound_4 (by omega) (show 4 * b ≤ B by omega)
    (degree_monotonicity_analysis_matrix_tools (determinant_bounded g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) matrix_divisibility_implies_subspace_preservation four_element_fin_vector
  obtain ⟨K, hK⟩ := cls _ L₃ 14 B (by omega) (by omega) (monotonicity_of_relation_in_D d3 (by omega)) fun κ _ _ n e S H P u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 u4 h_snd_bound =>
    (two_le_W3_two_pow_2 κ n e S H P u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 u4 h_snd_bound).trans ((zero_count_main.A.number_field_extension_bound_main.2.2 _ 14 S S).2.1 (by omega) le_rfl)
  have bound_card_product_function_space := index_set_cardinality_bound g
  refine ⟨low_rank_decomposition_circuit_complexity_encoding_3 g, inferInstance, inferInstance, L₃, K, fun t => matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym (T t), fun t => if s (T t) = 0 then 1 else s (T t),
    by rw [Fintype.card_sum]; nlinarith, hK, continuous_matrix (symmetric_function_property_preservation (P := Continuous) fun p =>
      (continuous_apply p).comp domain_equiv_transfer.continuous), fun t t' e => ?_, fun t => ⟨⟨?_, posDef_from_positive_quadratic_form ?_ fun m hm => ?_⟩, ?_⟩, intertwining_matrix_structure_galois_transfer_and_transition_mat,
    fun i j => ?_, fun c => ?_⟩
  · have e1 : T t = T t' := funext fun p => (sym_eq_v_of_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (sym_eq_v_of_le _ p.2))
    have e2 : sign_of_bool t = sign_of_bool t' := by rw [← (lie_algebra_padic_definitions t).2, ← (lie_algebra_padic_definitions t').2, e1]
    exact t_eq_t_prime_from_componentwise_agreement (fun p => by rw [← re_eq, ← re_eq, e2]) fun i j l =>
      (im_eq t ⟨(i, j), l⟩).symm.trans (e2 ▸ im_eq t' ⟨(i, j), l⟩)
  · exact Matrix.ext fun i j => sym_symm_analysis_matrix_tools _ j i
  · exact Matrix.ext fun i j => congrArg Complex.im (sym_symm_analysis_matrix_tools _ j i)
  · have theta_nonvanishing_bound : (0 : ℝ) < not_of_pred g := by linarith [(lower_bound g).2.2.2]
    exact (mul_pos_iff_of_pos_left theta_nonvanishing_bound).1 ((Finset.sum_nonneg fun i _ => mul_nonneg
      ((mul_pos_iff_of_pos_left theta_nonvanishing_bound).1    (one_pos.trans ((lie_algebra_padic_definitions t).1.1 i))).le (sq_nonneg _)).trans_lt ((lie_algebra_padic_definitions t).1.2.2.1 m hm))
  · beta_reduce
    split_ifs with e
    exacts [one_ne_zero, e]
  · have e : ∀ t, matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym (T t) i j = ((G (T t)).toBlocks₂₂.det)⁻¹ *
        ((G (T t)).toBlocks₁₂ * (G (T t)).toBlocks₂₂.adjugate) i j := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2]
    simp only [e]
    exact degree_monotonicity_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools d2 (lattice_extension d1 (matrix_product_entry_bounded (fun i j => c2 (.inl i) (.inr j)) (adjugate_entry_bounded g2) i j)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨a, k⟩ := h.rational_theta_series c
    simp only [if_neg (k _ (lie_algebra_padic_definitions _).1).1, ← (k _ (lie_algebra_padic_definitions _).1).2]
    exact degree_monotonicity_analysis_matrix_tools (lattice_extension d1 (lattice_extension c1 (a2 a))) (by omega)

end approximation_growth_bounds
