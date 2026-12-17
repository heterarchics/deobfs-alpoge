module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.weight_predicate_preservation
public import Proofs.ratio_step_bound
public import Proofs.normalized_level_bound
public import Proofs.zmod_carry_cardinality
public import Proofs.crt_error_comparison
public import Proofs.pairing_convexity_zmod
public import Proofs.free_lattice_independence
public import Proofs.independence_measure_action
public import Proofs.truncation_sup_step_bound
public import Proofs.finite_sum_convex_fubini
public import Proofs.rational_approximation_construction
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

def main_approximation_property_main_approximation_error_bound : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q₁' : ℕ} [NeZero q] [NeZero q₁] [NeZero q₁'] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e : ℝ} {Θ z h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ →
    ∀ s : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e,
    main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ →
    Real.log q ≤ z → (q₁' : ℝ) * sc.T ^ c ≤ q₁ → zc ≤ Real.log q₁' →
    Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤ S →
    ∀ h_approx_struct : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁' ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_approx_struct x)) →
      Le zmod_shift_add (lift_scaled_box (β := β) s.y) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (h_approx_struct x).toapproximation_data_field_sieve_construction)
        ((2 * δ₁ + C * zmod_equidistribution_main.sieve_decay_power sc 8 + C * (ceiling_step_count β r + 1) * (e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S)) *
          Real.sqrt (Fintype.card (integral_section_main Φ β r)))

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem coefficient_bounded_by_one_main_approximation_error_bound {β : ℝ} {r : ℕ} (l : Fin (ceiling_step_count β r + 1)) : normalized_level_factor β r l ≤ 1 := by
  unfold normalized_level_factor total_step_count
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private theorem le_sqrt_scaling {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q]
    [NeZero q] {ξ : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => Q)}
    {y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)} {δ : ℝ} (hδ : 0 ≤ δ) (h : Le zmod_shift_add ξ y δ) :
    Le zmod_shift_add (lift_scaled_box (β := β) ξ) (lift_scaled_box (β := β) y) (δ * Real.sqrt (ceiling_step_count β r + 1)) := by
  have hl : ∀ l : Fin (ceiling_step_count β r + 1), Le zmod_shift_add (ξ.smul (normalized_level_factor β r l)) (y.smul (normalized_level_factor β r l)) δ := by
    intro l
    refine matrix_word_data.le_monotone_in_delta (matrix_word_data.smul_le_mono h _) ?_
    have h1 : ((normalized_level_factor β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast coefficient_bounded_by_one_main_approximation_error_bound l
    have h0 : (0 : ℝ) ≤ normalized_level_factor β r l := (normalized_level_factor β r l).2
    nlinarith
  have hc := matrix_word_data.le_equiv_reindex (matrix_word_data.le_map_index (matrix_word_data.le_pi_root_sum_square hl)
    (matrix_word_data.equiv_is_valid (box_index_equiv (Φ := Φ) (β := β) (r := r) q))) (box_index_equiv (Φ := Φ) (β := β) (r := r) Q)
  refine matrix_word_data.le_monotone_in_delta hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf

private theorem smul_preserves_zero_distance {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ} [NeZero Q]
    (F : Φ × Fin (r + 1) → approximation_data_field_sieve_construction w (ZMod Q)) :
    corner_distance_structure (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x F)) (approximation_data_field_sieve_construction.iInf_mem_x fun x : integral_section_main Φ β r => (F x.1).smul (normalized_level_factor β r x.2)) 0 := by
  classical
  intro X hX
  have exponent_bound_2 : ∀ x : integral_section_main Φ β r, uniform_random_variable fun o => X o x := fun x =>
    independent_projection_additive_combinatorics_sieve (q := fun _ => Q) (X := fun x o => X o x) hX x
  have hind : mutually_independent fun (x : integral_section_main Φ β r) (o : product_finite_type) => X o x := (indep_pi_iff.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hind
    (x := fun x : integral_section_main Φ β r => normalized_level_factor β r x.2 • (F x.1).Y fun o => X o x) fun x =>
      ⟨zero_norm_implies_special_property (((F x.1).smul (normalized_level_factor β r x.2)).mean _ (exponent_bound_2 x)),
        ((F x.1).smul (normalized_level_factor β r x.2)).fix _ (exponent_bound_2 x)⟩
  have heq : (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X =
      (approximation_data_field_sieve_construction.iInf_mem_x fun x : integral_section_main Φ β r => (F x.1).smul (normalized_level_factor β r x.2)).Y X := by
    show span_of_finset_pairwise Finset.univ (fun l => normalized_level_factor β r l • span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
      span_of_finset_pairwise Finset.univ fun x : integral_section_main Φ β r => normalized_level_factor β r x.2 • (F x.1).Y fun o => X o x
    rw [finite_sum_fubini hK _ hmem]
    simp only [smul_sum_commute]
  rw [heq, dist_self]

private theorem distance_symmetric_main_approximation_error_bound {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ} (h : corner_distance_structure y y' e) :
    corner_distance_structure y' y e := fun X hX => (dist_comm _ _).trans_le (h X hX)

private theorem scalar_mul_commutes_with_sup_step (P : grid_function_type) (c : ℝ≥0) (h η : ℝ) :
    grid_function_type.iterative_join (fun j k => c * P j k) h η = c • P.iterative_join h η := by
  funext j μ
  simp only [grid_function_type.iterative_join, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem scaling_preserves_main_approximation_error_bound {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) :
    grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => c * P j k) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (h1 k hab) (by positivity)
  · calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [h3 j k hj]
  · exact h4 j k fun h0 => kernel_nonzero_2 (by simp [h0])

private theorem main_comparison_lemma {c₀ : ℕ}
    (hcc : ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a b : ℕ → ℝ → ℝ≥0},
      (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.field_sieve_data sc Q a)
      (_J' : w.field_sieve_data sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_approx_cond_5 : w.field_sieve_data sc Q₂ a) {ζ : structure_with_cell_distance_bound w sc q a}
      {ζ' : structure_with_cell_distance_bound w sc q' b}, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ → zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ' →
      (q' : ℝ) * sc.T ^ c₀ ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → zmod_equidistribution_main.sieve_condition sc →
      Le (zmod_equidistribution_main.zmod_add_from_other_mod q q') ζ.toapproximation_data_field_sieve_construction ζ'.toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 2))
    {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {h η lo U zc : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    (hS : canonical_submodule_pair.zeta_root_condition w sc h η m k₀ k₁ lo U zc) {P polynomial_growth_closure : grid_function_type} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (hPb : polynomial_growth_closure.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁)
    {c : ℝ≥0} (hc : c ≤ 1) (hle : ∀ j k, c * P j k ≤ polynomial_growth_closure j k)
    {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    (h_witness_70 : zc ≤ Real.log q) (tail_in_u : Real.log q ≤ U) (hlo : lo ≤ Real.log Q) (h_transpose_mul_inv : Q ≤ Q₂)
    (h_log_upper_bound : Real.log Q₂ ≤ U) (hUT : U ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : (q' : ℝ) * sc.T ^ c₀ ≤ q) (h_mem_3 : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (w_theta_transform : structure_with_cell_distance_bound w sc q (P.iterative_join h η)) (diophantine_homogeneity : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main w_theta_transform)
    (h_cell_bound_b : structure_with_cell_distance_bound w sc q' (polynomial_growth_closure.iterative_join h η)) (h_transitive : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_bound_b) :
    Le (zmod_equidistribution_main.zmod_add_from_other_mod q q') (w_theta_transform.toapproximation_data_field_sieve_construction.smul c) h_cell_bound_b.toapproximation_data_field_sieve_construction (5 * zmod_equidistribution_main.sieve_decay_power sc 2) := by
  have hPc : grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => c * P j k) m k₀ k₁ := scaling_preserves_main_approximation_error_bound hP hc
  have p_eq_maximal_ideal : grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) m k₀ k₁ := product_sum_tower_bounds.averaged_truncation_preserves_property hP hPc
  have eval2_homogeneous_scaling_compatible_embedding_lifting : grid_function_type.iterative_join (fun j k => c * P j k) h η = c • P.iterative_join h η := scalar_mul_commutes_with_sup_step P c h η
  have aeval_homogeneous_scaling_span_integrality_transcendence : grid_function_type.iterative_join (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) h η =
      (1 / 2 : ℝ≥0) • (P.iterative_join h η + c • P.iterative_join h η) := by
    rw [product_sum_tower_bounds.midpoint_linear P (fun j k => c * P j k), eval2_homogeneous_scaling_compatible_embedding_lifting]
  have q_pos_3 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have hQQ' : (Q : ℝ) ≤ Q₂ := by exact_mod_cast h_transpose_mul_inv
  have h_pow_le_5 : Real.log Q ≤ U := (Real.log_le_log q_pos_3 hQQ').trans h_log_upper_bound
  have h_inv_sq_pos : lo ≤ Real.log Q₂ := hlo.trans (Real.log_le_log q_pos_3 hQQ')
  obtain ⟨torsion_character_quotient_representation⟩ := (hS P hP).1 Q hlo h_pow_le_5
  obtain ⟨six_condition_conjunction_structure⟩ := (hS polynomial_growth_closure hPb).1 Q hlo h_pow_le_5
  have hs_apply := (hS _ hPc).1 Q hlo h_pow_le_5
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at hs_apply
  obtain ⟨witness_x⟩ := hs_apply
  have h_compat_4 := (hS _ hPc).1 Q₂ h_inv_sq_pos h_log_upper_bound
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at h_compat_4
  obtain ⟨J₂⟩ := h_compat_4
  have h_in_restrict_support := (hS _ p_eq_maximal_ideal).1 Q hlo h_pow_le_5
  rw [aeval_homogeneous_scaling_span_integrality_transcendence] at h_in_restrict_support
  obtain ⟨lie_exp_nilpotent_decomposition⟩ := h_in_restrict_support
  have hs_apply_result := (hS _ hPc).2 q h_witness_70 tail_in_u
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at hs_apply_result
  obtain ⟨h_cauchy_bound, hca⟩ := hs_apply_result
  have h_zeta_pow := (hS _ p_eq_maximal_ideal).2 q h_witness_70 tail_in_u
  rw [aeval_homogeneous_scaling_span_integrality_transcendence] at h_zeta_pow
  obtain ⟨h_cell_distance_bound_2, hm⟩ := h_zeta_pow
  have pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_pow_le_5.trans hUT
  have h_q2_ne_q : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_upper_bound.trans hUT
  have hn := zmod_equidistribution_main.convex_combination_bound_zmod_equidistribution_main c h_mem_3 pair_second_component hT torsion_character_quotient_representation witness_x lie_exp_nilpotent_decomposition hm diophantine_homogeneity hca
  have hab : ∀ j μ, (c • P.iterative_join h η) j μ ≤ polynomial_growth_closure.iterative_join h η j μ := by
    intro j μ
    simp only [grid_function_type.iterative_join, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact hle _ _
    · simp
  have hl := hcc hab witness_x six_condition_conjunction_structure J₂ hca h_transitive hq' h_mem_3 hQ₂ h_q2_ne_q pair_second_component hT
  refine matrix_word_data.le_monotone_in_delta (matrix_word_data.le_approximate_triangle hl (distance_symmetric_main_approximation_error_bound hn)) ?_
  have h_t_pos_2 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have he : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg h_t_pos_2.le _
  have hc' : ((c : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith

private theorem monotonicity_of_sqrt_three_tau_power {τ τ' S : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (hS : 0 ≤ S) :
    additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h τ S ≤ additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h τ' S := by
  unfold additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h
  apply Real.sqrt_le_sqrt
  have h1 := Real.rpow_le_rpow h0 h (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h2 := mul_le_mul_of_nonneg_right h hS
  linarith

private theorem empty_type_le_zero {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q] [NeZero q']
    (hE : ¬ Nonempty (integral_section_main Φ β r)) (ξ : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q))
    (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q')) {δ : ℝ} (hδ : 0 ≤ δ) : Le zmod_shift_add ξ y δ := by
  have fiber_product_construction : ∀ (a : canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q) (d : canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q'),
      zmod_shift_add a d = a := fun a d => funext fun x => (hE ⟨x⟩).elim
  refine ⟨fun d => ?_, fun A X _ => ?_⟩
  · have hf : (fun a => zmod_shift_add a d) = id := funext fun a => fiber_product_construction a d
    rw [hf]; exact Function.bijective_id
  · have hf : (fun o => zmod_shift_add (A o) (X o)) = A := funext fun o => fiber_product_construction _ _
    rw [hf, dist_self]
    exact hδ

private theorem bijective_2 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zmod_shift_add a d := by
  have hf : (fun a : (∀ α, ZMod (Q α)) => zmod_shift_add a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) :=
    rfl
  rw [hf]; exact (Equiv.addRight _).bijective

private theorem exists_intermediate_moduli {T lo : ℝ} (hT : 1 ≤ T) (q₁ : ℕ) [NeZero q₁] :
    ∃ Q Q₂ : ℕ, NeZero Q ∧ NeZero Q₂ ∧ Q ≤ Q₂ ∧ (q₁ : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      lo ≤ Real.log Q ∧ Real.log Q₂ ≤ Real.log q₁ + max 0 lo + 20 * Real.log T + 2 := by
  have h_t_pos_2 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
  have h_u_exists : 0 ≤ Real.log T := Real.log_nonneg hT
  have hx₁ : 0 ≤ max 0 lo + 10 * Real.log T := add_nonneg (le_max_left _ _) (by positivity)
  obtain ⟨N₁, hN₁, h_bound_128, h_log_bound_165⟩ := product_sum_tower_bounds.exp_log_nat_bound hx₁
  obtain ⟨N₂, hN₂, exp_log_bound, h_log_bound_100⟩ := product_sum_tower_bounds.exp_log_nat_bound (x := 10 * Real.log T) (by positivity)
  have hq₁ : (1 : ℝ) ≤ q₁ := Nat.one_le_cast.2 (NeZero.pos q₁)
  have hN₁' : (1 : ℝ) ≤ N₁ := Nat.one_le_cast.2 hN₁
  have hN₂' : (1 : ℝ) ≤ N₂ := Nat.one_le_cast.2 hN₂
  have t_plus_s1_ne : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have h_approx_condition : T ^ 10 ≤ (N₁ : ℝ) := by
    rw [← t_plus_s1_ne]
    exact (Real.exp_le_exp.2 (by linarith [le_max_left 0 lo])).trans h_bound_128
  have h_prob_indep_bound_5 : T ^ 10 ≤ (N₂ : ℝ) := by rw [← t_plus_s1_ne]; exact exp_log_bound
  have hl₁ : max 0 lo + 10 * Real.log T ≤ Real.log N₁ := by
    rw [← Real.log_exp (max 0 lo + 10 * Real.log T)]
    exact Real.log_le_log (Real.exp_pos _) h_bound_128
  refine ⟨q₁ * N₁, q₁ * N₁ * N₂, ⟨Nat.mul_ne_zero (NeZero.ne q₁) (by omega)⟩,
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q₁) (by omega)) (by omega)⟩,
    Nat.le_mul_of_pos_right _ (by omega), ?_, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left h_approx_condition (by positivity)
  · push_cast
    exact mul_le_mul_of_nonneg_left h_prob_indep_bound_5 (by positivity)
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have := Real.log_nonneg hq₁
    linarith [le_max_right 0 lo]
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith

theorem main_theorem_main_approximation_error_bound : main_approximation_property_main_approximation_error_bound := by
  obtain ⟨c₀, hcc⟩ := zmod_equidistribution_main.crt_error_comparison.main_le_comparison
  refine ⟨c₀ + 4, 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q₁' _ _ _ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e Θ z h_real_value US zc hN s hR hqz h_in_weight_le coeff_complex_height_bound
    hS h_approx_struct h_zeta_in_k
  have hT := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_t_pos_2 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_log_abs_norm : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le h_t_pos_2]
    have h3 := Real.exp_one_lt_d9
    have h5 : (3 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
    linarith
  have e2_intertwining : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg h_t_pos_2.le _
  have tail_sum_monotone : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hS0 : 0 ≤ S := by
    refine le_trans (Real.log_nonneg ?_) hS
    rw [Finset.prod_const]
    exact one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos q))
  have transition_matrix_existence : 0 ≤ additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S := by unfold additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h; exact Real.sqrt_nonneg _
  have hbase : 0 ≤ 2 * δ₁ + 10 * zmod_equidistribution_main.sieve_decay_power sc 8 +
      10 * (ceiling_step_count β r + 1) * (e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S) := by
    have := hR.delta_nonneg_3; have := hR.error_nonnegativity; have := hR.lam_nonneg
    have : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg h_t_pos_2.le _
    positivity
  by_cases hNe : Nonempty (integral_section_main Φ β r)
  swap
  · exact empty_type_le_zero (w := w) (Φ := Φ) (β := β) (r := r) (q := q) (q' := q₁') hNe (lift_scaled_box (β := β) s.y)
      (approximation_data_field_sieve_construction.iInf_mem_x fun x => (h_approx_struct x).toapproximation_data_field_sieve_construction) (mul_nonneg hbase (Real.sqrt_nonneg _))
  have hM1 : (1 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := by exact_mod_cast Fintype.card_pos
  have hA1 : 1 ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := Real.one_le_sqrt.2 hM1
  have h_q1_pos : (0 : ℝ) < q₁ := Nat.cast_pos.2 (NeZero.pos q₁)
  have h_q1_pos_4 : (0 : ℝ) < q₁' := Nat.cast_pos.2 (NeZero.pos q₁')
  have h_continuous_3 : (1 : ℝ) ≤ sc.T ^ (c₀ + 4) := one_le_pow₀ analytic_approx
  have h_q1_leq_q1 : (q₁' : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_right h_q1_pos_4.le h_continuous_3) h_in_weight_le
  have h_q1_le_q_3 : (q₁ : ℝ) ≤ q :=
    le_trans (le_mul_of_one_le_right h_q1_pos.le (one_le_pow₀ analytic_approx)) s.q1_t_pow_le_q
  have h_log_coeff_bound : zc ≤ Real.log q₁ := coeff_complex_height_bound.trans (Real.log_le_log h_q1_pos_4 h_q1_leq_q1)
  have log_q_le_z_2 : Real.log q₁ ≤ z := (Real.log_le_log h_q1_pos h_q1_le_q_3).trans hqz
  have h_rpow_nonneg_2 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg h_t_pos_2.le _
  have h_u_at_least_100 := hR.U_at_least_100; have h_16 := hR.u_upper_bound
  have h_log_bound_162 : Real.log q₁ ≤ US := by linarith
  have hq₀ : (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) h_q1_pos_4.le) h_in_weight_le
  obtain ⟨Q, Q₂, h_log_height_nonneg_2, h_q2_pos, h_transpose_mul_inv, h_mem_3, hQ₂, hlo, h_inter_mod⟩ := exists_intermediate_moduli (lo := h_real_value) analytic_approx q₁
  have h_log_upper_bound : Real.log Q₂ ≤ US := by
    have := max_le h_rpow_nonneg_2 hR.bound_by_t_pow
    linarith
  have hcell : ∀ α : Φ × Fin (r + 1), ∃ ζ : structure_with_cell_distance_bound w sc q₁ ((sieve_construction_estimates.op_a r η k₀ α.2).iterative_join h η),
      zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := fun α => (hR.theorem_sieve_with_prime_q0 _ (ratio_term_properties.indexed_property_holds hN α.2)).2 q₁ h_log_coeff_bound h_log_bound_162
  choose h_height_fn h_rank_bound_2 using hcell
  have h₁ := le_sqrt_scaling (β := β) (mul_nonneg hR.delta_nonneg_3 (Real.sqrt_nonneg _)) (s.upper h_height_fn h_rank_bound_2)
  have hx : ∀ x : integral_section_main Φ β r, Le (zmod_equidistribution_main.zmod_add_from_other_mod q₁ q₁') ((h_height_fn x.1).toapproximation_data_field_sieve_construction.smul (normalized_level_factor β r x.2))
      (h_approx_struct x).toapproximation_data_field_sieve_construction (5 * zmod_equidistribution_main.sieve_decay_power sc 2) := fun x =>
    main_comparison_lemma hcc hT hR.theorem_sieve_with_prime_q0 (ratio_term_properties.indexed_property_holds hN x.1.2) (predicate_preservation_via_alternate_construction hN x.1.2 (Nat.lt_succ_iff.1 x.2.2))
      (coefficient_bounded_by_one_main_approximation_error_bound x.2) (fun j k => product_lower_bound_by_construction hN x.1.2 x.2 j k) h_log_coeff_bound h_log_bound_162 hlo h_transpose_mul_inv h_log_upper_bound hR.us_le_sc_bound
      hq₀ h_mem_3 hQ₂ (h_height_fn x.1) (h_rank_bound_2 x.1) (h_approx_struct x) (h_zeta_in_k x)
  have h₂ := matrix_word_data.le_approximate_triangle (matrix_word_data.le_pi_root_sum_square hx)
    (distance_symmetric_main_approximation_error_bound (smul_preserves_zero_distance (β := β) fun α => (h_height_fn α).toapproximation_data_field_sieve_construction))
  have infimum_related_value := scaled_preservation (β := β) hR.lam_nonneg hR.error_nonnegativity s.mod
  have hτ := carry_mismatch_cardinality_bound (σ := integral_section_main Φ β r) (Q := fun _ => q) (q := fun _ => q₁) (p := fun _ => q₁')
  have g_nonzero_tau : (0 : ℝ) ≤ ∑ _x : integral_section_main Φ β r, (q₁' : ℝ) / q₁ := by positivity
  have hsum : ∑ _x : integral_section_main Φ β r, (q₁' : ℝ) / q₁ = Fintype.card (integral_section_main Φ β r) * ((q₁' : ℝ) / q₁) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_ratio_in_oval : (q₁' : ℝ) / q₁ ≤ (sc.T ^ (c₀ + 4))⁻¹ := by
    rw [div_le_iff₀ h_q1_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h_in_weight_le
  have finrank_eq_card_x : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T := by
    refine hR.card_le.trans ?_
    calc sc.T ^ (1 / 100000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have house_pow_le_pow_house : sc.T * sc.T ^ 3 ≤ sc.T ^ (c₀ + 4) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ analytic_approx (by omega)
  have v_le_bound_expr : sc.T * (sc.T ^ (c₀ + 4))⁻¹ ≤ (sc.T ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact house_pow_le_pow_house
  have implies_chain_step : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
    rw [Real.rpow_neg h_t_pos_2.le]
    norm_cast
  have h_loc_component : ∑ _x : integral_section_main Φ β r, (q₁' : ℝ) / q₁ ≤ sc.T ^ (-3 : ℝ) := by
    rw [hsum, implies_chain_step]
    refine le_trans ?_ v_le_bound_expr
    exact mul_le_mul finrank_eq_card_x h_ratio_in_oval (by positivity) h_t_pos_2.le
  have hτ1 : ∑ _x : integral_section_main Φ β r, (q₁' : ℝ) / q₁ ≤ 1 :=
    h_loc_component.trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num))
  refine matrix_word_data.le_monotone_in_delta (matrix_word_data.le_composition_bound (zmod_shift_add_2 := zmod_shift_add) h₁ h₂ (fun d => bijective_2 d) g_nonzero_tau hτ1 ?_ infimum_related_value) ?_
  · convert hτ using 3
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have h_card_roots_eq_deg : (Fintype.card (integral_section_main Φ β r) : ℝ) =
        Fintype.card (Φ × Fin (r + 1)) * ((ceiling_step_count β r : ℝ) + 1) := by
      simp only [integral_section_main, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have h_quotient_norm_sq : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) =
        Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
      rw [h_card_roots_eq_deg, Real.sqrt_mul (Nat.cast_nonneg _)]
    have h_degree_triple_prop : Real.sqrt (∑ _x : integral_section_main Φ β r, (5 * zmod_equidistribution_main.sieve_decay_power sc 2) ^ 2) =
        5 * zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity), mul_comm]
    have h_comp_cond := monotonicity_of_sqrt_three_tau_power g_nonzero_tau h_loc_component hS0
    have from_membership : 0 ≤ additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (∑ _x : integral_section_main Φ β r, (q₁' : ℝ) / q₁) S := by
      unfold additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h; exact Real.sqrt_nonneg _
    rw [mul_assoc δ₁, h_quotient_norm_sq, h_degree_triple_prop]
    set A := Real.sqrt (Fintype.card (integral_section_main Φ β r))
    set b : ℝ := (ceiling_step_count β r : ℝ) + 1
    have hb : 1 ≤ b := by simp only [b]; linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ ceiling_step_count β r)]
    have he := hR.error_nonnegativity; have hΛ := hR.lam_nonneg
    have h1 : b * e ≤ 10 * b * e * A := by
      have hX : 0 ≤ b * e := by positivity
      calc b * e = (b * e) * 1 := by ring
        _ ≤ (b * e) * (10 * A) := mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * e * A := by ring
    have h2 : b * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (∑ _x : integral_section_main Φ β r, (q₁' : ℝ) / q₁) S ≤
        10 * b * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S * A := by
      have h_max_with_property : 0 ≤ b * Λ := by positivity
      have hX : 0 ≤ b * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S := by positivity
      calc b * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (∑ _x : integral_section_main Φ β r, (q₁' : ℝ) / q₁) S
          ≤ b * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S := mul_le_mul_of_nonneg_left h_comp_cond h_max_with_property
        _ = (b * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S) * 1 := by ring
        _ ≤ (b * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S) * (10 * A) :=
          mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S * A := by ring
    have h3 : 5 * zmod_equidistribution_main.sieve_decay_power sc 2 * A ≤ 5 * zmod_equidistribution_main.sieve_decay_power sc 8 * A := by
      have := mul_le_mul_of_nonneg_right tail_sum_monotone (by positivity : (0 : ℝ) ≤ 5 * A)
      linarith
    have hfin : (2 * δ₁ + 10 * zmod_equidistribution_main.sieve_decay_power sc 8 + 10 * b * (e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S)) * A =
        2 * (δ₁ * A) + 2 * (5 * zmod_equidistribution_main.sieve_decay_power sc 8 * A) + 10 * b * e * A +
          10 * b * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S * A := by ring
    rw [hfin]
    linarith

end spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound
