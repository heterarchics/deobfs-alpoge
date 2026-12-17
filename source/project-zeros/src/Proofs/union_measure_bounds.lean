module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.locality_smoothed_measure
public import Proofs.carry_truncation_partition
public import Proofs.sieve_equidist_bound
public import Proofs.l2_tower_comparison_bound
public import Proofs.equidistribution_height_bound
public import Proofs.free_lattice_independence
public import Proofs.valuation_ordering_property
public import Proofs.digit_exponentiation_modulus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.matrix_word_data spectral_character_approximation.main_sieve_estimate

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

theorem measure_le_sum_of_measures {ι : Type} [Fintype ι] (E : ι → product_finite_type → Prop) :
    probability_x (fun ω => ∃ i, E i ω) ≤ ∑ i, probability_x (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold probability_x
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem pairwise_independent_sum {Δ : Type} [Fintype Δ] {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {A : product_finite_type → ∀ α, ZMod (q α)} {V : product_finite_type → Δ} (h : uniform_random_variable fun o => (A o, V o))
    (g : Δ → ∀ α, ZMod (q α)) : uniform_random_variable fun o => A o + g (V o) := by
  let e : (∀ α, ZMod (q α)) × Δ ≃ (∀ α, ZMod (q α)) × Δ :=
    { toFun := fun p => (p.1 + g p.2, p.2)
      invFun := fun p => (p.1 - g p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : uniform_random_variable fun o => (A o + g (V o), V o) := uniform_random_variable.comp h (probabilistic_independence_bounds.equiv_is_valid e)
  exact ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => A o + g (V o)) (E' := V)).1 h2).1

theorem power_inequality_small_exponent (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) :
    sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (8 / 1000 : ℝ) := by
    have eval_sum_result : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) ≤ sc.T ^ (8 / 1000 : ℝ) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) (by norm_num)
    have : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) = 10 ^ (40 : ℝ) := by norm_num
    rw [this] at eval_sum_result
    have h_bound_86 : (2 : ℝ) ≤ 10 ^ (40 : ℝ) := by
      have : (10 : ℝ) ^ (40 : ℝ) = 10 ^ (40 : ℕ) := by norm_cast
      rw [this]; norm_num
    linarith
  have e1 : sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) = 2 * sc.T ^ (2 / 1000 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add valuation_subring_integral]; norm_num
  have e2 : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (8 / 1000 : ℝ) * sc.T ^ (2 / 1000 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg valuation_subring_integral.le _)

theorem complex_box_distance_bound (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (hr : 1 ≤ r)
    (h_nonneg_product_11 : (total_step_count β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hM : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : integral_section_main Φ β r → ℕ → ℝ → ℝ≥0} {q_one_2 Q₃ Q₂ Q q₁ select_dimension : ℕ} [NeZero q_one_2] [NeZero Q₃] [NeZero Q₂] [NeZero Q]
    [NeZero q₁] [NeZero select_dimension]
    (J₂ : ∀ x, w.field_sieve_data sc q_one_2 (a x)) (linear_combination_problem_instance_parameters : ∀ x, w.field_sieve_data sc Q₃ (a x))
    (ζ : ∀ x, structure_with_cell_distance_bound w sc q₁ (a x)) (hζ : ∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x))
    (h23 : (q_one_2 : ℝ) * sc.T ^ 10 ≤ Q₃) (h_log_bound_18 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h12 : (q₁ : ℝ) * sc.T ^ 10 ≤ q_one_2) (h_log_bound_119 : Real.log q_one_2 ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_clear_denom : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_valuation_nonneg_3 : 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁) (hQ₂ : (Q : ℝ) * sc.T ^ 4 ≤ Q₂)
    (h_dim_le_q : (select_dimension : ℝ) ≤ Q) (h_mem_3 : (Fintype.card (integral_section_main Φ β r) : ℝ) * select_dimension ≤ Q) (v : Fin 3)
    (A : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)
    (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension) (hU : uniform_random_variable fun o => (A o, (B' o, Z o))) :
    dist ((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A ⊞₂
        ((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'))
      ((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y
          (fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o))) ⊞₂
        ((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) ≤
      2 * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) +
        8 * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) ((Fintype.card (integral_section_main Φ β r) : ℝ) * Real.log q_one_2) +
        2 * zmod_equidistribution_main.sieve_decay_power sc 5 / (total_step_count β r : ℝ) +
        2 * sqrt_three_tau_power_plus_tau_h ((Fintype.card (integral_section_main Φ β r) : ℝ) * select_dimension / Q)
          ((Fintype.card (integral_section_main Φ β r) : ℝ) * Real.log q_one_2) := by
  classical
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with matrix_def_proof
  set ρ : ℝ≥0 := (total_step_count β r : ℝ≥0) with h_rho_def_2
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have bound_holds : ∀ x, Le (zmod_equidistribution_main.zmod_add_from_other_mod q_one_2 q₁) (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (ζ x).toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 1) := fun x =>
    zmod_equidistribution_main.l2_comparison_with_zeta (fun _ _ => le_rfl) (J₂ x) (J₂ x) h23 h_log_bound_18 (linear_combination_problem_instance_parameters x) (hζ x) h12 h_log_bound_119 eval2_homogeneous_scaling_compatible_embedding_lifting
  have hpi := le_pi_root_sum_square (act := fun _ => zmod_equidistribution_main.zmod_add_from_other_mod q_one_2 q₁) bound_holds
  have he1 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg (by linarith) _
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _x : integral_section_main Φ β r, zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2) = zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he1, mul_comm]
  rw [hsq] at hpi
  have hbase : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)
      (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M) := hpi
  set S : ℝ := M * Real.log q_one_2 with h_s_def_2
  have hS : ∑ _x : integral_section_main Φ β r, Real.log (q_one_2 : ℝ) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have infimum_related_value := smul_preserves_property_predicate_height_bounds ρ (zmod_equidistribution_main.product_equidistribution_bound eval2_homogeneous_scaling_compatible_embedding_lifting hM (fun _ => h_log_bound_119) J₂ hS)
  have h_smul_mono := smul_le_mono hbase ρ
  have h_log_prod_bound : Real.log (∏ _x : integral_section_main Φ β r, (q_one_2 : ℝ)) ≤ S := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
  have boolean_component_weight : ∀ u : ℤ, some (three_point_finset v) = some u → |u| ≤ 2 := by
    intro u hu
    rw [Option.some_inj] at hu
    subst hu
    fin_cases v <;> simp [three_point_finset]
  have h_symplectic_invariance : (ceiling_step_count β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have h1 : (ceiling_step_count β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) = total_step_count β r := by
      push_cast [total_step_count]; ring
    rw [h1]
    exact h_nonneg_product_11.trans (Real.rpow_le_self_of_one_le analytic_approx (by norm_num))
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have t_plus_s1_ne : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_dim_nonneg : (0 : ℝ) ≤ select_dimension := Nat.cast_nonneg _
  have h_pderiv_ne_zero : ∀ _α : integral_section_main Φ β r, (select_dimension : ℝ) * sc.T ^ 4 ≤ Q₂ := fun _ =>
    (mul_le_mul_of_nonneg_right h_dim_le_q (by positivity)).trans hQ₂
  have hq'' : ∀ _α _β : integral_section_main Φ β r, 3 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (select_dimension : ℝ) * sc.T ^ 4 ≤ q₁ := by
    intro _ _
    refine le_trans ?_ h_valuation_nonneg_3
    have im_lower_bound_relaxation : (3 : ℝ) ^ ceiling_step_count β r ≤ 4 ^ ceiling_step_count β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ ceiling_step_count β r + 1 := by positivity
    calc 3 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (select_dimension : ℝ) * sc.T ^ 4
        = 3 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (sc.T ^ 4 * select_dimension) := by ring
      _ ≤ 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (sc.T ^ 10 * select_dimension) := by
          gcongr
      _ = 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension := by ring
  have omega1_relation : 0 ≤ M := Nat.cast_nonneg _
  have finite_approx_exists : Real.log (∏ _α : integral_section_main Φ β r, (Q₂ : ℝ)) + Real.log (∏ _α : integral_section_main Φ β r, (q_one_2 : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ]
    have hl : Real.log Q₂ + Real.log q_one_2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (integral_section_main Φ β r) : ℕ) : ℝ) * Real.log Q₂ + ((Fintype.card (integral_section_main Φ β r) : ℕ) : ℝ) * Real.log q_one_2
        = M * (Real.log Q₂ + Real.log q_one_2) := by rw [matrix_def_proof]; ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) := by
          have h_last_bound_3 : 0 ≤ Real.log Q₂ + Real.log q_one_2 := by
            have a1 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have a2 : (1 : ℝ) ≤ q_one_2 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have := Real.log_nonneg a1; have := Real.log_nonneg a2; linarith
          exact mul_le_mul hM hl h_last_bound_3 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := power_inequality_small_exponent eval2_homogeneous_scaling_compatible_embedding_lifting
  have lie_adj_intertwining := sieve_equidistribution.approximation_error_bound_sieve_equidistribution (Q' := fun _ => Q₂) (q' := fun _ => select_dimension) eval2_homogeneous_scaling_compatible_embedding_lifting (some (three_point_finset v)) boolean_component_weight
    (2 * r : ℝ≥0) h_symplectic_invariance _ _ h_smul_mono infimum_related_value h_log_prod_bound h_pderiv_ne_zero hq'' finite_approx_exists hM
  have moller_column_decomposition := smul_le_mono lie_adj_intertwining (ρ⁻¹)
  have h_bound_q_two : (Q : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) cumulative_implication) hQ₂
  have h_log_eq : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)) h_bound_q_two).trans h_clear_denom
  have box_pair_prop : ∀ (γ : canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (α : integral_section_main Φ β r),
      (|sieve_equidistribution.lift γ α| : ℝ) * sc.T ^ 4 ≤ ((fun _ => Q₂) α : ℕ) := by
    intro γ α
    have cons_le_sum_pairs : (|sieve_equidistribution.lift γ α| : ℝ) ≤ Q := by
      simp only [sieve_equidistribution.lift, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ZMod.val_lt (γ α)).le
    exact (mul_le_mul_of_nonneg_right cons_le_sum_pairs (by positivity)).trans hQ₂
  have norm_inv_two_rat_le_one : Real.log (∏ _α : integral_section_main Φ β r, (q_one_2 : ℝ)) + Real.log (∏ _α : integral_section_main Φ β r, (Q₂ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by linarith [finite_approx_exists]
  have hΓ : Real.log (Fintype.card (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hc : Fintype.card (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) = Q ^ Fintype.card (integral_section_main Φ β r) := by
      simp [canonical_submodule_pair.Box, Fintype.card_pi, ZMod.card]
    rw [hc]
    push_cast
    rw [Real.log_pow]
    have h0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (integral_section_main Φ β r) : ℕ) : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul hM (by linarith) h0 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := power_inequality_small_exponent eval2_homogeneous_scaling_compatible_embedding_lifting
  have implies_euclidean_plane := sieve_equidistribution.main_le_bound_with_shifted (q' := fun _ => Q₂) eval2_homogeneous_scaling_compatible_embedding_lifting (some (three_point_finset v)) (2 * r : ℝ≥0) h_symplectic_invariance
    (approximation_data_field_sieve_construction.smul ρ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (fun γ => sieve_equidistribution.lift γ) box_pair_prop norm_inv_two_rat_le_one hΓ hM
  have modular_difference_expression_derivative := smul_le_mono implies_euclidean_plane (ρ⁻¹)
  set x₂ := half_sum_def (β := β) (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) with hx₂
  set sig_pair_from_fin3 := half_sum_def (β := β) (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction) with hxo
  set pa : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) :=
    approximation_data_field_sieve_construction.smul ρ⁻¹ (sieve_equidistribution.scaled_transform_bundle ((ceiling_step_count β r : ℝ≥0) + (2 * r : ℝ≥0)) fun γ => sieve_equidistribution.lift γ) with hpa
  have h_mul_le_mul_18 : Le zmod_shift_add x₂ sig_pair_from_fin3 _ := moller_column_decomposition
  have h_norm_bound_64 : Le (fun Z γ => sieve_equidistribution.add_int_to_zmod Z (sieve_equidistribution.lift γ)) x₂ pa _ := modular_difference_expression_derivative
  have hc1 := le_monotone_under_add_right
    (le_map_index h_mul_le_mul_18 (prod_snd_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)))
    (preimage_2 Prod.fst (prod_fst_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension)) pa)
  have box_extension_bound : corner_distance_structure (add (preimage_2 Prod.fst (prod_fst_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension)) pa)
      (preimage_2 Prod.snd (prod_snd_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)) sig_pair_from_fin3))
      (add (preimage_2 Prod.snd (prod_snd_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)) sig_pair_from_fin3)
      (preimage_2 Prod.fst (prod_fst_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension)) pa)) 0 := by
    intro X _
    show dist (_ ⊞₂ _) (_ ⊞₂ _) ≤ 0
    rw [op_commutativity, dist_self]
  have norm_inv_two_complex_le_one := le_approximate_triangle_y (le_monotone_under_add_right
    (le_map_index h_norm_bound_64 (prod_fst_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension)))
    (preimage_2 Prod.snd (prod_snd_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)) sig_pair_from_fin3)) box_extension_bound
  have hcomp := le_compose hc1 norm_inv_two_complex_le_one
  have homogeneous_form_eval_diophantine_approximation_main_2 := hcomp.2 A (fun o => (B' o, Z o)) hU
  have hlift : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => sieve_equidistribution.lift (B' o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' := by
    refine W_eq_of_mutual_equiv (fun ω ω' h => by simp only [h]) (fun ω ω' h => ?_)
    funext α
    have h1 := congrFun h α
    simp only [sieve_equidistribution.lift, Nat.cast_inj] at h1
    exact ZMod.val_injective _ h1
  have h_delta_bound_3 : (ρ : ℝ≥0) ≠ 0 := by
    rw [h_rho_def_2]; unfold total_step_count; positivity
  have existence_special_eigenvector : (add (preimage_2 Prod.snd (prod_snd_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)) sig_pair_from_fin3)
      (preimage_2 Prod.fst (prod_fst_is_valid (Φ := canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension)) pa)).Y
        (fun o => (B' o, Z o)) = sig_pair_from_fin3.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' := by
    show sig_pair_from_fin3.Y (fun o => Z o) ⊞₂ pa.Y (fun o => B' o) = _
    congr 1
    show ρ⁻¹ • (((ceiling_step_count β r : ℝ≥0) + (2 * r : ℝ≥0)) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => sieve_equidistribution.lift (B' o)) = _
    have hsum : (ceiling_step_count β r : ℝ≥0) + (2 * r : ℝ≥0) = ρ := by rw [h_rho_def_2]; push_cast [total_step_count]; ring
    rw [hsum, smul_smul, inv_mul_cancel₀ h_delta_bound_3, one_smul, hlift]
  rw [existence_special_eigenvector] at homogeneous_form_eval_diophantine_approximation_main_2
  set V : product_finite_type → (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) × (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension) :=
    fun o => (B' o, Z o) with hV
  set X₁ : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂ :=
    fun o => sieve_equidistribution.add_int_to_zmod (zmod_shift_add (A o) (Z o)) (sieve_equidistribution.lift (B' o)) with hX₁
  set X₂ : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂ := fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o)) with hX₂
  have proper_analytic_data_14 : uniform_random_variable X₁ := by
    have := pairwise_independent_sum (A := A) (V := V) hU
      (fun d α => (((d.2 α).val : ℕ) : ZMod Q₂) + (((d.1 α).val : ℤ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    simp only [X₁, V, sieve_equidistribution.add_int_to_zmod, zmod_shift_add, sieve_equidistribution.lift, Pi.add_apply]
    ring
  have h_proper_action_24 : uniform_random_variable X₂ := by
    have := pairwise_independent_sum (A := A) (V := V) hU (fun d α => (((zmod_shift_add d.1 d.2 α).val : ℕ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    rfl
  have deriv_u_eq_one : uniform_random_variable V := ((indep_pair_iff_probabilistic_independence_bounds_3 (E := A) (E' := V)).1 hU).2.1
  have hypothesis_name_2 : ∀ α : integral_section_main Φ β r, uniform_random_variable fun o => (B' o α, Z o α) := by
    let e : (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) × (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension) ≃
        (∀ _ : integral_section_main Φ β r, ZMod Q × ZMod select_dimension) :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun p => rfl
        right_inv := fun f => rfl }
    have h1 : uniform_random_variable fun o α => (B' o α, Z o α) := uniform_random_variable.comp deriv_u_eq_one (probabilistic_independence_bounds.equiv_is_valid e)
    exact ((indep_pi_iff (E := fun α o => (B' o α, Z o α))).1 h1).1
  have hsub : ∀ o, X₁ o ≠ X₂ o → ∃ α, Q ≤ (B' o α).val + (Z o α).val := by
    intro o ho
    by_contra hn
    simp only [not_exists, not_le] at hn
    apply ho
    funext α
    have hz : (Z o α).val < Q := lt_of_lt_of_le (ZMod.val_lt _) (by exact_mod_cast h_dim_le_q)
    have z_decomposition : (((Z o α).val : ZMod Q)).val = (Z o α).val := ZMod.val_natCast_of_lt hz
    have bound_add_diophantine_approximation_bounds_7 : (B' o α + ((Z o α).val : ZMod Q)).val = (B' o α).val + (Z o α).val := by
      rw [ZMod.val_add_of_lt (by rw [z_decomposition]; exact hn α), z_decomposition]
    simp only [X₁, X₂, sieve_equidistribution.add_int_to_zmod, zmod_shift_add, sieve_equidistribution.lift, bound_add_diophantine_approximation_bounds_7]
    push_cast
    ring
  have h_discrepancy_bound : probability_x (fun o => X₁ o ≠ X₂ o) ≤ M * select_dimension / Q := by
    calc probability_x (fun o => X₁ o ≠ X₂ o) ≤ probability_x (fun o => ∃ α, Q ≤ (B' o α).val + (Z o α).val) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ α, probability_x (fun o => Q ≤ (B' o α).val + (Z o α).val) := measure_le_sum_of_measures _
      _ ≤ ∑ _α : integral_section_main Φ β r, (select_dimension : ℝ) / Q :=
          Finset.sum_le_sum fun α _ => canonical_submodule_pair.root_continuity_and_factorization.measure_sum_vals_bound _ _ (hypothesis_name_2 α)
      _ = M * select_dimension / Q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_smul_property := smul_preserves_property_predicate_height_bounds ρ⁻¹ (sieve_equidistribution.transformed_Y_spread_bound (q' := fun _ => Q₂) (some (three_point_finset v)) (2 * r : ℝ≥0)
    (approximation_data_field_sieve_construction.smul ρ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) h_log_prod_bound)
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have g_nonzero_tau : 0 ≤ M * select_dimension / Q := by positivity
  have hτ1 : M * select_dimension / Q ≤ 1 := (div_le_one h_log_height_nonneg_2).2 h_mem_3
  have hm := h_smul_property X₁ X₂ proper_analytic_data_14 h_proper_action_24 _ g_nonzero_tau hτ1 h_discrepancy_bound
  have h_rho_bound_7 : ((ρ : ℝ≥0) : ℝ) = (total_step_count β r : ℝ) := by rw [h_rho_def_2]; rfl
  have h_r_nonneg : (0 : ℝ) < (total_step_count β r : ℝ) := by
    have : (0 : ℝ) < ((ρ : ℝ≥0) : ℝ) := by positivity
    rwa [h_rho_bound_7] at this
  have hinv : ((ρ⁻¹ : ℝ≥0) : ℝ) = (total_step_count β r : ℝ)⁻¹ := by rw [NNReal.coe_inv, h_rho_bound_7]
  have hsum : ((ceiling_step_count β r : ℝ) + ((2 * (r : ℝ≥0) : ℝ≥0) : ℝ)) = (total_step_count β r : ℝ) := by
    push_cast [total_step_count]; ring
  rw [← matrix_def_proof] at homogeneous_form_eval_diophantine_approximation_main_2
  have hm' : dist (x₂.Y X₁) (x₂.Y X₂) ≤ 2 * sqrt_three_tau_power_plus_tau_h (M * select_dimension / Q) S := by
    refine hm.trans (le_of_eq ?_)
    rw [hinv, hsum]
    field_simp
    ring
  have eval_diophantine_fn : dist (x₂.Y A ⊞₂ (sig_pair_from_fin3.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'))
      (x₂.Y X₁ ⊞₂ (sig_pair_from_fin3.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) ≤
      2 * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M + 8 * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S + 2 * zmod_equidistribution_main.sieve_decay_power sc 5 / (total_step_count β r : ℝ) := by
    refine homogeneous_form_eval_diophantine_approximation_main_2.trans (le_of_eq ?_)
    rw [hinv, h_rho_bound_7]
    field_simp
    ring
  have height_product_bound_height_invariance_and_dependence := op_lipschitz (x₂.Y X₁) (sig_pair_from_fin3.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') (x₂.Y X₂)
    (sig_pair_from_fin3.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
  rw [dist_self, add_zero] at height_product_bound_height_invariance_and_dependence
  have distance_triangle_ineq := dist_triangle (x₂.Y A ⊞₂ (sig_pair_from_fin3.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'))
    (x₂.Y X₁ ⊞₂ (sig_pair_from_fin3.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) (x₂.Y X₂ ⊞₂ (sig_pair_from_fin3.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'))
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds
