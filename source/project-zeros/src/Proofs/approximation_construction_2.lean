module

public import Proofs.automorphism_energy
public import Proofs.zmod_gauss_sum_decomposition
public import Proofs.universe_compatibility
public import Proofs.convolution_independence
public import Proofs.approximation_disagreement_bound
public import Proofs.disagreement_count_bound
public import Proofs.sieve_transfer_bound
public import Proofs.coefficient_exponent_distance
public import Proofs.weighted_integral_cone
public import Proofs.injective_convolution
public import Proofs.covering_contraction
public import Proofs.projection_contraction_props
public import Proofs.galois_discrepancy_bound
public import Proofs.equivariant_approximation_existence
public import Proofs.counting_lower_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.main_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sieve_transfer_coboundary_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem sieve_decomposition_main {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → bounded_measurable_function L)
    (hc : 1 ≤ c) (hS : ∀ k, chain_and_tails_property w sc c B m (S k)) (hsum : chain_and_tails_property w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → automorphism_family_distance m (S k) (S l) = 0) (height_zero_one_bound_2 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (h_softplus_cont_diff : 2 ≤ Fintype.card κ) (hq : is_admissible_packing w sc m q)
    (hq' : is_admissible_packing w sc m q') (h_eq_q : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : product_finite_type → vec_mod_q w.D q')
    (set_mapped_x : κ → product_finite_type → vec_mod_q w.D q) (hU : uniform_random_variable (shifted_pair X fun o k => set_mapped_x k o)) :
    ∀ P ∈ sc.ω.S, ∃ (E : κ × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n))
      (E' : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n)),
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n sc.τ E (fun k => w.twisted_module_map 1 (set_mapped_x k)) ∧
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n sc.τ E' (fun _ => w.twisted_module_map 1 X) ∧
      dist ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (S i.1 i.2) (E i)) ⊞₂
          w.residual_map P (kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)))
        ((span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) =>
            w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n ((∑ k, S k) p.2) (E' p)) ⊞₂ w.residual_map P (kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o))) ≤
        sc.e * sc.T ^ 2 ∧
      |inner_product_form (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (S i.1 i.2) (E i))
                          (w.residual_map P (kernel_quotient_path_construction w.W (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o)))| ≤ sc.e * sc.T ^ 2 := by
  classical
  intro P hP
  obtain ⟨k₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hm1, hmn, g, parameter_constraints_main, -, -⟩ := hS k₀
  have sup_tangent_det_pos : P ∈ w.multiplicative_submultiplicative := parameter_constraints_main.2.2.1.2.1 hP
  rw [sieve_parameter_context.depth_n_equals_m hm1 hmn]
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have g_nonzero_tau := sc.tau_positive_2
  have he0 := sc.chain_edge_lengths_positive
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T := parameter_constraints_main.2.2.2
  have hc1 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have h_derived_series_le : (sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have tk_plus_one_le : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by positivity) hcard 4).trans h_derived_series_le.le
  have from_membership : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : 1 ≤ Fintype.card κ)
  have h_length_bound_2 : (Fintype.card κ : ℝ) ≤ sc.T := (le_self_pow₀ from_membership (by norm_num)).trans tk_plus_one_le
  have z_sub_x_ne_zero : 8 * (Fintype.card κ : ℝ) * Fintype.card w.D ≤ sc.T := bound_kd_by_T hT from_membership tk_plus_one_le moller_column_decomposition hdc supported_by_k_3
  have n_theta_pow_le_q : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / sc.T := prime_power_ratio_bound w hc (hS k₀) hq' hP
  have h_log_le_transfer : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / sc.T := prime_power_ratio_bound w hc (hS k₀) hq hP
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; linarith)
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one valuation_subring_integral).2 (by linarith))
    linarith [sc.tau_le_bound_2]
  have reindexed_eq_t : sc.τ / sc.T ≤ sc.τ / 100 := div_le_div_of_nonneg_left g_nonzero_tau.le (by norm_num) hT
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have valuation_bound_submodule_2 : 0 < ((P : ℕ) ^ m) := pow_pos P.2.pos m
  have h_divisibility_3 : 2 * ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q := by
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ 1 / 100 := h_log_le_transfer.trans (reindexed_eq_t.trans (by linarith))
    rw [div_le_iff₀ zero_character_bounded_denominator] at this
    linarith
  have h_pow_le_q_2 : ((P : ℕ) ^ m) ≤ q := by exact_mod_cast (show ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q by linarith)
  have h_mul_div_le_2 : ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) ≤ q := Nat.mul_div_le q ((P : ℕ) ^ m)
  have h_lt_bound_2 : q < ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) + ((P : ℕ) ^ m) := by
    have h1 := Nat.div_add_mod q ((P : ℕ) ^ m)
    have h2 := Nat.mod_lt q valuation_bound_submodule_2
    omega
  have h_q_le_bound : (q : ℝ) ≤ 2 * (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by
    have : (q : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) + (((P : ℕ) ^ m) : ℕ) := by exact_mod_cast h_lt_bound_2
    linarith
  have q2_ne_zero : (0 : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by linarith
  haveI : NeZero ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) := ⟨by exact_mod_cast q2_ne_zero.ne'⟩
  obtain ⟨h_approx_bound_26, hU', h_sum_le_tower⟩ := approximation_disagreement.approximation_disagreement_bound_approximation_disagreement w h_pow_le_q_2 X set_mapped_x hU
  have b_sub_linear : (P : ℕ) ^ m ≤ q' := by
    have q_ne_zero_6 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ 1 := n_theta_pow_le_q.trans (reindexed_eq_t.trans (by linarith))
    rw [div_le_one q_ne_zero_6] at this
    exact_mod_cast this
  obtain ⟨E', exceptional_set_density, hind, left_kernel_of_one_minus_eps, span_eps_eq_span_h⟩ := zmod_decomposition_bound.exists_error_correction w sup_tangent_det_pos (n := m) (q := ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)))
    (q' := q') (Or.inl (Dvd.intro _ rfl)) b_sub_linear X h_approx_bound_26 hU'
  have h_cubic_bound_17 : 8 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    linarith [mul_le_mul_of_nonneg_right from_membership (show (0 : ℝ) ≤ 8 * Fintype.card w.D by positivity)]
  have t1 : (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / 8 := by
    calc (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q'
        = (Fintype.card w.D : ℝ) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q') := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (sc.τ / sc.T) := mul_le_mul_of_nonneg_left n_theta_pow_le_q (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ valuation_subring_integral (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left h_cubic_bound_17 g_nonzero_tau.le]
  have t2 : (Fintype.card w.D : ℝ) * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ q2_ne_zero]
    have := mul_le_mul_of_nonneg_left h_q_le_bound g_nonzero_tau.le
    linarith
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / 8 := by
    calc (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q
        = ((Fintype.card κ : ℝ) * Fintype.card w.D) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q) := by ring
      _ ≤ ((Fintype.card κ : ℝ) * Fintype.card w.D) * (sc.τ / sc.T) :=
          mul_le_mul_of_nonneg_left h_log_le_transfer (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ valuation_subring_integral (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left z_sub_x_ne_zero g_nonzero_tau.le]
  have indep_family_2 : Loc (fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) :=
    Loc.comp' hU.1 (fun p k => add_basis_repr_to_zmod (w.basis_poly_term 1) (p.2 k) (-additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) p.1))
  have main_estimate_3 : Loc (fun o k => w.elementary_row_map 1 (h_approx_bound_26 k) (fun o' => -w.twisted_module_map 1 X o') o) :=
    Loc.comp' hU'.1 (fun p k => add_basis_repr_to_zmod (w.basis_poly_term 1) (p.2 k) (-additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) p.1))
  have h_next_component : Function.Injective (fun (z : κ → vec_mod_q w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) (k : κ) (j : w.D) => (((z k j).val : ℕ) : ZMod q)) := by
    intro z z' h
    funext k j
    have h1 := congrFun (congrFun h k) j
    simp only at h1
    apply ZMod.val_injective
    have a1 : (((z k j).val : ℕ) : ZMod q).val = (z k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le h_mul_div_le_2)
    have a2 : (((z' k j).val : ℕ) : ZMod q).val = (z' k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le h_mul_div_le_2)
    rw [← a1, ← a2, h1]
  have hΓ : Real.log (Fintype.card (κ → vec_mod_q w.D q)) ≤ sc.T ^ 2 := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have h1 := mul_le_mul h_length_bound_2 hq.2 (by positivity) valuation_subring_integral.le
    have h2 : sc.T * sc.T = sc.T ^ 2 := by ring
    linarith
  have hδ : probability_x (fun o => (fun k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) ≠
      fun k j => (((w.elementary_row_map 1 (h_approx_bound_26 k) (fun o' => -w.twisted_module_map 1 X o') o j).val : ℕ) : ZMod q)) ≤ sc.T * sc.τ := by
    refine (disagreement_count_bound.box_collision_bound w h_mul_div_le_2 X set_mapped_x h_approx_bound_26 hU').trans ?_
    have symplectic_action_implies_matrix_en : (Fintype.card κ : ℝ) * Fintype.card w.D * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ Fintype.card κ * (sc.τ / 4) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left t2 (by positivity)
    have : (Fintype.card κ : ℝ) * (sc.τ / 4) ≤ sc.T * (sc.τ / 4) := mul_le_mul_of_nonneg_right h_length_bound_2 (by positivity)
    have h5 := h_sum_le_tower.trans bound_on_bind_one_pow_lie_lattice_entry_bounds
    have reduction_coordinate_height_dichotomy : sc.τ ≤ sc.T * sc.τ := le_mul_of_one_le_left g_nonzero_tau.le (by linarith)
    linarith
  have hdy : dist (w.residual_map P (kernel_quotient_path_construction w.W fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o))
      (w.residual_map P (kernel_quotient_path_construction w.W fun o k => w.elementary_row_map 1 (h_approx_bound_26 k) (fun o' => -w.twisted_module_map 1 X o') o)) ≤ 4 * sc.e / Real.sqrt sc.T := by
    refine (w.dist_bound_via_local_conditions P _ _).trans ?_
    rw [← main_existence_theorem.field_structure_main_convergence.injective_map_convolution_restriction.injective_map_preserves_weighted_sum w.W _ h_next_component (fun o k => w.elementary_row_map 1 (h_approx_bound_26 k) (fun o' => -w.twisted_module_map 1 X o') o)]
    exact closeness_of_nearby_sieve_configurations w sc indep_family_2 (Loc.comp' main_estimate_3 fun z k j => (((z k j).val : ℕ) : ZMod q)) hδ le_rfl hΓ
  have one_le_st : 1 ≤ Real.sqrt sc.T := Real.one_le_sqrt.2 (by linarith)
  have h_j_bound_2 : 4 * sc.e / Real.sqrt sc.T ≤ 4 * sc.e := div_le_self (by positivity) one_le_st
  have h_gamma_bound_3 : ∀ i : κ × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop m (S i.1 i.2) := fun i => by
    obtain ⟨-, -, g', -, -, h_finite_mem⟩ := hS i.1
    exact (h_finite_mem i.2).1
  have padic_val_bound : ∀ (i : κ × (L ≃ₐ[ℚ] L)) j μ, S i.1 i.2 j μ ≤ 1 := fun i j μ => by
    obtain ⟨-, -, g', -, -, h_finite_mem⟩ := hS i.1
    exact (h_finite_mem i.2).2.2 j μ
  have h_trace_zero : ∀ k l τ, k ≠ l → weighted_integral_sum_additive_combinatorics_sieve m (S k τ) (S l τ) = 0 := by
    intro k l τ exists_compatible_beta
    have h0 := hdisj k l exists_compatible_beta
    unfold automorphism_family_distance at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => nonneg_additive_combinatorics_sieve_2 _ _ _)).1 h0 τ (Finset.mem_univ _)
  have h_pair_weight_zero : ∀ k l τ, k ≠ l → additive_combinatorics_sieve.Cone.cross_sum_p_adic (P : ℕ) m (S k τ) (S l τ) = 0 := fun k l τ exists_compatible_beta => by
    rw [additive_combinatorics_sieve.cone_eq w.rational_linear_map_integrality (le_refl _) 
      (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.coefficient_exponent_and_energy_distance.nonzero_coefficient_exponent_range hc (hS k) hP τ)
      (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.coefficient_exponent_and_energy_distance.nonzero_coefficient_exponent_range hc (hS l) hP τ)]
    exact h_trace_zero k l τ exists_compatible_beta
  have proper_analytic_data_20 : uniform_random_variable (fun o i => E' i o) := by convert exceptional_set_density.1
  have h_regularization := convolution_independence_reindexing.dist_low_eq_up w sup_tangent_det_pos (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_gamma_bound_3 padic_val_bound (fun i => height_zero_one_bound_2 i.1 i.2) h_pair_weight_zero (independent_family_measure.pair_independent_snd (independent_family_galois_universe.universe_compatibility w X h_approx_bound_26 hU')) E' proper_analytic_data_20 hind
    (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → vec_mod_q w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.sieve_map_definition P m (i.2 • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (z i.1))) left_kernel_of_one_minus_eps
  have hIp := convolution_independence_reindexing.vanishing_of_convolution_over_number_field w sup_tangent_det_pos (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_gamma_bound_3 padic_val_bound (fun i => height_zero_one_bound_2 i.1 i.2) h_pair_weight_zero (independent_family_measure.pair_independent_snd (independent_family_galois_universe.universe_compatibility w X h_approx_bound_26 hU')) E' proper_analytic_data_20
    hind (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → vec_mod_q w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.sieve_map_definition P m (i.2 • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (z i.1))) left_kernel_of_one_minus_eps
  refine ⟨fun i o => E' ((), i.2) o + w.sieve_map_definition P m (i.2 • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (w.elementary_row_map 1 (h_approx_bound_26 i.1) (fun o' => -w.twisted_module_map 1 X o') o)),
    E', ?_, ?_, ?_, ?_⟩
  · have h := sieve_transfer_with_perturbation w span_eps_eq_span_h h_sum_le_tower
    exact ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith)⟩
  · exact ⟨exceptional_set_density.1, fun α τ' => (exceptional_set_density.2 α τ').trans (by linarith)⟩
  · refine (dist_bound_via_shared_orbit _ _ _
      (w.residual_map P (kernel_quotient_path_construction w.W fun o k => w.elementary_row_map 1 (h_approx_bound_26 k) (fun o' => -w.twisted_module_map 1 X o') o)) ?_).trans ?_
    · simp only [Finset.sum_apply]
      exact h_regularization
    · have not_in_iterated_tower : (8 : ℝ) ≤ sc.T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
      linarith [mul_le_mul_of_nonneg_left not_in_iterated_tower he0.le]
  · refine (coboundary_lipschitz_bound _ _ _ hIp).trans ?_
    have hnb := norm_subadditive_norm_group_action_properties w P (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_gamma_bound_3 padic_val_bound _ left_kernel_of_one_minus_eps
    have nonvanishing_log_representation : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
      obtain ⟨-, h_diag⟩ := sc.scaled_component_has P hP
      have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      have h_last_bound_3 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have h_extra_bound_2 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_diag
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      calc (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmn' h_last_bound_3
        _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_extra_bound_2 (by positivity)
        _ ≤ sc.T := sc.log_bound_34
    have hsq : Real.sqrt ((m : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt nonvanishing_log_representation
    have card_ge_two : (Fintype.card (κ × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card κ * Fintype.card w.D := by
      rw [Fintype.card_prod, Nat.cast_mul, galois_discrepancy_bounds.galois_card_eq_D_card w]
    have h_nb : norm_from_origin (span_of_finset_pairwise Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (S i.1 i.2)
        (fun o => E' ((), i.2) o + w.sieve_map_definition P m (i.2 • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (w.elementary_row_map 1 (h_approx_bound_26 i.1) (fun o' => -w.twisted_module_map 1 X o') o)))) ≤
        Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T := by
      rw [← card_ge_two]
      exact hnb.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have h_mul_le_26 : 0 < Real.sqrt sc.T := by linarith
    calc _ ≤ (Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T) * (4 * sc.e / Real.sqrt sc.T) :=
          mul_le_mul h_nb hdy dist_nonneg (by positivity)
      _ = 4 * (Fintype.card κ * Fintype.card w.D) * sc.e := by field_simp
      _ ≤ sc.e * sc.T ^ 2 := by
          have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          have h4 : 4 * ((Fintype.card κ : ℝ) * Fintype.card w.D) ≤ sc.T ^ 2 := by linarith
          linarith [mul_le_mul_of_nonneg_right h4 he0.le]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.main_approximation_construction
