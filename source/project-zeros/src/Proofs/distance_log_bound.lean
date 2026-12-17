module

public import Proofs.admissibility_rescaling
public import Proofs.scaled_scheme_existence
public import Proofs.tower_shift_distance_bound
public import Proofs.modular_decay_bound
public import Proofs.shifted_convolution_bound
public import Proofs.polynomial_decay_error
public import Proofs.modular_measure_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.smooth_number_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem independent_concentration_bound (hS : uniform_nonempty_property) (k c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (s : sieve_parameter_context) (g : Parameters) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      diophantine_approximation_triple c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.field_sieve_data s Q a) (B : product_finite_type → ZMod Q) (X : product_finite_type → ZMod q), uniform_random_variable (shifted_pair B X) →
        dist (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
          (preserves_truncation X (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤
          2 * ((50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * entropy_growth_bound (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) +
            √(2 * (s.T ^ c₁)⁻¹ + 2 * (50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * entropy_growth_bound (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) * √(Real.log Q))) := by
  obtain ⟨vec_to_int, left_kernel_of_one_minus_eps⟩ := scaled_scheme_construction.lift_junction_with hS k
  obtain ⟨cF, hF⟩ := jacobian_chart_compatibility_lifting.modular_decay_bound hS c₁
  refine ⟨vec_to_int + cF + 2, ?_⟩
  intro w s g q₀ l L m a q _ h_set_eq_singleton Q _ hQ h_log_eq J B X hBX
  obtain ⟨hG', coroot_commutes_with_other_e, ⟨J', hJ'⟩, Q₂, hQ₂, h_four_q_le_a_sq, h_log_split, ⟨J₂⟩⟩ :=
    left_kernel_of_one_minus_eps w s g q₀ l L m a q (h_set_eq_singleton.mono (by omega)) Q hQ h_log_eq J
  haveI := hQ₂
  obtain ⟨h_intro_55, h_option_equiv_eq, hq₀, mem_iunion_witness, h_lift_mem_span, hL, hm, hst, hle, hon, h_ball_bound_2, lie_basis_def, -⟩ :=
    h_set_eq_singleton.mono (show cF ≤ vec_to_int + cF + 2 by omega)
  have hip := hF w s g h_intro_55 h_option_equiv_eq q₀ hq₀ mem_iunion_witness l L h_lift_mem_span hL a m hm hst hle hon h_ball_bound_2 q lie_basis_def Q hQ h_log_eq J B X hBX
  obtain ⟨⟨⟨e2_intertwining, -⟩, -⟩, -⟩ := h_set_eq_singleton.mono (show 2 ≤ vec_to_int + cF + 2 by omega)
  have hT := s.sc_T_lower_bound
  have valuation_subring_integral : 0 < s.T := by linarith
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_q2_pos : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_mem_3 : q ≤ Q := by
    have h1 : (q : ℝ) ≤ q * s.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans hQ
  have h_tau_bound : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ valuation_subring_integral]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := e2_intertwining
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.tau_le_bound_2
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.chain_edge_lengths_positive.le valuation_subring_integral.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hτ1 : s.τ ≤ 1 := h_tau_bound.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have h_bound_q_two : Q ≤ Q₂ := by
    have : (Q : ℝ) ≤ Q₂ := by nlinarith [s.tau_positive_2]
    exact_mod_cast this
  obtain ⟨D, h_dual_deriv_2, d_is_integral⟩ := exists_independent_rename (ZMod Q₂) hBX.1
  have h_indep_pair_18 : Indep B X := (indep_pair_iff_probabilistic_independence_bounds_3.1 hBX).2.2
  have h_bounded_2 : uniform_random_variable B := independent_family_measure.indep_fst hBX
  have h_det_unit : uniform_random_variable X := independent_family_measure.pair_independent_snd hBX
  have hXD : Indep X D := d_is_integral.symm.mono (independent_family_measure.indep_right B X) (independent_family_measure.indep_self D)
  have h_shifted_pair_indep_3 : Indep B (shifted_pair X D) := (Indep.associativity_x d_is_integral h_indep_pair_18).2.mono (independent_family_measure.indep_self B) (fun ω ω' h => by
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have h_cubic : uniform_random_variable fun ω => (B ω, X ω, D ω) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_bounded_2, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_det_unit, h_dual_deriv_2, hXD⟩, h_shifted_pair_indep_3⟩
  set V : product_finite_type → ZMod Q := shift_label B (lift_vec_to_O X) with h_eval_2
  have h_shifted_pair_meas : measurable_wrt V (shifted_pair B X) :=
    independent_family_measure.loc_composed_measurable (shifted_pair B X) (fun p : ZMod Q × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q))
  have deriv_u_eq_one : uniform_random_variable V := independent_family_measure.indep_fst (hBX.add_shift (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
  have h_third : Indep V D := d_is_integral.symm.mono h_shifted_pair_meas (independent_family_measure.indep_self D)
  set ι : ZMod Q → ZMod Q₂ := fun b => ((b.val : ℕ) : ZMod Q₂) with hι
  set V₃ : product_finite_type → ZMod Q₂ := fun ω => D ω + ι (V ω) with hV₃
  have analytic_action_data : uniform_random_variable V₃ := (Indep.rel_update h_dual_deriv_2 h_third.symm (fun v => Equiv.addRight (ι v))).1
  set B'' : product_finite_type → ZMod Q₂ := fun ω => D ω + ι (B ω) with h_support_condition
  set V₂ : product_finite_type → ZMod Q₂ := shift_label B'' (lift_vec_to_O X) with hV₂
  have proper_analytic_data_21 : uniform_random_variable V₂ := by
    have h := (Indep.rel_update h_dual_deriv_2 d_is_integral
      (fun p : ZMod Q × ZMod q => Equiv.addRight (ι p.1 + ((p.2.val : ℤ) : ZMod Q₂)))).1
    have heq : V₂ = fun ω => (Equiv.addRight (ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂))) (D ω) := by
      funext ω
      simp only [hV₂, h_support_condition, shift_label, lift_vec_to_O, Equiv.coe_addRight]
      ring
    rw [heq]
    exact h
  have hcast : ∀ n : ℕ, n < Q₂ → ((n : ZMod Q₂)).val = n := fun n hn => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have hunit := jacobian_chart_compatibility_lifting.shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w J₂ J' (ceiling_of_N := 1) le_rfl (fun P _ => Nat.coprime_one_left P) h_dual_deriv_2.1
    (by
      show (Fintype.card (ZMod Q₂) : ℝ) ≤ Real.exp (4 * s.T)
      rw [ZMod.card]
      calc (Q₂ : ℝ) = Real.exp (Real.log Q₂) := (Real.exp_log h_q2_pos).symm
        _ ≤ Real.exp (4 * s.T) := Real.exp_le_exp.2 (by linarith))
    deriv_u_eq_one h_third (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) analytic_action_data (by
      refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds (B := fun ω => Q₂ - Q ≤ (D ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have hVl : (V ω).val < Q := ZMod.val_lt _
        have cast_val_eq : (ι (V ω)).val = (V ω).val := hcast _ (by omega)
        have bound_add_diophantine_approximation_bounds_7 : (D ω + ι (V ω)).val = (D ω).val + (V ω).val := by
          rw [ZMod.val_add_of_lt (by rw [cast_val_eq]; omega), cast_val_eq]
        have key : (((D ω + ι (V ω)).val : ℕ) : ℤ) = (((D ω).val : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * (((V ω).val : ℕ) : ℤ) := by
          rw [bound_add_diophantine_approximation_bounds_7]; push_cast; ring
        exact key
      · refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.val_lower_bound_measure h_dual_deriv_2 (Q₂ - Q)).trans ?_
        rw [Nat.sub_sub_self h_bound_q_two]
        show (Q : ℝ) / Q₂ ≤ s.τ / 4
        rw [div_le_div_iff₀ h_q2_pos (by norm_num)]
        linarith)
  rw [hJ'] at hunit
  have h_discrepancy_bound : probability_x (fun ω => lift_vec_to_O V₃ ω ≠ lift_vec_to_O V₂ ω) ≤ (q : ℝ) / Q := by
    refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      have h_aeval_zero_2 : (X ω).val < q := ZMod.val_lt _
      have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
        rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hV : (V ω).val = (B ω).val + (X ω).val := by
        show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
        rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
      have h32 : V₃ ω = V₂ ω := by
        show D ω + ι (V ω) = D ω + ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂)
        simp only [hι, hV, Nat.cast_add, Int.cast_natCast]
        ring
      show (((V₃ ω).val : ℕ) : ℤ) = (((V₂ ω).val : ℕ) : ℤ)
      rw [h32]
    · refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.val_lower_bound_measure h_bounded_2 (Q - q)).trans ?_
      rw [Nat.sub_sub_self h_mem_3]
  have h_q_over_q_bound : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_log_height_nonneg_2]
    have t_plus_s1_ne : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ t_plus_s1_ne.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have q_div_q_le_quarter : (q : ℝ) / Q ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ s.T ^ 10 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    exact h_q_over_q_bound.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h4)
  have third_component_4 := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w J₂ J₂ analytic_action_data proper_analytic_data_21 q_div_q_le_quarter h_discrepancy_bound
  have hd : dist (J.Y V ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J₂.Y V₂ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤
      50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
        20 * entropy_growth_bound (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T)) := by
    have h2 : dist (J₂.Y V₃ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J₂.Y V₂ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤
        dist (J₂.Y V₃) (J₂.Y V₂) := by
      have := op_lipschitz (J₂.Y V₃) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J₂.Y V₂) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
      simpa using this
    calc dist (J.Y V ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J₂.Y V₂ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
        ≤ dist (J.Y V ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J₂.Y V₃ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) +
          dist (J₂.Y V₃ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (J₂.Y V₂ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (by rw [dist_comm]; exact hunit) (h2.trans third_component_4)
  have ha0 : (J.Y V).step_mean = 0 := J.mean V deriv_u_eq_one
  have bilinear_form_add_left_pointwise_product_bilinear_shift : stabilizer_of_coloring (shifted_pair B X) (J.Y V) := stabilizer_of_coloring.mono (J.fix V deriv_u_eq_one) h_shifted_pair_meas
  have step_mean_zero_19 : (J₂.Y V₂).step_mean = 0 := J₂.mean V₂ proper_analytic_data_21
  have stabilizer_shifted_pair_3 : stabilizer_of_coloring (shifted_pair (fun ω => D ω + ι (B ω)) X) (J₂.Y V₂) :=
    stabilizer_of_coloring.mono (J₂.fix V₂ proper_analytic_data_21)
      (independent_family_measure.loc_composed_measurable (shifted_pair B'' X) (fun p : ZMod Q₂ × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q₂)))
  have h_distance_bound_4 := (jacobian_chart_compatibility_lifting.distance_bound_with_tower_shift w.A h_cubic ι ha0 bilinear_form_add_left_pointwise_product_bilinear_shift step_mean_zero_19 stabilizer_shifted_pair_3 hd hip).2.2
  have hH : H B = Real.log Q := by rw [h_bounded_2.H, ZMod.card]
  rw [hH] at h_distance_bound_4
  exact h_distance_bound_4

theorem dist_bound_by_inverse_T (hS : uniform_nonempty_property) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (s : sieve_parameter_context) (g : Parameters) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      diophantine_approximation_triple c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.field_sieve_data s Q a) (B : product_finite_type → ZMod Q) (X : product_finite_type → ZMod q), uniform_random_variable (shifted_pair B X) →
        dist (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
          (preserves_truncation X (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ (4 * s.T)⁻¹ := by
  obtain ⟨c, hc⟩ := independent_concentration_bound hS 4 5
  refine ⟨c + 2, ?_⟩
  intro w s g q₀ l L m a q _ h_set_eq_singleton Q _ hQ h_log_eq J B X hBX
  refine (hc w s g q₀ l L m a q (h_set_eq_singleton.mono (by omega)) Q hQ h_log_eq J B X hBX).trans ?_
  obtain ⟨⟨⟨e2_intertwining, -⟩, -⟩, -⟩ := h_set_eq_singleton.mono (show 2 ≤ c + 2 by omega)
  have hT := s.sc_T_lower_bound
  have valuation_subring_integral : 0 < s.T := by linarith
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_tau_bound : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ valuation_subring_integral]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := e2_intertwining
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.tau_le_bound_2
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.chain_edge_lengths_positive.le valuation_subring_integral.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_q_over_q_bound : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_log_height_nonneg_2]
    have t_plus_s1_ne : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ t_plus_s1_ne.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact polynomial_decay_error_bounds.error_bound_for_large_T hT (by positivity) h_q_over_q_bound s.tau_positive_2.le h_tau_bound (by positivity) le_rfl le_rfl
    (Real.log_nonneg h_q_plus_one_bound) (by linarith)

theorem dist_bound_by_inverse_T_power (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (s : sieve_parameter_context) (g : Parameters) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      diophantine_approximation_triple c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ c ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.field_sieve_data s Q a) (B : product_finite_type → ZMod Q) (X : product_finite_type → ZMod q), uniform_random_variable (shifted_pair B X) →
        dist (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
          (preserves_truncation X (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ (s.T ^ c₁)⁻¹ := by
  obtain ⟨c, hc⟩ := independent_concentration_bound hS (2 * c₁ + 2) (2 * c₁ + 2)
  refine ⟨c + 8 * c₁ + 10, ?_⟩
  intro w s g q₀ l L m a q _ h_set_eq_singleton Q _ hQ h_log_eq J B X hBX
  have hT := s.sc_T_lower_bound
  have valuation_subring_integral : 0 < s.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ s.T := by linarith
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_good_pair_2 : (q : ℝ) * s.T ^ (8 * c₁ + 10) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) (by positivity)) hQ
  have aeval_ne_zero_2 : (q : ℝ) * s.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) (by positivity)) hQ
  refine (hc w s g q₀ l L m a q (h_set_eq_singleton.mono (by omega)) Q aeval_ne_zero_2 h_log_eq J B X hBX).trans ?_
  obtain ⟨⟨⟨heC, -⟩, -⟩, -⟩ := h_set_eq_singleton.mono (show 8 * c₁ + 10 ≤ c + 8 * c₁ + 10 by omega)
  have hτ : s.τ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    have he0 := s.chain_edge_lengths_positive
    have h1 : s.e / s.T ≤ s.e := div_le_self he0.le analytic_approx
    have he1 : s.e ≤ 1 := s.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; exact analytic_approx)
    have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
      pow_le_of_le_one (by positivity) (h1.trans he1) (by norm_num)
    exact s.tau_le_bound_2.trans (h2.trans (h1.trans heC))
  have h_q_over_q_bound : (q : ℝ) / Q ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    rw [div_le_iff₀ h_log_height_nonneg_2]
    have hsn_consequence : 0 < s.T ^ (8 * c₁ + 10) := by positivity
    calc (q : ℝ) = (s.T ^ (8 * c₁ + 10))⁻¹ * (q * s.T ^ (8 * c₁ + 10)) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ hsn_consequence.ne', one_mul]
      _ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ * Q := mul_le_mul_of_nonneg_left h_good_pair_2 (by positivity)
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact polynomial_decay_error_bounds.generalized_error_bound_polynomial_decay c₁ hT (by positivity) h_q_over_q_bound s.tau_positive_2.le hτ (by positivity) le_rfl le_rfl
    (Real.log_nonneg h_q_plus_one_bound) (by linarith)

end spectral_character_approximation.smooth_number_approximation
