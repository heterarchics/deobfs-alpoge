module
public import Proofs.lipschitz_entropy_bound
public import Proofs.analytic_averaged_bound
public import Proofs.approximation_error_bounds
public import Proofs.modular_lift_approximations
public import Proofs.sc_nonneg_modular_lift
public import Proofs.truncated_modular_structure
public import Proofs.additive_combinatorics_sieve_13
public import Proofs.entropy_sqrt_inequalities
public import Proofs.uniform_fiber_cardinality
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions
import Proofs.independent_family_props
import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem sum_zero_is_zero_additive_combinatorics_sieve {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (s : Finset σ) :
    span_of_finset_pairwise s (fun _ => (0 : X)) = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, normed_smul_metric_space.op_zero_right]

namespace modular_data_structure

theorem field_cone_final_bound (hR : local_uniqueness_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc sc' : sieve_parameter_context) (g : Parameters) (Lp : ℕ)
    (t : flat_sequence g Lp) (L : modular_data_structure) (G₀ e₀ ε₀ : ℝ), L.parameter_constraints_modular_lift_approximations c sc' g t G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (L.N : ℝ) → (L.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β → sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < L.n →
    Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T →
    ∀ (extended_configuration_data : ∀ r k, w.approximation_structure_field_sieve_construction sc'.ω (L.modulus_exponent_shifted k) sc'.n (t.trunc r).iterative_join G₀ G₀ e₀ sc'.τ ε₀)
      (to_real_block_matrix : ∀ r k, w.approximation_structure_field_sieve_construction sc'.ω (L.M k) sc'.n (t.trunc r).iterative_join G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k (X : saturation_set → ZMod (L.modulus_exponent_shifted k)), proper_analytic_action_data X → p_adic_norm_formula ((extended_configuration_data r k).Y X) ≤ 2 * √sc.T) →
    ∀ (n' : ℕ), L.n ≤ n' → n' ≤ 2 * L.b * L.n + L.b₀ → ∀ κ : ℝ, 0 ≤ κ → 16 * (L.n : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < L.n → -κ ≤ fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
          (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((to_real_block_matrix (L.n - k) k).Y (real_span_lie (L.M k) (L.tower_one_lower_bound k)))) →
    fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
          (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ((to_real_block_matrix L.n 0).Y (real_span_lie (L.M 0) (L.tower_one_lower_bound 0))) ≤ 1 / (2 * sc.T) := by
  obtain ⟨c₁, h_det_norm_lower_bound⟩ := field_approximation_distance_bound hR
  obtain ⟨c₂, h_approx_cond_3⟩ := field_galois_action_distance_bound hR
  refine ⟨max (max c₁ c₂) 3, ?_⟩
  intro w sc sc' g Lp t L G₀ e₀ ε₀ hF hT' hN1 hN2 hβ coroot_commutes_with_other_e quadratic_form_real_part_nonnegativity hT extended_configuration_data to_real_block_matrix left_kernel_of_one_minus_eps n' hn hk κ hκ h_tower_bound_2 hpos
  have hF₁ : L.parameter_constraints_modular_lift_approximations c₁ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hF₂ : L.parameter_constraints_modular_lift_approximations c₂ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have h_iterated_bounds : L.parameter_constraints_modular_lift_approximations 3 sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have h_z_power_bound : (100 : ℝ) ≤ sc'.T := sc'.sc_T_lower_bound
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have beta_ne_zero : 0 ≤ g.β := le_trans (by positivity) hβ
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  obtain ⟨gc, expression_valuation_geometric_conditions_5, alg_elem_in_bot_over_alg_closed, h_det_is_unit_3, h_continuous_ext⟩ := L.flat_measure_construction
  have hB := h_det_norm_lower_bound w sc' g Lp t L G₀ e₀ ε₀ hF₁ extended_configuration_data to_real_block_matrix
  have hS : ∀ j < L.N, dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • (gc j • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)))
      ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤
      2 * L.n * g.β / sc'.T + 20 * L.n * sc'.e * g.β := fun j hj =>
    h_approx_cond_3 w sc' g Lp t (L.truncated_structure j hj) G₀ e₀ ε₀ (hF₂.truncated_structure j hj) extended_configuration_data (gc j) (fun k hk => (alg_elem_in_bot_over_alg_closed j hj).1 k hk)
  have hu3 : sc'.T ^ 3 ≤ (L.u : ℝ) := h_iterated_bounds.tendsto_bound
  have u_pos : (0 : ℝ) < L.u := lt_of_lt_of_le (by positivity) hu3
  have hx0 : 0 ≤ ((L.n : ℝ) + 2) / L.u := by positivity
  have h_prod_ne_zero : ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := by
    rw [div_le_iff₀ u_pos]
    have h3 : (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 = sc'.T := by field_simp
    calc ((L.n : ℝ) + 2) ≤ sc'.T := hF.card_le
      _ = (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 := h3.symm
      _ ≤ (sc'.T ^ 2)⁻¹ * L.u := mul_le_mul_of_nonneg_left hu3 (by positivity)
  have hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2 := by
    refine le_trans h_prod_ne_zero ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have norm_eq_self_2 : 24 * (L.n : ℝ) ≤ sc.T := by
    have h_log_ge_one_2 : (4 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      have h0 := (Real.exp_pos 1).le
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := by gcongr
        _ ≤ 100 := by norm_num
    have log_u_bound_2 : (4 : ℝ) ≤ L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
      have h1 : (100 : ℝ) ≤ (L.u : ℝ) := le_trans (by nlinarith) hu3
      have h2 : Real.log (L.u : ℝ) = L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
        simp [modular_data_structure.u, Real.log_pow]
      rw [← h2]
      exact le_trans h_log_ge_one_2 (Real.log_le_log (by norm_num) h1)
    have corollary_Q : 6 * L.b * L.n ≤ 2 * L.b * L.n + L.b₀ := by nlinarith [L.sieve_width_bound, L.b_bound]
    have hlq : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_nonneg integral_valued_implies_bounded_denominator
    have h1 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) =
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_pow _ _
    have h2 : ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) ≤
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast corollary_Q) hlq
    have h3 : 24 * (L.n : ℝ) ≤ ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left log_u_bound_2 (by positivity : (0 : ℝ) ≤ 6 * L.n)
      nlinarith
    linarith
  have factorial_degree_bound : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc'.T := le_trans hT hTT'
  have hcop := main_theorem_lower_bound w sc' g t L extended_configuration_data to_real_block_matrix hn hk quadratic_form_real_part_nonnegativity gc expression_valuation_geometric_conditions_5 h_continuous_ext
    (fun j hj => h_det_is_unit_3.1.comp fun x => x ⟨j, hj⟩) hκ hB hS hpos factorial_degree_bound hu
  have hq : (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n) =
      (L.q₀ : ℕ) ^ (n' - L.n) * (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n') := by
    rw [← pow_add]; congr 1; omega
  have hY' : proper_analytic_action_data fun ω (j : Fin L.N) => ((((expression_valuation_geometric_conditions_5 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) :=
    h_det_is_unit_3.comp (product_map_preserves_property_additive_combinatorics_sieve fun _ => zmod_division_map_property hq)
  have h_card_product : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
    rw [ZMod.card]
    refine le_trans ?_ hT
    push_cast
    exact Real.log_le_log (pow_pos (by linarith) _) (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by omega))
  have hvol : (w.A.pl L.q₀).atom_2 ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) = 0 :=
    ((w.A.pl L.q₀).g_lipschitz_and_bilinear_bound _ 0).2.1
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have epsilon_minus_one_mem : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx_3)
  have hsum := averaged_lower_bound w _ hvol (fun (j : Fin L.N) ω => ((((expression_valuation_geometric_conditions_5 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) hY' (by positivity) h_card_product hε epsilon_minus_one_mem
    (fun j => hcop j j.2)
  have hX : p_adic_norm_formula (L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data) ≤ L.n * (2 * √sc.T) := by
    unfold modular_data_structure.family_from_indexed_data
    have h0 := sum_zero_is_zero_additive_combinatorics_sieve (X := w.A.M.F) (Finset.range L.n)
    calc p_adic_norm_formula (span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (L.X k))
        = dist (span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (L.X k))
            (span_of_finset_pairwise (Finset.range L.n) fun _ => (0 : w.A.M.F)) := by rw [h0]; rfl
      _ ≤ ∑ k ∈ Finset.range L.n, dist ((extended_configuration_data (L.n - k) k).Y (L.X k)) 0 := dist_weighted_avg_le_sum_dist _ _ _
      _ ≤ ∑ _k ∈ Finset.range L.n, 2 * √sc.T :=
          Finset.sum_le_sum fun k hk => left_kernel_of_one_minus_eps _ _ _ (L.component_validity (Finset.mem_range.1 hk))
      _ = L.n * (2 * √sc.T) := by simp
  have hD : dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) chain_of_boxes.o ≤
      g.β * p_adic_norm_formula (L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data) := by
    rw [(w.A.pl L.q₀).dist_projection_to_origin_eq_norm]
    calc p_adic_norm_formula (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data).is_rat_of
        ≤ p_adic_norm_formula (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data) := step_function_structure_entropy_decomposition_determinant.le_R (w.A.pl L.q₀).sub_unit_trivial _
      _ = g.β * p_adic_norm_formula (L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data) := by
          rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ beta_ne_zero]
  have h_mutual_info_bound : mutual_info_fano_fintype (((L.n : ℝ) + 2) / L.u) sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have h_iterate_sum_bound : sc.T ^ 12 ≤ sc'.T ^ 2 := by
      rw [hT', ← pow_mul]; exact pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    apply entropy_linear_bound_under_constraints hx0 (by positivity) hu
    · calc ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := h_prod_ne_zero
        _ ≤ (sc.T ^ 12)⁻¹ := inv_anti₀ (by positivity) h_iterate_sum_bound
        _ ≤ 2 * ((sc.T ^ 3)⁻¹) ^ 4 := by
            rw [inv_pow, ← pow_mul]
            have : (0 : ℝ) ≤ (sc.T ^ 12)⁻¹ := by positivity
            linarith
    · apply product_sqrt_inequality hx0 (by positivity)
      have := mul_le_mul_of_nonneg_right h_prod_ne_zero (sq_nonneg sc'.T)
      rwa [inv_mul_cancel₀ (by positivity)] at this
  have hF0 : 0 ≤ mutual_info_fano_fintype (((L.n : ℝ) + 2) / L.u) sc'.T := Real.sqrt_nonneg _
  exact main_inequality_bound_additive_combinatorics_sieve_4 h_sc_lower_bound hT' hN1 hN2 hβ coroot_commutes_with_other_e (Nat.cast_nonneg _) norm_eq_self_2 h_tower_bound_2 hF0 h_mutual_info_bound dist_nonneg hX dist_nonneg hD
    le_rfl le_rfl hsum

end modular_data_structure
end additive_combinatorics_sieve
