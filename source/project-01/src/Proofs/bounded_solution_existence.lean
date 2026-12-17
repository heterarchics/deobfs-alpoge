import Proofs.lattice_matrix_transfer
import Proofs.divisibility_uniform_bound

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.matrix_bound_from_data axiom_bundle_derivations Matrix Complex IntermediateField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem reindex_slice.F_b_relation (main_hypotheses_implication_lie_lattice_entry_bounds : derivation_commutator_bounds) {g M R₀ : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R₀) (hκ : g ≤ R₀) (monoid_inequality_bound : approximation_growth_bounds.bounded_truncation_existence g M R₀) (lt : approximation_growth_bounds.descent_with_bound g M R₀)
    (ht : approximation_growth_bounds.alternative_bound_or_subalgebra g M R₀) : ∃ b ≤ approximation_growth_bounds.E 2 R₀, ∀ (τ : valuation_ring_structure g) k, closure_under_ops_analytic_closure_operations M k τ →
      ∃ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness (99 * r) R₀ ∧ ∀ (τ : valuation_ring_structure g) k, closure_under_ops_analytic_closure_operations M k τ → Module.finrank ℚ (minimal_sub_object τ) < r →
      ∃ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, a_prime_decomposition⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := log_bound_to_power_bound a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, approximation_growth_bounds.tower_step_bound hR (by
        rw [a_prime_decomposition]; have := approximation_growth_bounds.iterate_ge_self_approximation_growth_bounds (99 * r) R₀; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default), fun τ k hk hr => ?_⟩
      clear β
      have e := (main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, alg_closed_val_extension_root, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := monoid_inequality_bound τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).2.2.2.2 𝔫 alg_closed_val_extension_root nm nn) nm n0 nd
        obtain ⟨N₁, c1, box_power⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast box_power).trans
          (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (real_matrix g ℚ) + 1)
  replace β := β.trans (approximation_growth_bounds.tower_le_exp_two (approximation_growth_bounds.le_one_of_le_enum hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default)))
  exact ⟨b, β, fun τ k hk => key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (minimal_sub_object τ).toSubmodule))⟩

open approximation_growth_bounds in
theorem numeral_result (num : ackermann_growth_bounds_3) : order_bound_under_map := by
  intro g R k τ s f o
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := s.2 g le_rfl
  have hM : 0 < tag_of g := Nat.factorial_pos _
  have gt_implies_trivial_gt := main_conjecture_statement_holds_approximation_growth_bounds g _ hM dvd_rfl
  have ceil_t_pow : E 80 (E 20 (tag_of g)) ≤ R := by
    rw [E_add_cancel]
    exact ((E_ackermann5_bound (lt_ack_right 5 _).le _).trans (ack_le_ack le_rfl (by norm_num))).trans field_extension_valuation_closure
  clear field_extension_valuation_closure
  generalize tag_of g = M at hM gt_implies_trivial_gt ceil_t_pow
  generalize E 20 M = b at gt_implies_trivial_gt ceil_t_pow
  have sc_iterate_predicate := gt_implies_trivial_gt.sigma_tendsto_at_top
  obtain ⟨e1, e2⟩ := frame_with_hypothesis_implies J.frame_structure_instance lie_algebra_divisibility_approximation_growth_bounds_3 g M b gt_implies_trivial_gt
  have lv : number_theoretic_transfer.growth_parameters g M := ⟨dvd_trans ⟨4, rfl⟩ gt_implies_trivial_gt.dvd, ⟨_, gt_implies_trivial_gt.fin_prod_embedding, J.finset_membership_characterization g M hM⟩, gt_implies_trivial_gt.implies_4, _, e1⟩
  have h := J.alternative_bound_from_bundle_holds g M _ lv ⟨gt_implies_trivial_gt.mono (E_geq_R_monotone_lower_bound 30 b), e1, (epsilon_index.eqn (finite_zero_set_completeness_axiom_bundle_derivations ⟨⟩) epsilon_index.cut g M b gt_implies_trivial_gt lv).mono (up le_rfl)⟩
  rw [E_add_cancel] at h
  obtain ⟨β, hβ, key⟩ := reindex_slice.F_b_relation (comprehensive_lie_solution_properties_holds ⟨⟩) (sc_iterate_predicate.E _) (T_lower_bound_via_x _ gt_implies_trivial_gt.g_le_b) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_add_cancel] at hβ
  replace hβ : β ≤ R := (up hβ).trans ceil_t_pow
  obtain ⟨C, hC, symplectic_action_implies_matrix_en⟩ := T.conclusion_lie_lattice_entry_bounds_3 helper_lemma (standard_and_rational_evaluation_from_axioms ⟨⟩) (recursive_finset.spectrum_map_composition recursive_finset.spectrum_map_comp_4) g M _ _ gt_implies_trivial_gt.base hM b sc_iterate_predicate gt_implies_trivial_gt.le.1 gt_implies_trivial_gt.le.2
  have secondary_classification_result : 8 * M ^ 2 * C ≤ R := le_trans (up (hensel_derivative_val_one_factorization (k := 1) sc_iterate_predicate
    (Le.mul (Le.mul Le.le_of_le_default (Le.pow (Le.le_of_le_R (T_lower_bound_via_x 1 gt_implies_trivial_gt.le.1)) Le.le_of_le_default)) (Le.le_of_le_R hC)))) ceil_t_pow
  clear ceil_t_pow h e1 e2 hC
  have pr := primitive_root_exp_one_over_8M2 hM
  have integer_iterate : IsIntegral ℚ _ := (pr.isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional integer_iterate
  have eval_composed_with_w_is_zero : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ 8 * M ^ 2 := by
    rw [adjoin.finrank integer_iterate, ← Polynomial.cyclotomic_eq_minpoly_rat pr (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain ⟨k₁, a, d₁⟩ := symplectic_action_implies_matrix_en τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance
    (le_sup_left (b := k) (mem_adjoin_simple_self _ _)) fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := o.2 σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  have d₂ : Module.finrank ℚ k₁ ≤ power_sum_product_bound 1 R (Module.finrank ℚ k) := by
    refine le_trans ?_ ((num.2.1 0 R _ s.1).2.2 R le_rfl).1
    rw [Finset.card_singleton, mul_one] at d₁
    refine (d₁.trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ eval_composed_with_w_is_zero)))).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (secondary_classification_result.trans ((Nat.le_mul_self R).trans (Nat.lt_pow_self (by norm_num)).le))
  obtain ⟨N, cN, hN⟩ := key τ k₁ a
  replace hN : N ≤ power_sum_product_bound 2 R (Module.finrank ℚ k) := (hN.trans (Nat.pow_le_pow_right (by omega) hβ)).trans
    (num.1 0 1 2 R _ _ s.1 (by omega) (by omega) d₂)
  obtain ⟨γ, hγ⟩ := gt_implies_trivial_gt.red.1 τ o.1
  have decode_index := gt_implies_trivial_gt.red.2.1 _ hγ
  obtain ⟨𝔥, a1, a2⟩ := (galois_action_preserves_conditions_consequence ⟨⟩ g γ τ).1 N cN
  have germ_rep : (0 : ℝ) < matrix_quadratic_form_bounds.N.subgroup_map g := by exact_mod_cast matrix_quadratic_form_bounds.N.positivity_siegel_theta_bound_2 g
  obtain ⟨κ, hκ, auxiliary_lie_divisor_coefficient_bound⟩ := lie_algebra_growth_bound_from_invariant_and_analytic lie_algebra_invariant_properties_main base_case_analytic_bound g _ (one_div_pos.2 germ_rep) R s.1 (by omega)
    (by rw [one_div, inv_inv]; exact_mod_cast existence_of_t_and_pi)
  have l : (N + 2) ^ κ ≤ power_sum_product_bound 16 R (Module.finrank ℚ k) := (Nat.pow_le_pow_right (by omega) hκ).trans
    (num.1 13 2 16 R _ _ s.1 (by omega) (by omega) hN)
  refine ⟨γ, 𝔥, decode_index, a1, fun x m => Submodule.span_mono ?_
    ((auxiliary_lie_divisor_coefficient_bound 𝔥 _ ((maximal_lie_algebra_slice_properties_hold g _).2.1 𝔥 a1.1).1).1 N decode_index a2 m)⟩
  rintro y ⟨parameter_y_at_least_one, z, y2, h_zero_set_cover⟩
  exact ⟨parameter_y_at_least_one, z, y2, fun i j => (h_zero_set_cover i j).trans (by exact_mod_cast l)⟩

end complex_torus_lattice.P
