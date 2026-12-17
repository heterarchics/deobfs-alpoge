import Proofs.bounded_existence_chains
import Proofs.covers_log_bound
import Proofs.approximation_strategy
import Proofs.polynomial_growth_bounds_2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField
attribute [local irreducible] fast_growing_bounds_algebraic.A
theorem main_theorem_10_hypotheses : fast_growing_bounds_algebraic.H.main_conjecture_chain_3 := by
  intro le_H_plus_one_times_pi sc_implies cls s1 s2 S D ζ normalized_valuation_ratio_diophantine_approximation_and_valuation m₀ cast_vec_int_to_rat eval_shift_hom index_three submatrix_2
  have f_preserves_bound := cast_vec_int_to_rat.mk_derivative_from_leibniz.tower_one_lower_bound
  choose m c mod_p_map qc sp using fun t => (show fast_growing_bounds_algebraic.bounded_growth_height_transcendence.def_family_of_subgroups t by cases t; exacts [s2, s1]) D _ ζ cast_vec_int_to_rat.epsilon_M m₀ normalized_valuation_ratio_diophantine_approximation_and_valuation cast_vec_int_to_rat.cast_vec_int_to_rat index_three eval_shift_hom
  choose e root_of_unity_map he using fun t => fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (cast_vec_int_to_rat.up (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer index_three) (mod_p_map t) (qc t) (fast_growing_bounds_algebraic.gl_scaling_invariance.p_adic_prime_nonzero submatrix_2))
  choose d weighted_matrix_sum hd using fun t => approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow (c t)).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).add
    ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow (c t)).mul ((((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow (c t)).mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow (c t))).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).pow (e t)))
  replace weighted_matrix_sum : ∀ t, d t ≤ fast_growing_bounds_algebraic.A 340 normalized_valuation_ratio_diophantine_approximation_and_valuation := fun t => by
    rw [weighted_matrix_sum]
    have := qc t
    have := root_of_unity_map t
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := weighted_matrix_sum true
    have := weighted_matrix_sum false
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun subgroup_finiteness_property_base s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((le_H_plus_one_times_pi D U y (almost_complex_lattice_automorphic.L.strong_implies_weak_condition a1)).2.1 N).1 den
  have height_bound_implications : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have p_adic_prime_nonzero := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have eta_pos := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have lie_adjoint_and_bilinear_forms : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := diophantine_union (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (diophantine_triple_conditions (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, valuation_ring_contraction O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ field_data (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ diophantine_triple_conditions (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, ack_monotone_add, n⟩ := sc_implies k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, ack_monotone_add, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr lie_adjoint_and_bilinear_forms hk hq
    have hd := hd t P lie_adjoint_and_bilinear_forms
    have bad_prime_condition : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd bad_prime_condition
    have has_rational_scaling := Nat.mul_le_mul bad_prime_condition bad_prime_condition
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P has_rational_scaling
    have double_submodule_via_product : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos bad_prime_condition (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have matrix_auxiliary_linear_relation_existence : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 bad_prime_condition
    have w_is_grade_zero : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := main_conjunction_structure.sum_beta_bound (W := compatible_subring_structure (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩
        refine ((he t I x k' y' U N _ v r w bound_iterated (le_two_pow_T _ double_submodule_via_product).1 k_leq_R_bound ⟨a1, a2⟩ pr (lie_adjoint_and_bilinear_forms.trans u1) (card_le_two_pow_T.trans double_submodule_via_product)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (le_two_pow_T _ double_submodule_via_product).2).resolve_left fun h => subgroup_finiteness_property_base (bound_monotonicity_diophantine_approximation_valuation_3 h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have g_inverse_lipschitz : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith
end almost_complex_lattice_automorphic.H.U
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
attribute [local irreducible] fast_growing_bounds_algebraic.A
theorem existence_bounded_degree {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (sz : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.H.apply_h_to_D_from_S S D c) (max_distance : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.H.apply_h_to_D_from_S2 S D c) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.alternative_bound_or_subalgebra (S.C D) c := by
  obtain ⟨c, q, sz⟩ := sz
  obtain ⟨c', q', max_distance⟩ := max_distance
  refine ⟨(c + 2) * (c' + 3), by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fun y k N hk hN => or_iff_not_imp_right.2 fun no => ?_⟩
  obtain ⟨k₀, g⟩ := existence_of_k_zero hk
  haveI := hk.2.1
  haveI := g.1.2.1
  haveI : NumberField k₀ := {}
  have d0 : (Module.finrank ℚ k₀ : ℝ) ≤ Module.finrank ℚ k := Nat.cast_le.2 (IntermediateField.finrank_le_of_le_right (g.2 k hk))
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have l1 : 1 ≤ Real.log (3 * N) := by
    obtain ⟨_, -, -, n, -⟩ := hN
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have w_of_EE_identity := le_mul_of_one_le_right (zero_le_one.trans d1) l1
  have w_of_WEx_identity := le_mul_of_one_le_left (zero_le_one.trans l1) d1
  rw [pow_mul] at no ⊢
  obtain ⟨a1, a2⟩ : Module.finrank ℚ k₀ + Real.log (3 * N) + 2 ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) ∧
      2 * ((Module.finrank ℚ k₀ : ℝ) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) := by
    have u := pow_le_pow_left₀ (by positivity) (add_le_add (d0.trans w_of_EE_identity) (le_refl 2)) c
    generalize Module.finrank ℚ k * Real.log (3 * N) = W at w_of_EE_identity w_of_WEx_identity u ⊢
    have u1 : 1 ≤ (W + 2) ^ c := one_le_pow₀ (by linarith)
    have double_submodule_via_product : 2 * W + 2 ≤ (W + 2) ^ 2 := by nlinarith
    rw [pow_add]
    exact ⟨by nlinarith, by nlinarith⟩
  generalize (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) = A at no a1 a2 ⊢
  have A2 : 2 ≤ A := by linarith [(Module.finrank ℚ k₀).cast_nonneg (α := ℝ)]
  have A1 : 1 ≤ A ^ c' := one_le_pow₀ (by linarith)
  obtain ⟨η, h⟩ := condition_k_implies_exists_eta g.1
  have st : ∀ n : ℕ, (S.C D).bounded_growth_embeddings k₀ y (η * (1 / 2) ^ n + A * (A ^ c' + 1)) := fun n => by
    induction n with
    | zero => exact monotone_property_preservation h le_rfl (by rw [pow_zero, mul_one]; exact le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      refine monotone_property_preservation (sz y k₀ _ g.1 ((max_distance y k₀ N _ A g hN ih a1).resolve_right fun ⟨U, X, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ =>
        no ⟨U, X, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩)) le_rfl ?_
      have := ih.1
      refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' two_pos).2 a2) (by positivity)).trans_eq ?_
      field_simp
      ring
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul η).eventually_lt_const
    (by rw [mul_zero]; exact one_pos)).exists
  refine monotone_property_preservation (st n) (g.2 k hk) ?_
  have : 4 * A ≤ A ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 A2) (sq_nonneg (A + 1))]
  rw [pow_add]
  nlinarith
theorem prime_ideal_height_lift {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {c c' : ℕ} (h : fast_growing_bounds_algebraic.alternative_bound_or_subalgebra C c) (l : c ≤ c') : fast_growing_bounds_algebraic.alternative_bound_or_subalgebra C c' := fun y k N a b => by
  have : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have e := pow_le_pow_right₀ (show 1 ≤ Module.finrank ℚ k * Real.log (3 * N) + 2 from
    one_le_two.trans (le_add_of_nonneg_left (by positivity))) l
  exact (h y k N a b).imp (monotone_property_preservation · le_rfl e) fun ⟨U, X, p, q, r, s, t⟩ => ⟨U, X, p, q, r, s, t.trans e⟩
theorem main_hypothesis_bundle_instance : fast_growing_bounds_algebraic.H.radius_growth_property := fun S D _ f_preserves_bound sz max_distance => let ⟨_, q, h⟩ := existence_bounded_degree f_preserves_bound S D sz max_distance; prime_ideal_height_lift h q
theorem main_theorem_17 : fast_growing_bounds_algebraic.H.main_conjecture_chain_4 := fun eval_shift_hom local_section_existence_consequence max_distance ht S D R i => by
  have f_preserves_bound := i.mk_derivative_from_leibniz.tower_one_lower_bound
  have u : R ≤ fast_growing_bounds_algebraic.A 20 R := fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl
  obtain ⟨ζ, a, z, e, m, b, submatrix_2⟩ := local_section_existence_consequence D _ R f_preserves_bound i.r i.cl i.submatrix_2
  exact prime_ideal_height_lift (ht S D (fast_growing_bounds_algebraic.A 380 R) (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound) (fast_growing_bounds_algebraic.gl_scaling_invariance.p_adic_prime_nonzero i.sz) (fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (max_distance S D ζ _ m ⟨i.mk_derivative_from_leibniz.up u, z, ⟨fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound, i.r.trans u, a, fast_growing_bounds_algebraic.H.separating_set_monotone i.cl u⟩,
    fast_growing_bounds_algebraic.gl_scaling_invariance.p_adic_prime_nonzero i.weight_div_mul_left, fast_growing_bounds_algebraic.gl_scaling_invariance.p_adic_prime_nonzero i.modular_form_norm_estimates, e⟩ (eval_shift_hom S D) (b.trans u) (fast_growing_bounds_algebraic.gl_scaling_invariance.p_adic_prime_nonzero submatrix_2)))) (fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (fast_growing_bounds_algebraic.gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)))
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
