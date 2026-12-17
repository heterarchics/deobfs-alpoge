import Proofs.diophantine_approximation_bounds_10
import Proofs.analytic_eval_integrality
import Proofs.weighted_homogeneity
import Proofs.univariate_slice_roots
import Proofs.galois_extension_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.F
open MvPolynomial W W.weighted_homogeneous_constructions A V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
theorem constant_function_relation (e c : ℕ) (rel : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : definable_lattice_transfer => h e) c) : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun _ : True => index_type_constructor e) c := by
  intro κ Λ _ _ ω j Y k k' a p h b l kappa_injective kY hi hr hd property_B_monotone_in_R block_extract_lower_right index_three p0 hx H
  obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := integer_bound (Δ := evaluate_group_homomorphism_at_point e (Fintype.card κ) Y) hi hd (by
    simpa only [eval_homomorphism_eq, evaluate_group_homomorphism_at_point, Nat.cast_id] using digit_weighted_with_piecewise_gamma _ ω hr (wt := 1) (p := fun o => integer_cast_bound_at_level (b o)) fun o => transform_preserves_total_degree ((block_extract_lower_right o).1.trans (mul_one Y).ge)) index_three p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (bound_iterated e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [bound_iterated]
    simp only [Nat.cast_id]
    generalize (e + 1) * (evaluate_group_homomorphism_at_point e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (integer_cast_bound_at_level a) (p_lifts_to_ring M fun i => integer_cast_bound_at_level (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (int_weight_to_lie v a) (p_lifts_to_ring M fun i => int_weight_to_lie v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, map_ex_commutes_with, eval_homomorphism_eq]
  have height_of_evaluation : ∀ o, (q o).totalDegree ≤ Y * option_degree_weight k o := fun o => by
    cases o
    exacts [transform_preserves_total_degree (property_B_monotone_in_R.1.trans (Nat.le_mul_of_pos_right Y kappa_injective)), total_degree_linear_combination_bound M (fun i => transform_preserves_total_degree ((block_extract_lower_right i).1.trans (mul_one Y).ge)) _]
  have i_two_ge_one := divisor_x_is_variable ω (option_degree_weight k) q
  have inv_gamma_mul_eq_one := digit_weighted_with_piecewise_gamma _ ω hr height_of_evaluation
  rw [hq] at i_two_ge_one inv_gamma_mul_eq_one
  obtain ⟨d, d0, d1, D4_vec_mul_injective⟩ := rel _ _ (good_point_structure_analytic_rigidity_jet_transfer ω) (int_weight_to_lie · a) (fun v => p_lifts_to_ring M fun i => int_weight_to_lie v (b i)) k (evaluate_group_homomorphism_at_point e (Fintype.card κ) Y)
    ((bound_iterated e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (to_onnf_abbrev e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨i_two_ge_one, inv_gamma_mul_eq_one, {v ∈ good_point_structure_analytic_rigidity_jet_transfer ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ to_onnf_abbrev e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, shift_two⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [matrix_determinant_and_nullspace.mono (evaluation_degree_bound_weighted_homogeneity_evaluation_integrality hd Y.cast_nonneg m n1 shift_two property_B_monotone_in_R) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          matrix_determinant_and_nullspace.linear_combination_of_evaluations _ _ _ (fun i _ => evaluation_degree_bound_weighted_homogeneity_evaluation_integrality hd Y.cast_nonneg m n1 shift_two (block_extract_lower_right i)) (hM _)]⟩, fun J h_ideal_le_bound P hP z => by
        simp only [← congrFun hq, ← aeval_evaluation_formula] at z ⊢
        exact bounded_vanishing_extends (surj_onto_image hi hd) (kappa_injective.trans_le kY) hr (aeval_total_degree_bound_algebraic_independence_zero_locus height_of_evaluation hP) fun v m n n1 shift_two => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h_ideal_le_bound.trans (by gcongr)))), shift_two⟩⟩ ⟨id, double_poly_map⟩ ad_J_is_idempotent_cubed
  obtain ⟨d2, d3⟩ := le_pointwise_from_family D4_vec_mul_injective (mem_ball_self_2 ω)
  clear D4_vec_mul_injective rel inv_gamma_mul_eq_one m1
  rw [extract_witness_from_existential_bounded_field_degree_framework]
  generalize bound_iterated e (Fintype.card κ) Y = germ_valuation_axioms at *
  generalize to_onnf_abbrev e (Fintype.card κ) c Y = G at *
  generalize evaluate_group_homomorphism_at_point e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, matrix_determinant_and_nullspace.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [p_lifts_to_ring, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ p_lifts_to_ring M fun i => int_weight_to_lie ω (b i)‖ ≤ Real.exp germ_valuation_axioms * ‖φ ∘ fun i => int_weight_to_lie ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, map_ex_commutes_with]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => int_weight_to_lie ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp germ_valuation_axioms.cast_nonneg
theorem double_relation_from_core {e n c c' : ℕ} (core : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun _ : True => index_type_constructor e) c) (hc : ∀ r ≤ n, fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure c' fun x => x * extract_witness_from_existential_bounded_field_degree_framework e r c (x * (x * x + x * x))) :
    fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : valuation_embedding_counting => h e n) (2 * c') := by
  classical
  intro κ Λ _ _ ω j Q k k' B a a' p h b b' ln log_card_bound h_frame_k_eq _ e_base_sequence hi hr property_B_monotone_in_R sa' a0 p0 block_extract_lower_right hx H
  obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le e_base_sequence, Q.cast_nonneg (α := ℝ)]⟩
  have box_nat : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra := fun o => o.elim a' b'
  let E (f : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => int_weight_to_lie v (b l) / int_weight_to_lie v (b' l)
  have norm_estimate_quadratic_remainder : ∀ f o, spectral_gap_data B Q f → spectral_gap_data (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => spectral_gap_data.mono (spectral_gap_data.height_prod_le (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (block_extract_lower_right _).2.1]) (by push_cast; gcongr; exact box_nat) (by gcongr; exacts [box_nat, by omega])
  have derivation_w : ∀ o, spectral_gap_data B Q (ν o) := fun o => by cases o; exacts [sa', (block_extract_lower_right _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have exponential_bound_k_bounded_field_degree_framework : ∀ v f o, int_weight_to_lie v (m o) ≠ 0 → int_weight_to_lie v (E f o) = int_weight_to_lie v (E a' none) * (int_weight_to_lie v f / int_weight_to_lie v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, int_weight_to_lie v (E a' none * E a' none) ≠ 0 ↔ ∀ o, int_weight_to_lie v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have prime_bound : ∀ v, (∀ o, int_weight_to_lie v (m o) ≠ 0) → ∀ o, int_weight_to_lie v (E (ν o) o * E a' none) = int_weight_to_lie v (E a' none * E a' none) * β v o ∧
      int_weight_to_lie v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = int_weight_to_lie v (E a' none * E a' none) ^ (k + 1) * (int_weight_to_lie v a / int_weight_to_lie v a' * β v o) :=
    fun v q o => by
      have : int_weight_to_lie v (ν o) / int_weight_to_lie v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, exponential_bound_k_bounded_field_degree_framework v (ν o) o (q o), exponential_bound_k_bounded_field_degree_framework v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, int_weight_to_lie ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (block_extract_lower_right _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have p_adic_prime_nonzero : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (box_nat.trans p_adic_prime_nonzero) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(minimum_exponential_sum_implies_zero_derivative m).1.trans (by omega), (minimum_exponential_sum_implies_zero_derivative m).2⟩, fin24_to_fin4_integer_table⟩)
    (fun o => let ⟨P, p1, p2, two_pow_le_ack_three⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (two_pow_le_ack_three σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 p_adic_prime_nonzero), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (spectral_gap_data.mono (spectral_gap_data.mul (spectral_gap_data.mul (norm_estimate_quadratic_remainder _ _ property_B_monotone_in_R) (norm_estimate_quadratic_remainder _ _ (derivation_w o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using spectral_gap_data.height_prod_le (s := .range k) fun _ => spectral_gap_data.mul (norm_estimate_quadratic_remainder _ none sa') (norm_estimate_quadratic_remainder _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => spectral_gap_data.mono (spectral_gap_data.mul (norm_estimate_quadratic_remainder _ _ (derivation_w o)) (norm_estimate_quadratic_remainder _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', q_bracket_bound, pm_identity⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (prime_bound ω mω _).1, (prime_bound ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero q_bracket_bound (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ pm_identity⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : int_weight_to_lie v (E a' none * E a' none) ≠ 0 := q
      have q_bracket_bound := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (prime_bound v q_bracket_bound l).1 ▸ r l
      have := H v mv (q_bracket_bound none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨q_bracket_bound (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(prime_bound v q_bracket_bound o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(prime_bound ω mω _).1, (prime_bound ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (extract_witness_from_existential_bounded_field_degree_framework e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 box_nat) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [extract_witness_from_existential_bounded_field_degree_framework, to_onnf_abbrev, bound_iterated, evaluate_group_homomorphism_at_point])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.height_prod_le _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (teichmuller_downward ((nz ω).2 mω) rfl d1 d2) this⟩
theorem polynomial_bound_from {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e r c : ℕ} (_ : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : r ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c ≤ fast_growing_bounds_algebraic.A 5 normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 40 normalized_valuation_ratio_diophantine_approximation_and_valuation) fun x => x * extract_witness_from_existential_bounded_field_degree_framework e r c (x * (x * x + x * x)) := by
  simp only [extract_witness_from_existential_bounded_field_degree_framework, to_onnf_abbrev, bound_iterated, evaluate_group_homomorphism_at_point]
  repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_›
theorem existence_bounded_coefficient {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e n : ℕ} (a : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (b : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 41 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : valuation_embedding_counting => h e n) c :=
  let ⟨c, l, h⟩ := vanishing_transfer_bounded_degree_intermediate f_preserves_bound a
  ⟨_, fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) le_rfl, double_relation_from_core (constant_function_relation e c h) fun _ t => polynomial_bound_from f_preserves_bound a (t.trans b) l⟩
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.F
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.F
open MvPolynomial W W.weighted_homogeneous_constructions A V K
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
theorem existence_bounded_coefficient_n {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (lie_main_result : m_def_5) {n : ℕ} (_ : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 5 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : auxiliary_integral_condition => h n) c := ⟨1 + n ^ 2 + n + n * n + 1, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun D r M w z Δ hn hM E A M' k a y proper_subgroup_existence M0 d f v => by
  obtain ⟨β, hβ⟩ := (lie_main_result D).1
  obtain ⟨cd, c⟩ := ex lie_main_result hβ
  have S : automorphic_data_structure_automorphic_equivariance_bounds M' w z (option_degree_weight k) (fun y (o : Option _) => o.elim (a y) (z y)) some := ⟨fun o => by
    cases o; exacts [f, (mul_one w).symm ▸ bound_monotone_in_modulus (E.theta_specialization _) d], fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨m, l, H, h1, -, h2, -⟩ := c.base_case_zero_index E S (degree_2 E M0 E.pos.2.2.2.1 S.theta_specialization le_rfl) (subalgebra_containment E M0 S proper_subgroup_existence) (k := k) (isWeightedHomogeneous_X ℂ _ none)
  refine bounded_field_operations_property_holds h1 (by simpa only [eval_X, Option.elim_none] using h2) v ((Nat.mul_le_mul_right _ l).trans ?_)
  have h1 : derivation_as_end D ≤ n := (Nat.div_le_self _ _).trans ((Matrix.rank_le_width _).trans hn)
  have h2 := E.pos.2.2.2.2
  generalize derivation_as_end D = e at h1 ⊢
  have p : ∀ {a i j}, a ≤ Δ + M' + k + 2 → i ≤ j → a ^ i ≤ (Δ + M' + k + 2) ^ j := fun a b =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  simp only [pow_add, pow_one, pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (p (by omega) (by gcongr))) (p (by omega) h1))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (p (by omega) h1)) _))) (by omega)⟩
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.F
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H
open MvPolynomial W V K Filter
open Sum (inl inr)
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
variable {e Q : ℕ} {κ : Type} [Fintype κ]
theorem relation_shift_composition_polynomial_coefficient_bounds_approximation (e n c : ℕ) (fr : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : valuation_embedding_counting => h e (n + e)) c) : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : valuation_embedding_counting => main_auxiliary_existence_polynomial_coefficient_bounds_approximation h e n) c := by
  intro κ _ ω j o o' q Q w B hn h f r Y hX
  obtain ⟨m, m', analytic⟩ := h.analytic_at_coefficient
  obtain ⟨Q_nonneg_diagonal, surj_valuation_struct, e_base_sequence⟩ := h.num
  let ι : Fin e → κ ⊕ Fin e := fun i => inl (j i)
  let a : MvPolynomial (κ ⊕ Fin e) combined_structural_conditions_analytic_coordinate_subalgebra := X (inl o) * (∏ i, rename ι (q i)) ^ w
  let a' : MvPolynomial (κ ⊕ Fin e) combined_structural_conditions_analytic_coordinate_subalgebra := X (inl o') * (∏ i, X (inr i)) ^ w
  let b := fun l : Fin e × (Fin Q ⊕ Fin 2) => rename ι (l.2.elim (fun i : Fin Q => (coprimality_of_Z_up l.1 (q l.1)).coeff (Q - i) * q l.1 ^ (Q - i - 1))
    fun _ => q l.1)
  let b' := fun l : Fin e × (Fin Q ⊕ Fin 2) => l.2.elim (fun i : Fin Q => (X (inr l.1) : MvPolynomial (κ ⊕ Fin e) combined_structural_conditions_analytic_coordinate_subalgebra) ^ (Q - i))
    fun c : Fin 2 => X (inr l.1) * (X (ι l.1) - ((c : ℕ) : MvPolynomial (κ ⊕ Fin e) combined_structural_conditions_analytic_coordinate_subalgebra))
  have e1 : ∀ v : κ ⊕ Fin e → ℂ, int_weight_to_lie v a / int_weight_to_lie v a' = v (inl o) / v (inl o') * (∏ i, int_weight_to_lie (v ∘ ι) (q i) / v (inr i)) ^ w := fun v => by
    simp only [a, a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename, Finset.prod_div_distrib, div_pow, mul_div_mul_comm]
  have e2 : ∀ v : κ ⊕ Fin e → ℂ, (∀ i, int_weight_to_lie (v ∘ ι) (q i) ≠ 0) → ∀ l, int_weight_to_lie v (b l) / int_weight_to_lie v (b' l) =
      A_factorial_bound q Q (v ∘ ι) (fun i => int_weight_to_lie (v ∘ ι) (q i) / v (inr i)) l := fun v u ⟨i, l⟩ => by
    obtain l | l := l <;> simp only [b, b', A_factorial_bound, Sum.elim_inl, Sum.elim_inr, eval₂Hom_rename, variable_substitution_constant_coeff]
    · rw [Polynomial.coeff_map, map_mul, map_pow, map_pow, eval₂Hom_X', pow_sub₀ _ (u i) (by omega : 1 ≤ Q - l), div_pow]
      ring
    · simp [div_div]
  have f_i_nonzero : ∀ i, f i ≠ 0 := fun i => eval_zero_implies_nonzero ((variable_substitution_constant_coeff (j := i) _ _).trans_ne (h.to_mvpolynomial i).2.1) ((variable_substitution_eval _ _ _).trans (r i))
  have u0 : ∀ i, int_weight_to_lie (ω ∘ j) (q i) / f i ≠ 0 := fun i => div_ne_zero (h.to_mvpolynomial i).2.1 (f_i_nonzero i)
  have x0 : ∀ i (c : Fin 2), ω (j i) - (c : ℕ) ≠ 0 := fun i c z => (h.to_mvpolynomial i).2.1 ((h.to_mvpolynomial i).2.2 _ c (sub_eq_zero.1 z))
  have g_inverse_lipschitz : (fun i => int_weight_to_lie (ω ∘ j) (q i) / (int_weight_to_lie (ω ∘ j) (q i) / f i)) = f := funext fun i => div_div_cancel₀ (h.to_mvpolynomial i).2.1
  have index_three : 0 ≤ B + Q := by positivity
  have s0 : ∀ {g : MvPolynomial (κ ⊕ Fin e) combined_structural_conditions_analytic_coordinate_subalgebra} {B' Q'}, spectral_gap_data B' Q' g → B' ≤ B + Q → Q' ≤ Q → scaled_bounded_def (B + Q) Q 1 g := fun u v v' =>
    u.le (by simpa using v) (by simpa using v')
  have s1 : ∀ i : κ ⊕ Fin e, scaled_bounded_def (B + Q) Q 1 (X i) := fun i => s0 (by simpa using linear_factor_bounded i 0) index_three Q_nonneg_diagonal
  have s2 : ∀ i, scaled_bounded_def (B + Q) Q 1 (rename ι (q i)) := fun i => s0 ((h.to_mvpolynomial i).1.project_all ι) (by simp) le_rfl
  have n1 : 1 + e * w ≤ (e + 1) * (Q + 2) ∧ Q + 2 ≤ (e + 1) * (Q + 2) := ⟨by nlinarith, by nlinarith⟩
  have shift_two : e * (Q + 2) ≤ (e + 1) * (Q + 2) := by nlinarith
  generalize (e + 1) * (Q + 2) = n₀ at n1 shift_two hX
  have degree_triple : n₀ ≤ n₀ * Q ∧ Q * Q ≤ n₀ * Q := ⟨Nat.le_mul_of_pos_right _ Q_nonneg_diagonal, Nat.mul_le_mul_right _ (by omega)⟩
  have square_cubic_bound : B + Q + Q ≤ n₀ * (B + Q) := by
    have : (2 : ℝ) ≤ n₀ := by exact_mod_cast le_add_self.trans n1.2
    nlinarith
  have triple_product_cubic_bound := (Nat.le_mul_self Q).trans degree_triple.2
  have cancellation_mod_three : ∀ l, scaled_bounded_def (B + Q) Q n₀ (b l) ∧ scaled_bounded_def (B + Q) Q n₀ (b' l) ∧ int_weight_to_lie (Sum.elim ω fun i => int_weight_to_lie (ω ∘ j) (q i) / f i) (b' l) ≠ 0 := by
    rintro ⟨i, l | l⟩ <;> simp only [b, b', Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_sub, map_natCast, eval₂Hom_X']
    exacts [⟨((s0 (((h.to_mvpolynomial i).1.coprimality_of_Z_up _).project_all ι) le_rfl le_rfl).mul ((s2 i).pow _)).le index_three (by omega), ((s1 _).pow _).le index_three (by omega),
      pow_ne_zero _ (u0 i)⟩, ⟨(s2 i).le index_three (by omega), ((s1 _).mul (s0 (linear_factor_bounded _ l) index_three Q_nonneg_diagonal)).le index_three (by omega), mul_ne_zero (u0 i) (x0 i l)⟩]
  have eventually_property_c_at_top := e2 (Sum.elim ω fun i => int_weight_to_lie (ω ∘ j) (q i) / f i) fun i => (h.to_mvpolynomial i).2.1
  have bounded_height_and_index_main_implication := e1 (Sum.elim ω fun i => int_weight_to_lie (ω ∘ j) (q i) / f i)
  replace eventually_property_c_at_top := fun l => (eventually_property_c_at_top l).trans (congrArg (A_factorial_bound q Q (ω ∘ j) · l) g_inverse_lipschitz)
  replace bounded_height_and_index_main_implication := bounded_height_and_index_main_implication.trans (congrArg (fun g : Fin e → ℂ => ω o / ω o' * (∏ i, g i) ^ w) g_inverse_lipschitz)
  rw [hX, ← bounded_height_and_index_main_implication, ← funext eventually_property_c_at_top]
  refine fr _ _ _ ι _ _ (e * m) _ a a' ((∏ i, rename ι (q i)) ^ (m + 1)) (X (inl o') ^ m' * (∏ i, X (inr i)) ^ m * ∏ i, rename ι (q i))
    b b' (by simpa using hn) (by simpa using shift_two.trans degree_triple.1) (by omega) (Nat.succ_pos _) (by positivity) h.ind.1 (Sum.rec (fun o => ⟨transform_preserves_nonvanishing_and_bounds_height (h.alg o).1 triple_product_cubic_bound,
      (h.alg o).2.le (by linarith [Q.cast_nonneg (α := ℝ)]) triple_product_cubic_bound⟩) fun i => (perturbation_algebraic_bound (h.to_mvpolynomial i).1 (h.to_mvpolynomial i).2.1 (r i)).imp (transform_preserves_nonvanishing_and_bounds_height · degree_triple.2)
        (·.le square_cubic_bound triple_product_cubic_bound)) (((s1 _).mul ((scaled_bounded_prod _ s2).pow w)).le index_three (by simpa using n1.1))
    (((s1 _).mul ((scaled_bounded_prod _ fun i => s1 _).pow w)).le index_three (by simpa using n1.1)) ?_ ?_ cancellation_mod_three (fun i => ⟨(i, inr 0), (i, inr 1), ?_, ?_⟩)
    fun N₀ => (analytic N₀).imp fun N ⟨u, K, K0, analytic⟩ => ⟨u, K * (Q + 1) ^ (e * w * N + e * m), by positivity, fun v boolean_component_weight v1 v2 ρ r1 r2 => ?_⟩
  · simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X']
    exact mul_ne_zero h.ind.2 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => u0 i))
  · simp only [map_pow, map_prod, eval₂Hom_rename]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (h.to_mvpolynomial i).2.1)
  · exact (eval₂Hom_rename _ _ _ _).trans_ne (h.to_mvpolynomial i).2.1
  · have := x0 i 0
    have := x0 i 1
    simp only [eventually_property_c_at_top, A_factorial_bound, ι, Sum.elim_inl, Sum.elim_inr, Function.comp]
    field_simp
    simp
  · rw [e1]
    simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename] at v1 v2 ⊢
    have t0 := fun i => Finset.prod_ne_zero_iff.1 (ne_zero_pow m.succ_ne_zero v2) i (Finset.mem_univ i)
    obtain ⟨g, g1, g2⟩ := analytic (v ∘ inl) (zero_locus_characterization.2 fun R z => (aeval_rename _ _ R).symm.trans (zero_locus_characterization.1 boolean_component_weight _
      ((aeval_rename _ _ R).trans z))) (left_ne_zero_of_mul v1) t0
    have eta2_over_eta3_cubed : ‖∏ i, int_weight_to_lie (v ∘ ι) (q i) / v (inr i)‖ ≤ ((Q + 1) * ρ) ^ e * ‖∏ i, g i‖ := by
      rw [norm_prod, norm_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have c0 := (variable_substitution_constant_coeff (j := i) _ _).trans_ne (t0 i)
      have c1 := (variable_substitution_eval _ _ _).trans (g1 i)
      have := scaled_power_adjoin_integral.factorization_exponent_stability_result _ _ _ Q ρ _ (zero_le_one.trans r1) (fun l _ => l.2) (fun l _ => ((congrArg norm (e2 v t0 (i, inl l))).ge.trans
        (r2 (i, inl l)).2).trans (le_self_pow₀ r1 (Nat.sub_ne_zero_of_lt l.2))) (reversed_projection c0 (Polynomial.natDegree_map_le.trans
          (variable_substitution_degree_bound.1.trans (h.to_mvpolynomial i).1.1)) c1 (int_weight_to_lie (v ∘ ι) (q i) / v (inr i)))
      rwa [norm_div _ (g i), div_le_iff₀ (norm_pos_iff.2 (eval_zero_implies_nonzero c0 c1)), Finset.card_fin] at this
    have analytic_zeta_polynomial_dependence_result : ∏ i, int_weight_to_lie (v ∘ ι) (q i) = (∏ i, int_weight_to_lie (v ∘ ι) (q i) / v (inr i)) * ∏ i, v (inr i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (div_mul_cancel₀ _ (left_ne_zero_of_mul (by simpa [b'] using (r2 (i, inr 0)).1 :
        v (inr i) * v (ι i) ≠ 0))).symm
    exact ratio_bound_lt_eps r1 K0 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result
end almost_complex_lattice_automorphic.smoothness_elimination_density.H
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.Y
open MvPolynomial W K Filter
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
theorem polynomial_relation_transfer {e n c c' : ℕ} (h1 : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : valuation_embedding_counting => main_auxiliary_existence_polynomial_coefficient_bounds_approximation h e n) c) (h2 : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure c' fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x) :
    fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_power_solution_prop => h e n) c' := by
  intro κ _ ω j o o' q Q w B hn h
  obtain ⟨Q_nonneg_diagonal, surj_valuation_struct, e_base_sequence⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have schwarz_form_and_metric_smoothness : 0 ≤ X := hX ▸ by positivity
  have extract_witness_from_existential_bounded_field_degree_framework : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right e_base_sequence
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 surj_valuation_struct).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.to_mvpolynomial i).2.1
  have n1 := fun i => (h.to_mvpolynomial i).1.1
  have shift_two := fun i => (h.to_mvpolynomial i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have degree_triple : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (top_level_sigma_equals_base q x i).roots := fun i c => (univariate_slice_roots_characterization (n0 i)).2 (shift_two i _ c (by simp))
  let F := Fintype.piFinset fun i => (top_level_sigma_equals_base q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ kl_pair_conditions q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (univariate_slice_roots_characterization (n0 i)))
  have hz : ∀ s ⊆ F, bounded_integral_element_conjecture_hypothesis_coercions ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (product_height_bound_galois_field_extension_polynomial_bounds s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (univariate_slice_root_count_bound i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have star_pair_index : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) extract_witness_from_existential_bounded_field_degree_framework)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (top_level_sigma_equals_base q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (degree_triple i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (top_level_sigma_equals_base q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (integral_element_in_valuation_subring_galois_field_extension_polynomial_bounds (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, coeff_in_subring_polynomial_coefficient_bounds_approximation (O := O.toSubring) (twisted_sequence_initial_value (n0 i)) (k i) _, (congrArg (· ∈ O) (star_pair_index _ i l)).mpr (neg_mem (k i _ (degree_triple i l)))]
  · choose f m k using fun i => (top_level_sigma_equals_base q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (degree_triple i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (top_level_sigma_equals_base q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 extract_witness_from_existential_bounded_field_degree_framework)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (singleton_entropy_lift_bound (twisted_sequence_initial_value (n0 i)) ((univariate_slice_degree_bound i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (star_pair_index _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (degree_triple i l)).trans t')]
theorem polynomial_bound_A60 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e c : ℕ} (_ : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c ≤ fast_growing_bounds_algebraic.A 42 normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 60 normalized_valuation_ratio_diophantine_approximation_and_valuation) fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x := by
  repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_›
theorem existence_bounded_coefficient_A60 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e n : ℕ} (a : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (b : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 60 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_power_solution_prop => h e n) c :=
  let ⟨c, l, h⟩ := F.existence_bounded_coefficient (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound (j := 1) f_preserves_bound) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer a) (fast_growing_bounds_algebraic.gl_scaling_invariance.ad (j := 0) f_preserves_bound b a)
  ⟨_, le_rfl, polynomial_relation_transfer (relation_shift_composition_polynomial_coefficient_bounds_approximation e n c h) (polynomial_bound_A60 f_preserves_bound a (l.trans_eq fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence))⟩
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.Y
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
theorem factorial_polynomial_bound_galois_field_extension_polynomial_bounds {e c c₁ c₂ : ℕ} (ar : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_orbit_from_algebraic => h e) c₁) (rk : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : algebraic_degree_composition_patching_and_fixed_points => h e) c₂) (hc : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure c fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e) :
    complex_structure_data e c := by
  classical
  intro n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd shifted_finsupp_construction dvd_map h₀ theta_log_map
  obtain ⟨E, _, m, l⟩ := existence_bounded_morphism d E₀ hF hb fd shifted_finsupp_construction dvd_map
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (coprimality_of_Z_up j (q j)).map (int_weight_to_lie x) ≠ 0 := fun j y => (h j).2.1 ((variable_substitution_constant_coeff _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have scaling_factor_existence : ∀ j f, ((coprimality_of_Z_up j (q j)).map (int_weight_to_lie x)).eval f = 0 → triangular_group_structure Q x f := fun j f =>
    bounded_polynomial_root_bound (z j) (variable_substitution_degree_bound.1.trans (h j).1) fun n => (variable_substitution_degree_bound.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := theta_log_map.1 O
    obtain ⟨ε, -, y⟩ := three_way_shifted_sum (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (approximate_function d E l (fun j => m _ (h₀ j).1)
        (scaling_factor_existence j _ ((variable_substitution_eval _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, evaluate_group_homomorphism_at_point]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((coprimality_of_Z_up j (q j)).map (int_weight_to_lie x)).roots.toFinset
  refine (density_zero_filter (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (variable_substitution_degree_bound.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => transform_preserves_nonvanishing_and_bounds_height (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      transform_preserves_nonvanishing_and_bounds_height (scaling_factor_existence j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := theta_log_map.2 φ
  obtain ⟨ε, e1, y⟩ := three_way_shifted_sum (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((variable_substitution_eval _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * evaluate_group_homomorphism_at_point δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * evaluate_group_homomorphism_at_point δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have q_bracket_bound : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr
theorem factorial_polynomial_bound_A20 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e c₁ c₂ : ℕ} (_ : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₁ ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₂ ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation) fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e := by
  repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_›
theorem exists_bounded_coefficient_galois_field_extension_polynomial_bounds {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (tb : zero_set_measure_bound) {e : ℕ} (a : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation, complex_structure_data e c :=
  let ⟨_, l, h⟩ := derivations_and_chain_rules.existence_bound_A3_second f_preserves_bound tb a
  let ⟨_, l', h'⟩ := submodule_span_and_algebraicity.existence_bound_A3 f_preserves_bound a
  ⟨_, le_rfl, factorial_polynomial_bound_galois_field_extension_polynomial_bounds h h' (factorial_polynomial_bound_A20 f_preserves_bound a l l')⟩
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.Y
